import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows

/-! Compile the literal vertical displacement of the two centered
windows, and the beta-scaled derivative, into one exact residual fold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GaussianRationalMetric (qsub)
open GaussianInverseBinomialRows (pairAddBody)
open QSumTactics (qsum_compile_sub qsum_compile_mul_left qsum_read_sub qsum_read_mul_left qsum_qsub_qadd_shuffle)
open TerminalVacuumJacobiDerivativeRows
  (derivativeSample derivativeData derivativeBody derivative_body_at derivativeWindow subst_derivativeData)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample)
open TerminalVacuumJacobiGaugeWindow
  (holomorphicBody holomorphicData holomorphicWindow subst_holomorphicData holomorphic_body_at)
open TerminalVacuumJacobiIndex (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientWindow (p q N c e H K u : PTm n) (a b : ZT n) :=
  qmul (radiusPoint N u)
    (qsub (holomorphicWindow p q N c e H K a (b+ZT.ofNat u)) (holomorphicWindow p q N c e H K a b))

private def differenceBody := pairAddBody holomorphicBody (negativeBody holomorphicBody)
private def quotientBody := multiplyBody differenceBody

def residualBody : PTm 2 := pairAddBody quotientBody (negativeBody (multiplyBody derivativeBody))

private def quotientData (p q N c e H u : PTm n) (a b : ZT n) :=
  pairT (radiusPoint N u)
    (pairT (holomorphicData p q N c e H a (b+ZT.ofNat u)) (holomorphicData p q N c e H a b))

ipra_subst quotientData [subst_radiusPoint,ZT.subst_add,ZT.subst_ofNat]

def residualData (p q N c e H h Z u : PTm n) (a b : ZT n) :=
  pairT (quotientData p q N c e H u a b) (pairT Z (derivativeData p q N c e H h a b))

ipra_subst residualData

theorem residual_fold (p q N c e H h Z u K : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] qsub (quotientWindow p q N c e H K u a b) (qmul Z (derivativeWindow p q N c e H h K a b)) ≐
      sum residualBody K (residualData p q N c e H h Z u a b) := by
  let y := holomorphicData p q N c e H a (b+ZT.ofNat u)
  let x := holomorphicData p q N c e H a b
  let A := radiusPoint N u
  have sub := qsum_compile_sub (Γ := Γ) holomorphicBody holomorphicBody K y x (.eqRefl _) (.eqRefl _)
  have eq := qsum_compile_mul_left A differenceBody K (pairT y x) sub
  have derivative := qsum_compile_mul_left (Γ := Γ) Z derivativeBody K (derivativeData p q N c e H h a b)
    (.eqRefl _)
  exact qsum_compile_sub quotientBody (multiplyBody derivativeBody) K (quotientData p q N c e H u a b)
    (pairT Z (derivativeData p q N c e H h a b)) eq derivative

def quotientSample (back : Bool) (p q N c e H u j : PTm n) (a b : ZT n) :=
  let b' := b+ZT.ofNat u
  qmul (radiusPoint N u) (qsub (holomorphicSample p q N c e H a b' (mode back N b' j))
    (holomorphicSample p q N c e H a b (mode back N b j)))

/-- The actual early and late centered addresses are kept on their
respective observations. No shift or decay estimate is used here. -/
theorem residual_at (p q N c e H h Z u j : PTm n) (a b : ZT n) :
    let i := mode false N b j
    let i' := mode true N b j
    Γ ⊢[PRAAx] inst2 residualBody j (residualData p q N c e H h Z u a b) ≐
      qsub (qadd (quotientSample false p q N c e H u j a b) (quotientSample true p q N c e H u j a b))
        (qadd (qmul Z (derivativeSample p q N c e H h a b i))
          (qmul Z (derivativeSample p q N c e H h a b i'))) := by
  intro i i'
  let b' := b+ZT.ofNat u
  let y := holomorphicData p q N c e H a b'
  let x := holomorphicData p q N c e H a b
  let M := radiusPoint N u
  let s := fun back => holomorphicSample p q N c e H a b' (mode back N b' j)
  let t := fun back => holomorphicSample p q N c e H a b (mode back N b j)
  let D := derivativeData p q N c e H h a b
  let U := derivativeSample p q N c e H h a b i
  let V := derivativeSample p q N c e H h a b i'
  have diff := qsum_read_sub holomorphicBody holomorphicBody j y x
    (holomorphic_body_at (Γ := Γ) p q N c e H j a b') (holomorphic_body_at p q N c e H j a b)
  have mul := qsum_read_mul_left differenceBody M j (pairT y x)
    (diff.eqTrans (qsum_qsub_qadd_shuffle (s false) (s true) (t false) (t true)))
  have terms := mul.eqTrans (qmul_add M (qsub (s false) (t false)) (qsub (s true) (t true)))
  have derivative := (qsum_read_mul_left derivativeBody Z j D (derivative_body_at (Γ := Γ) p q N c e H h j a b)).eqTrans
    (qmul_add Z U V)
  exact qsum_read_sub quotientBody (multiplyBody derivativeBody) j (quotientData p q N c e H u a b)
    (pairT Z D) terms derivative

#print axioms residual_fold
#print axioms residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRows
