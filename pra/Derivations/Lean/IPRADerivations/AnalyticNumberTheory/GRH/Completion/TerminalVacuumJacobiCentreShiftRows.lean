import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiAddressedWindow

/-! The fixed-address increment and its scaled derivative use the
same pair of mode addresses in the original finite fold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GaussianRationalMetric (qsub)
open GaussianInverseBinomialRows (pairAddBody)
open QSumTactics (qsum_compile_sub qsum_compile_mul_left qsum_read_sub qsum_read_mul_left qsum_qsub_qadd_shuffle)
open TerminalVacuumJacobiAddressedWindow (data subst_data window)
open TerminalVacuumJacobiDerivativeRows
  (derivativeSample derivativeData derivativeBody derivative_body_at derivativeWindow subst_derivativeData)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample)
open TerminalVacuumJacobiGaugeWindow
  (holomorphicBody holomorphicData holomorphicWindow subst_holomorphicData holomorphic_body_at)
open TerminalVacuumJacobiIndex (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def differenceBody := pairAddBody TerminalVacuumJacobiAddressedWindow.body (negativeBody holomorphicBody)

def residualBody : PTm 2 := pairAddBody differenceBody (negativeBody (multiplyBody derivativeBody))

def residualData (p q N c e H h Z : PTm n) (a b a' b' : ZT n) :=
  pairT (pairT (data p q N c e H a' b' b) (holomorphicData p q N c e H a b))
    (pairT Z (derivativeData p q N c e H h a b))

ipra_subst residualData

theorem residual_fold (p q N c e H h Z K : PTm n) (a b a' b' : ZT n) :
    Γ ⊢[PRAAx] qsub (qsub (window p q N c e H K a' b' b) (holomorphicWindow p q N c e H K a b))
        (qmul Z (derivativeWindow p q N c e H h K a b)) ≐
      sum residualBody K (residualData p q N c e H h Z a b a' b') := by
  let y := data p q N c e H a' b' b
  let x := holomorphicData p q N c e H a b
  let D := derivativeData p q N c e H h a b
  have difference := qsum_compile_sub (Γ := Γ) TerminalVacuumJacobiAddressedWindow.body holomorphicBody K y x (.eqRefl _) (.eqRefl _)
  have derivative := qsum_compile_mul_left (Γ := Γ) Z derivativeBody K D (.eqRefl _)
  exact qsum_compile_sub differenceBody (multiplyBody derivativeBody) K (pairT y x)
    (pairT Z D) difference derivative

/-- Read both sample points at the original two mode addresses. -/
theorem residual_at (p q N c e H h Z j : PTm n) (a b a' b' : ZT n) :
    let X := fun back => holomorphicSample p q N c e H a b (mode back N b j)
    let Y := fun back => holomorphicSample p q N c e H a' b' (mode back N b j)
    let D := fun back => derivativeSample p q N c e H h a b (mode back N b j)
    Γ ⊢[PRAAx] inst2 residualBody j (residualData p q N c e H h Z a b a' b') ≐
      qsub (qadd (qsub (Y false) (X false)) (qsub (Y true) (X true)))
        (qadd (qmul Z (D false)) (qmul Z (D true))) := by
  intro X Y D
  let y := data p q N c e H a' b' b
  let x := holomorphicData p q N c e H a b
  let z := derivativeData p q N c e H h a b
  have diff := qsum_read_sub TerminalVacuumJacobiAddressedWindow.body holomorphicBody j y x
    (TerminalVacuumJacobiAddressedWindow.body_at (Γ := Γ) p q N c e H j a' b' b) (holomorphic_body_at p q N c e H j a b)
  have first := diff.eqTrans (qsum_qsub_qadd_shuffle (Y false) (Y true) (X false) (X true))
  have derivative := (qsum_read_mul_left derivativeBody Z j z (derivative_body_at (Γ := Γ) p q N c e H h j a b)).eqTrans
    (qmul_add Z (D false) (D true))
  exact qsum_read_sub differenceBody (multiplyBody derivativeBody) j (pairT y x)
    (pairT Z z) first derivative

#print axioms residual_fold
#print axioms residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftRows
