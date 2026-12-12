import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNativeSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeWindow

/-! The original finite holomorphic window and its signed Fourier
derivative use identical paired mode addresses. Compile their
horizontal quotient residual as an exact finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub)
open QSumTactics (qsum_compile_sub qsum_compile_mul_left qsum_read_sub qsum_read_mul_left qsum_qsub_qadd_shuffle)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample subst_holomorphicSample)
open TerminalVacuumJacobiGaugeWindow
  (holomorphicBody holomorphicData holomorphicWindow subst_holomorphicData holomorphic_body_at)
open TerminalVacuumJacobiIndex (mode subst_mode)
open TerminalVacuumJacobiNativeSlope (signedSlope subst_signedSlope)
open TerminalVacuumJacobiSummand (halfIndex subst_halfIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeSample (p q N c e H h : PTm n) (a b i : ZT n) :=
  qmul (holomorphicSample p q N c e H a b i) (signedSlope h (halfIndex i))

ipra_subst derivativeSample

private def row (p q N c e H h ap an bp bn j : PTm n) :=
  let a : ZT n := ⟨ap,an⟩
  let b : ZT n := ⟨bp,bn⟩
  qadd (derivativeSample p q N c e H h a b (mode false N b j))
    (derivativeSample p q N c e H h a b (mode true N b j))

private theorem subst_row {m : ℕ} (σ : Fin n → PTm m) (p q N c e H h ap an bp bn j : PTm n) :
    Syn.subst σ (row p q N c e H h ap an bp bn j) =
      row (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ e)
        (Syn.subst σ H) (Syn.subst σ h) (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn)
        (Syn.subst σ j) := by
  simp only [row,subst_qadd,subst_derivativeSample,subst_mode]
  rfl

def derivativeData (p q N c e H h : PTm n) (a b : ZT n) :=
  pairT h (holomorphicData p q N c e H a b)

ipra_subst derivativeData

def derivativeBody : PTm 2 :=
  let w := sndT (var 1)
  let x := sndT w
  let pq := fstT x
  let nc := fstT (sndT x)
  let a := fstT (sndT (sndT x))
  let b := sndT (sndT (sndT x))
  row (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT w) (fstT (var 1))
    (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def derivativeWindow (p q N c e H h K : PTm n) (a b : ZT n) :=
  sum derivativeBody K (derivativeData p q N c e H h a b)

theorem derivative_body_at (p q N c e H h j : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] inst2 derivativeBody j (derivativeData p q N c e H h a b) ≐
      qadd (derivativeSample p q N c e H h a b (mode false N b j))
        (derivativeSample p q N c e H h a b (mode true N b j)) := by
  let v := derivativeData p q N c e H h a b
  let w := sndT v
  let x := sndT w
  let pq := fstT x
  let nc := fstT (sndT x)
  let a₀ := fstT (sndT (sndT x))
  let b₀ := sndT (sndT (sndT x))
  have read : Γ ⊢[PRAAx] row (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT w) (fstT v)
      (fstT a₀) (sndT a₀) (fstT b₀) (sndT b₀) j ≐ row p q N c e H h a.pos a.neg b.pos b.neg j := by
    have rH : Γ ⊢[PRAAx] fstT w ≐ H := by ipra_pair_simp using [v,w,derivativeData,holomorphicData]
    have rh : Γ ⊢[PRAAx] fstT v ≐ h := fst_pair _ _
    ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
      with [(by ipra_pair_simp using [pq,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [pq,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]), rH,rh,
        (by ipra_pair_simp using [a₀,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [a₀,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [b₀,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [b₀,x,w,v,derivativeData,holomorphicData,TerminalVacuumJacobiWindow.data]), .eqRefl j]
      using [subst_row]
  change Γ ⊢[PRAAx] inst2 derivativeBody j v ≐ row p q N c e H h a.pos a.neg b.pos b.neg j
  simpa only [derivativeBody,inst2,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,pq,nc,a₀,b₀,x,w] using read

def quotientWindow (p q N c e H K u : PTm n) (a b : ZT n) :=
  qmul (radiusPoint N u)
    (qsub (holomorphicWindow p q N c e H K (a+ZT.ofNat u) b) (holomorphicWindow p q N c e H K a b))

private def differenceBody := pairAddBody holomorphicBody (negativeBody holomorphicBody)
private def quotientBody := multiplyBody differenceBody

def residualBody : PTm 2 := pairAddBody quotientBody (negativeBody derivativeBody)

private def quotientData (p q N c e H u : PTm n) (a b : ZT n) :=
  pairT (radiusPoint N u)
    (pairT (holomorphicData p q N c e H (a+ZT.ofNat u) b) (holomorphicData p q N c e H a b))

ipra_subst quotientData [subst_radiusPoint,ZT.subst_add,ZT.subst_ofNat]

def residualData (p q N c e H h u : PTm n) (a b : ZT n) :=
  pairT (quotientData p q N c e H u a b) (derivativeData p q N c e H h a b)

ipra_subst residualData

/-- The actual quotient minus the derivative window is the sum of the
individual paired quotient errors. -/
theorem residual_fold (p q N c e H h u K : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] qsub (quotientWindow p q N c e H K u a b) (derivativeWindow p q N c e H h K a b) ≐
      sum residualBody K (residualData p q N c e H h u a b) := by
  let y := holomorphicData p q N c e H (a+ZT.ofNat u) b
  let x := holomorphicData p q N c e H a b
  let M := radiusPoint N u
  have sub := qsum_compile_sub (Γ := Γ) holomorphicBody holomorphicBody K y x
    (.eqRefl (holomorphicWindow p q N c e H K (a+ZT.ofNat u) b)) (.eqRefl (holomorphicWindow p q N c e H K a b))
  have eq := qsum_compile_mul_left M differenceBody K (pairT y x) sub
  exact qsum_compile_sub quotientBody derivativeBody K (quotientData p q N c e H u a b)
    (derivativeData p q N c e H h a b) eq (.eqRefl _)

def quotientSample (p q N c e H u : PTm n) (a b i : ZT n) :=
  qmul (radiusPoint N u) (qsub (holomorphicSample p q N c e H (a+ZT.ofNat u) b i)
    (holomorphicSample p q N c e H a b i))

/-- The residual row is the difference between the actual pair of
quotients and the corresponding pair of signed derivatives. -/
theorem residual_at (p q N c e H h u j : PTm n) (a b : ZT n) :
    let i := mode false N b j
    let i' := mode true N b j
    Γ ⊢[PRAAx] inst2 residualBody j (residualData p q N c e H h u a b) ≐
      qsub (qadd (quotientSample p q N c e H u a b i) (quotientSample p q N c e H u a b i'))
        (qadd (derivativeSample p q N c e H h a b i) (derivativeSample p q N c e H h a b i')) := by
  intro i i'
  let y := holomorphicData p q N c e H (a+ZT.ofNat u) b
  let x := holomorphicData p q N c e H a b
  let M := radiusPoint N u
  let s := holomorphicSample p q N c e H (a+ZT.ofNat u) b
  let t := holomorphicSample p q N c e H a b
  have diff := qsum_read_sub holomorphicBody holomorphicBody j y x
    (holomorphic_body_at (Γ := Γ) p q N c e H j (a+ZT.ofNat u) b)
    (holomorphic_body_at p q N c e H j a b)
  have mul := qsum_read_mul_left differenceBody M j (pairT y x)
    (diff.eqTrans (qsum_qsub_qadd_shuffle (s i) (s i') (t i) (t i')))
  have terms := mul.eqTrans (qmul_add M (qsub (s i) (t i)) (qsub (s i') (t i')))
  exact qsum_read_sub quotientBody derivativeBody j (quotientData p q N c e H u a b)
    (derivativeData p q N c e H h a b) terms (derivative_body_at p q N c e H h j a b)

#print axioms residual_fold
#print axioms residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeRows
