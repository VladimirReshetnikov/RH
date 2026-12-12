import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSampleScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedDerivativeCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeNormalized

/-! Common positive refinement leaves the entire literal holomorphic
value and derivative sums invariant at any shared observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiCoordinateScale (scaled mode_scale)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow derivative_body_at subst_derivativeData)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow holomorphic_body_at subst_holomorphicData)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNormalizedDerivativeCofinal (derivative)
open TerminalVacuumJacobiSampleScale (value_sample_scale derivative_sample_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scaled {k : ℕ} (σ : Fin n → PTm k) (m : PTm n) (a : ZT n) :
    (scaled m a).subst σ = scaled (Syn.subst σ m) (a.subst σ) := by
  simp only [scaled, ZT.subst,PTm.subst_mul]

theorem value_window_scale (p q m N c e H K : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] holomorphicWindow p q (m*N) c e (m*H) K (scaled m a) (scaled m b) ≐
      holomorphicWindow p q N c e H K a b := by
  unfold holomorphicWindow
  ipra_qsum_congr [_hj] with [hm,hN,he] using [subst_holomorphicData,subst_scaled]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  let m' := sh m
  let N' := sh N
  let H' := sh H
  have atSign (back : Bool) := value_sample_scale (sh p) (sh q) m' N' (sh c) (sh e) H'
    (w a) (w b) (mode back N' (w b) j) (mode back (m'*N') (scaled m' (w b)) j)
    hm hN he (mode_scale back m' N' j (w b) hm hN)
  have aL := holomorphic_body_at (Γ := Δ) (sh p) (sh q) (m'*N') (sh c) (sh e) (m'*H') j
    (scaled m' (w a)) (scaled m' (w b))
  have aR := holomorphic_body_at (Γ := Δ) (sh p) (sh q) N' (sh c) (sh e) H' j (w a) (w b)
  exact aL.eqTrans ((qadd_congr (atSign false) (atSign true)).eqTrans aR.eqSymm)

theorem derivative_window_scale (p q m N c e H h K : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] derivativeWindow p q (m*N) c e (m*H) h K (scaled m a) (scaled m b) ≐
      derivativeWindow p q N c e H h K a b := by
  unfold derivativeWindow
  ipra_qsum_congr [_hj] with [hm,hN,he] using [subst_derivativeData,subst_scaled]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  let m' := sh m
  let N' := sh N
  let H' := sh H
  have atSign (back : Bool) := derivative_sample_scale (sh p) (sh q) m' N' (sh c) (sh e) H' (sh h)
    (w a) (w b) (mode back N' (w b) j) (mode back (m'*N') (scaled m' (w b)) j)
    hm hN he (mode_scale back m' N' j (w b) hm hN)
  have aL := derivative_body_at (Γ := Δ) (sh p) (sh q) (m'*N') (sh c) (sh e) (m'*H') (sh h) j
    (scaled m' (w a)) (scaled m' (w b))
  have aR := derivative_body_at (Γ := Δ) (sh p) (sh q) N' (sh c) (sh e) H' (sh h) j (w a) (w b)
  exact aL.eqTrans ((qadd_congr (atSign false) (atSign true)).eqTrans aR.eqSymm)

/-- Dividing by the original origin leaves the finite value invariant
under refinement of the chart point and damping. -/
theorem value_scale (p q g k m N c e H K L : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] holomorphicValue p q g k (m*N) c e (m*H) K L (scaled m a) (scaled m b) ≐
      holomorphicValue p q g k N c e H K L a b :=
  qmul_congr (.eqRefl _) (value_window_scale p q m N c e H K a b hm hN he)

/-- The same literal origin normalizes the derivative in either
representation of the rational chart point. -/
theorem derivative_scale (p q g k r m N d H K L : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N)
    (he : Γ ⊢[PRAAx] le one (denominator r)) :
    Γ ⊢[PRAAx] derivative p q g k r (m*N) d (m*H) K L (scaled m a) (scaled m b) ≐
      derivative p q g k r N d H K L a b :=
  qmul_congr (.eqRefl _) (derivative_window_scale p q m N (numerator d r) (denominator r) H r K a b hm hN he)

#print axioms value_scale
#print axioms derivative_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowScale
