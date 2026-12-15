import IPRADerivations.Algebra.DividedPowers.ClearedCurve
import IPRADerivations.Algebra.DividedPowers.CurveTangent

/-! # The cleared translated coordinate has tangent p

At the first step the Taylor recurrence has scalar one on the left.
Use normalization of the stored row to remove that scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Analysis.ExponentialScalar

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_y_normal (p k F R S a b N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le i N) :
    let y := inst2 readY i (clearedCurve p k F R S a b N)
    Γ ⊢[PRAAx] coeffScale (pw p k) F one y ≐ y := by
  have row := readY_row (derivative_row_at p k F N (curveHistory (pw p k) F R S a b N) i hi)
  refine (scalar_right_congr _ _ _ row).eqTrans (Prf.eqTrans ?_ row.eqSymm)
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

theorem cleared_y_tangent [ModularCoefficients] (p k F R S a b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hN : Γ ⊢[PRAAx] le one N) :
    let q := pw p k
    Γ ⊢[PRAAx] inst2 readY one (clearedCurve p k F R S a b N) ≐
      coeffScale q F p (coeffUnit q F R S) := by
  have init := cleared_curve_initial p k F R S a b N hp hq hF hR
  have first := cleared_curve_step p k F R S a b N zero hp hq hF hR hb hN
  have norm := cleared_y_normal p k F R S a b N one (le_trans Common.one_le_two hq) hN
  have tan := taylor_y_zero (pw p k) F R S a _ hq hF hR init
  refine norm.eqSymm.eqTrans (Prf.eqTrans ?_ (first.fstE.sndE.eqTrans (scalar_right_congr _ _ _ tan)))
  exact (fst_pair _ _).sndE.eqSymm

#print axioms cleared_y_normal
#print axioms cleared_y_tangent

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
