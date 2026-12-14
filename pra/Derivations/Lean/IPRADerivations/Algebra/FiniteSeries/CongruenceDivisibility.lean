import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.JetDivisibility

/-! # Divisibility after selection

Zero and each retained coefficient are multiples of the same
scalar. For the constant term it suffices to know vanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_divisible_zero (q F p A : PTm n) (z : Γ ⊢[PRAAx] A ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffDivisible q F p A :=
  coeff_divisible_of_scale _ _ _ _ _ (z.eqTrans (scalar_zero_vec _ _ _).eqSymm)

theorem jet_divisible_of_positive (q F p N A : PTm n)
    (hz : Γ ⊢[PRAAx] jetVanish q F N A one)
    (pos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le one (var 0) ⟶
      coeffDivisible (Syn.shift q) (Syn.shift F) (Syn.shift p) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] jetDivisible q F p N A := by
  unfold jetDivisible
  ipra_enter [hi] with [hz] using [subst_jetVanish]
  have step := pos.allOpen.wk.impE hi
  ipra_cases (lt_or_le (var 0) one) as [low,high] with [hz,hi,step]
  · exact coeff_divisible_zero _ _ _ _ (jet_vanish_at _ _ _ _ _ _ hz hi low)
  · exact step.impE high

theorem congruence_part_divisible (q F p N m a A : PTm n)
    (div : Γ ⊢[PRAAx] jetDivisible q F p N A) :
    Γ ⊢[PRAAx] jetDivisible q F p N (congruencePart q F N m a A) := by
  unfold jetDivisible
  ipra_enter [hi] with [div] using [subst_congruencePart,subst_jetDivisible]
  ipra_scope i sh Δ shifting [m,a]
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi,div]
  · ipra_rw [congruence_part_keep _ _ _ _ _ _ _ hi same] using [subst_coeffDivisible]
    exact jet_divisible_at _ _ _ _ _ _ div hi
  · exact coeff_divisible_zero _ _ _ _ (congruence_part_drop _ _ _ _ _ _ _ hi diff)

#print axioms coeff_divisible_zero
#print axioms jet_divisible_of_positive
#print axioms congruence_part_divisible

end LeanProofs.IPRA.Algebra.FiniteSeries
