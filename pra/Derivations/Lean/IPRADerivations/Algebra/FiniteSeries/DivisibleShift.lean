import IPRADerivations.Algebra.FiniteSeries.JetDivisibility

/-! # Change the multiplier in a divisibility test

If u is one modulo p, replacing c by cu preserves the condition
that A + cB is divisible by cp. This uses no cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_divisible_add_multiple (q F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] coeffDivisible q F a A) :
    Γ ⊢[PRAAx] coeffDivisible q F a (coeffAdd q F A (coeffScale q F a B)) := by
  unfold coeffDivisible at h
  ipra_obtain row := h with [hq] using [subst_coeffScale,subst_coeffDivisible,subst_coeffAdd]
  refine coeff_divisible_of_scale _ _ _ _ (coeffAdd (Syn.shift q) (Syn.shift F) (var 0) (Syn.shift B)) ?_
  exact (sum_congr _ _ row (.eqRefl _)).eqTrans (scalar_sum_vec _ _ _ _ _ hq).eqSymm

theorem coeff_divisible_shift (q F p c u A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hu : Γ ⊢[PRAAx] rem u p ≐ one)
    (h : Γ ⊢[PRAAx] coeffDivisible q F (c*p) (coeffAdd q F A (coeffScale q F c B))) :
    Γ ⊢[PRAAx] coeffDivisible q F (c*p) (coeffAdd q F A (coeffScale q F (c*u) B)) := by
  have dec := (div_mod_at (x := u) (Common.pos_of_one_le hp)).andE₁.eqTrans (congrAdd (.eqRefl _) hu)
  have split : Γ ⊢[PRAAx] c*u ≐ c + c*p*quo u p := by
    ipra_lc 𝔞 c * natEq dec
  ipra_rw [split,scalar_add_vec _ _ _ _ _ hq,← add_assoc_vec _ _ _ _ _ hq,← scale_mul _ _ _ _ _ hq]
    using [subst_coeffDivisible,subst_coeffAdd,subst_coeffScale]
  exact coeff_divisible_add_multiple _ _ _ _ _ hq h

#print axioms coeff_divisible_add_multiple
#print axioms coeff_divisible_shift

end LeanProofs.IPRA.Algebra.FiniteSeries
