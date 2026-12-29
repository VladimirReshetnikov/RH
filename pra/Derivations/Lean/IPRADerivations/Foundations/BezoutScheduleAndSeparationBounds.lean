import IPRADerivations.Foundations.GridScheduleAndSlackBounds

/-! # Bézout schedule, coprime budget, and separation-denominator bounds

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. `succ_pred_of_one_le` (`TerminalCorrectedSamples.bezout` index identity).
2. `coprime_budget_pos`, `coprime_enough_of_pow`, and `coprime_margin_mono`
   (`TerminalCrossCoprime.{positive,enough}`).
3. `separable_budget_split`, `mesh_covers_pair`, and `mesh_covers_pair_pos`
   for combining a grid budget request `E` with a separability denominator `Req`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.BezoutScheduleAndSeparationBounds

open_ipra
open LeanProofs.IPRA.Foundations.GridScheduleAndSlackBounds (mesh_ge_budget mesh_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For any `1 ≤ m`, `succ (pred m) = m`. -/
theorem succ_pred_of_one_le (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] succ (pred m) ≐ m := by
  have split : Γ ⊢[PRAAx] m ≐ succ (monus m one) := (eq_add_of_le hm).eqTrans (by ipra_ring)
  exact (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm

/-- Positivity of the Bézout coprime budget `(1 + 1) * (2 * H) + 2 * (H * K + R * U)`. -/
theorem coprime_budget_pos (H K R U : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one ((one + one) * (two * H) + two * (H * K + R * U)) :=
  le_trans
    (Common.one_le_mul _ _ (le_add_right _ _) (Common.one_le_mul _ _ Common.one_le_two hH))
    (le_add_right _ _)

/-- A denominator covering `K * B + 2 * B^m` covers `B` whenever `1 ≤ m` and `1 ≤ B`. -/
theorem coprime_enough_of_pow (m B K D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (_hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (K * B + two * pw B m) D) :
    Γ ⊢[PRAAx] le B D := by
  have hpow : Γ ⊢[PRAAx] le B (pw B m) := le_base_pw hm
  exact le_trans hpow
    (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
      (le_trans (le_add_left _ _) h))

/-- A sum `E + Req + A + B + C` simultaneously dominates all five component budgets. -/
theorem separable_budget_split (E Req A B C : PTm n) :
    Γ ⊢[PRAAx] le E (E + Req + A + B + C) ⋏ le Req (E + Req + A + B + C) ⋏
      le A (E + Req + A + B + C) ⋏ le B (E + Req + A + B + C) ⋏
      le C (E + Req + A + B + C) :=
  .andI (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))))
    (.andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))))
      (.andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
        (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _))))

/-- If `E + Req ≤ P` and `1 ≤ u`, then `succ P * u` covers both `E` and `Req`. -/
theorem mesh_covers_pair (E Req P u : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (h : Γ ⊢[PRAAx] le (E + Req) P) :
    Γ ⊢[PRAAx] le E (succ P * u) ⋏ le Req (succ P * u) :=
  .andI (mesh_ge_budget P u E hu (le_trans (le_add_right _ _) h))
    (mesh_ge_budget P u Req hu (le_trans (le_add_left _ _) h))

/-- Combined positivity and pair coverage for `succ P * u` when `E + Req ≤ P` and `1 ≤ u`. -/
theorem mesh_covers_pair_pos (E Req P u : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (h : Γ ⊢[PRAAx] le (E + Req) P) :
    Γ ⊢[PRAAx] le one (succ P * u) ⋏ le E (succ P * u) ⋏ le Req (succ P * u) :=
  .andI (mesh_pos P u hu) (mesh_covers_pair E Req P u hu h)

/-- Lower bounds on the two summands of the Bézout coprime budget. -/
theorem coprime_margin_mono (H K R U : PTm n) :
    Γ ⊢[PRAAx] le (two * H) ((one + one) * (two * H) + two * (H * K + R * U)) ⋏
      le (two * (H * K + R * U)) ((one + one) * (two * H) + two * (H * K + R * U)) :=
  .andI (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (le_add_right _ _)))
      (le_add_right _ _))
    (le_add_left _ _)

#print axioms succ_pred_of_one_le
#print axioms coprime_budget_pos
#print axioms coprime_enough_of_pow
#print axioms separable_budget_split
#print axioms mesh_covers_pair
#print axioms mesh_covers_pair_pos
#print axioms coprime_margin_mono

end LeanProofs.IPRA.Foundations.BezoutScheduleAndSeparationBounds
