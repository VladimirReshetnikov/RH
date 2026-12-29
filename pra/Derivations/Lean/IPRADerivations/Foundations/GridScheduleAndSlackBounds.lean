import IPRADerivations.Foundations.CorrectedNormRateBounds

/-! # Dyadic grid mesh and shared triple-schedule bounds

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. Dyadic grid mesh lower bounds and budget pairs (`TerminalGeneratorStage.budget`,
   `TerminalGeneratorNorm.{large,enough}`).
2. Shared triple-component budget and clock monotonicity (`TerminalGeneratorSharedGrid.scheduled`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.GridScheduleAndSlackBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any request `E ≤ P` is dominated by the scaled grid mesh `succ P * u` when `1 ≤ u`. -/
theorem mesh_ge_budget (P u E : PTm n) (hu : Γ ⊢[PRAAx] le one u) (he : Γ ⊢[PRAAx] le E P) :
    Γ ⊢[PRAAx] le E (succ P * u) :=
  le_trans (le_trans he (le_succ_self _))
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (succ P) hu))

/-- The scaled grid mesh `succ P * u` always dominates `u`. -/
theorem mesh_ge_unit (P u : PTm n) : Γ ⊢[PRAAx] le u (succ P * u) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right u (Common.one_le_succ P))

/-- Positivity of `succ P * u` whenever `1 ≤ u`. -/
theorem mesh_pos (P u : PTm n) (hu : Γ ⊢[PRAAx] le one u) : Γ ⊢[PRAAx] le one (succ P * u) :=
  le_trans hu (mesh_ge_unit P u)

/-- Joint grid mesh budget pair covering both `u` and `P * u` up to a positive factor `v`. -/
theorem mesh_budget_pair (P u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] le u (succ P * u) ⋏ le (P * u) (one * (succ P * u * v)) := by
  refine .andI (mesh_ge_unit P u) ?_
  exact le_trans (mul_le_mul_right u (le_succ_self P))
    (le_congr (by ipra_ring) (one_mul _).eqSymm (mul_le_mul_left (succ P * u) hv))

/-- Monotonicity of the mesh budget bound under `E ≤ P`. -/
theorem mesh_mono_budget (P u E v : PTm n) (hv : Γ ⊢[PRAAx] le one v) (he : Γ ⊢[PRAAx] le E P) :
    Γ ⊢[PRAAx] le (E * u) (one * (succ P * u * v)) :=
  le_trans (mul_le_mul_right u he) (mesh_budget_pair P u v hv).andE₂

/-- A sum `E + A + B + C` simultaneously dominates all four component budgets. -/
theorem shared_triple_budget (E A B C : PTm n) :
    Γ ⊢[PRAAx] le E (E + A + B + C) ⋏ le A (E + A + B + C) ⋏
      le B (E + A + B + C) ⋏ le C (E + A + B + C) :=
  .andI (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
    (.andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
      (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _)))

/-- A sum `t₁ + t₂ + t₃` simultaneously dominates all three component clocks. -/
theorem shared_triple_clock (t₁ t₂ t₃ : PTm n) :
    Γ ⊢[PRAAx] le t₁ (t₁ + t₂ + t₃) ⋏ le t₂ (t₁ + t₂ + t₃) ⋏ le t₃ (t₁ + t₂ + t₃) :=
  .andI (le_trans (le_add_right _ _) (le_add_right _ _))
    (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _))

#print axioms mesh_ge_budget
#print axioms mesh_ge_unit
#print axioms mesh_pos
#print axioms mesh_budget_pair
#print axioms mesh_mono_budget
#print axioms shared_triple_budget
#print axioms shared_triple_clock

end LeanProofs.IPRA.Foundations.GridScheduleAndSlackBounds
