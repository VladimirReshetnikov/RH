import IPRADerivations.Foundations.SingleQuerySlackAndRankBounds

/-! # Stacked row block indexing and Gram-rate amount bounds

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general indexing identities for stacked row blocks and
monotonicity/positivity bounds for paired Gram-rate product amounts at arbitrary
arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.StackedRowBlockIndexing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A class index `p < c` and within-class row `r < b` map to `b * p + r < b * c`. -/
theorem block_row_index_lt (b c p r : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] lt (b * p + r) (b * c) :=
  lt_congr (by ipra_ring) (mul_comm _ _) (Order.mul_add_lt_mul hp hr)

/-- Division and remainder recover the class index `p` and within-class row `r < b`. -/
theorem block_row_div_mod (b p r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] quo (b * p + r) b ≐ p ⋏ rem (b * p + r) b ≐ r :=
  div_mod_unique_at (Common.pos_of_one_le hb) (.eqRefl (b * p + r)) hr

/-- Unit block indexing simplifies `1 * p + 0 = p`. -/
theorem unit_row_index (p : PTm n) : Γ ⊢[PRAAx] one * p + zero ≐ p := by
  ipra_ring

/-- Unit block multiplier simplifies `1 * h = h`. -/
theorem unit_block_mul (h : PTm n) : Γ ⊢[PRAAx] one * h ≐ h := by
  ipra_ring

/-- Positivity of a paired Gram-rate amount `A * B^(k ∸ r)`. -/
theorem gram_amount_pos (A B k r : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (A * pw B (monus k r)) :=
  Common.one_le_mul _ _ hA (pw_one_le hB (monus k r))

/-- Monotonicity of a paired Gram-rate amount `A * B^(k ∸ r)`. -/
theorem gram_amount_mono (A A' B B' k r : PTm n)
    (hA : Γ ⊢[PRAAx] le A A') (hB : Γ ⊢[PRAAx] le B B') :
    Γ ⊢[PRAAx] le (A * pw B (monus k r)) (A' * pw B' (monus k r)) :=
  le_trans (mul_le_mul_right (pw B (monus k r)) hA)
    (mul_le_mul_left A' (pw_le_pw (monus k r) hB))

/-- Any base factor `1 ≤ B` funds an allowance `u ≤ B * u`. -/
theorem stage_base_allowance_le (B u : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le u (B * u) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right u hB)

#print axioms block_row_index_lt
#print axioms block_row_div_mod
#print axioms unit_row_index
#print axioms unit_block_mul
#print axioms gram_amount_pos
#print axioms gram_amount_mono
#print axioms stage_base_allowance_le

end LeanProofs.IPRA.Foundations.StackedRowBlockIndexing
