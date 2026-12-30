import IPRADerivations.Foundations.LogSignCancellationAndBoxBudgets

/-! # Approximate-norm triangle and companion-matrix valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`, strictly
`[propext, Quot.sound]`) for approximate-triangularization triangle-radius cross
bounds, denominator positivity, reciprocal-pair valuation splitting, and error
slack relaxation:
- `le_triangle_radius_cross`
- `one_le_mul_mul_one`
- `le_radius_of_sum_and_cross`
- `zle_reciprocal_pair_of_sum_le`
- `zle_add_le_neg_add_of_bounds`
- `le_cross_of_triangle_slack` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets

open_ipra
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rewrite a triangle-radius cross bound into the `Q * V_D * one` form. -/
theorem le_triangle_radius_cross (A Q U_D V_D U_t V_t : PTm n)
    (h : Γ ⊢[PRAAx] le ((A * V_D + U_D * Q) * V_t) (U_t * (Q * V_D))) :
    Γ ⊢[PRAAx] le ((A * V_D + U_D * Q) * V_t) (U_t * (Q * V_D * one)) :=
  le_congr (.eqRefl _) (by ipra_ring) h

/-- Positivity of the triangle-radius denominator `Q * V_D * one`. -/
theorem one_le_mul_mul_one (Q V_D : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hVD : Γ ⊢[PRAAx] le one V_D) :
    Γ ⊢[PRAAx] le one (Q * V_D * one) :=
  le_congr (.eqRefl _) (by ipra_ring) (Common.one_le_mul Q V_D hQ hVD)

/-- Cross-multiply a triangle-sum ratio bound `(A * V_D + U_D * Q) / (Q * V_D)` to `U_t / V_t`. -/
theorem le_radius_of_sum_and_cross (a A Q U_D V_D U_t V_t d : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hVD : Γ ⊢[PRAAx] le one V_D)
    (h1 : Γ ⊢[PRAAx] le (a * (Q * V_D)) ((A * V_D + U_D * Q) * d))
    (hcross : Γ ⊢[PRAAx] le ((A * V_D + U_D * Q) * V_t) (U_t * (Q * V_D))) :
    Γ ⊢[PRAAx] le (a * V_t) (U_t * d) :=
  mul_le_of_ratio_le_and_cross_le a (A * V_D + U_D * Q) (Q * V_D) U_t V_t d
    (Common.one_le_mul Q V_D hQ hVD) h1 hcross

/-- Transitivity for a weighted reciprocal-pair valuation bound. -/
theorem zle_reciprocal_pair_of_sum_le (w d a b B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (w + d) B)
    (h2 : Γ ⊢[PRAAx] zle B (-(a + b))) :
    Γ ⊢[PRAAx] zle (w + d) (-(a + b)) := by
  ipra_zle zsl h1 + zsl h2

/-- Combine separate bounds `w ≤ -a` and `d ≤ -b` into `w + d ≤ -(a + b)`. -/
theorem zle_add_le_neg_add_of_bounds (w d a b : ZT n)
    (hw : Γ ⊢[PRAAx] zle w (-a))
    (hd : Γ ⊢[PRAAx] zle d (-b)) :
    Γ ⊢[PRAAx] zle (w + d) (-(a + b)) := by
  ipra_zle zsl hw + zsl hd

/-- Relax the error term `E₁ ≤ E₂` inside a triangle-radius cross bound. -/
theorem le_cross_of_triangle_slack (E₁ E₂ U_D Q V_D U_t V_t : PTm n)
    (hE : Γ ⊢[PRAAx] le E₁ E₂)
    (hcross : Γ ⊢[PRAAx] le ((E₂ * V_D + U_D * Q) * V_t) (U_t * (Q * V_D))) :
    Γ ⊢[PRAAx] le ((E₁ * V_D + U_D * Q) * V_t) (U_t * (Q * V_D)) :=
  le_trans (mul_le_mul_right V_t (add_le_add_right (U_D * Q) (mul_le_mul_right V_D hE))) hcross

#print axioms le_triangle_radius_cross
#print axioms one_le_mul_mul_one
#print axioms le_radius_of_sum_and_cross
#print axioms zle_reciprocal_pair_of_sum_le
#print axioms zle_add_le_neg_add_of_bounds
#print axioms le_cross_of_triangle_slack

end LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets
