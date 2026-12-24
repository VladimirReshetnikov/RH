import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1Product

/-! # Two product inequalities from the same Gaussian error bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.GaussianL1

open_ipra
open ComplexLogarithmRemainder (mul scale)
open GaussianRootAlgebra (sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q a b c E : PTm n}

theorem scaled_product
    (err : Γ ⊢[PRAAx] le (two * norm1 (sub (scale Q c) (mul a b))) E) :
    Γ ⊢[PRAAx] le (Q * norm1 c) (two * norm1 a * norm1 b + E) := by
  have h := norm1_le_add_diff (Γ := Γ) (scale Q c) (mul a b)
  refine le_trans (le_congr (norm1_scale _ _) (.eqRefl _) h) (Common.add_le_add ?_ ?_)
  · exact le_trans (norm1_multiply _ _) (le_of_eq_add (d := norm1 a * norm1 b) (by ipra_ring))
  · exact le_trans (le_of_eq_add (d := norm1 (sub (scale Q c) (mul a b))) (by ipra_ring)) err

theorem scaled_factors
    (err : Γ ⊢[PRAAx] le (two * norm1 (sub (scale Q c) (mul a b))) E) :
    Γ ⊢[PRAAx] le (norm1 a * norm1 b) (two * Q * norm1 c + E) := by
  have h := norm1_le_add_diff_right (Γ := Γ) (scale Q c) (mul a b)
  have high := le_congr (.eqRefl _) (congrAdd (norm1_scale _ _) (.eqRefl _)) h
  refine le_trans (factors_le _ _) (le_trans (mul_le_mul_left two high) ?_)
  exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left (two * Q * norm1 c) err)

#print axioms scaled_product
#print axioms scaled_factors

end LeanProofs.IPRA.Analysis.GaussianL1
