import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalWeightedPrefix
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalProductLowerTransfer

/-! # Recovering a weight from a lower bound on a rational product

The comparison uses a common scale V. Its size disappears from
the final natural inequality because V is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (product_lower_transfer)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_bound {P A H a h T W V D r b : PTm n}
    (comparison : Γ ⊢[PRAAx] cross P A T (W*V) r)
    (hv : Γ ⊢[PRAAx] le one V)
    (ht : Γ ⊢[PRAAx] le T (b * (D*V)))
    (low : Γ ⊢[PRAAx] rationalLE (fraction one two) (multiply P H))
    (ha : Γ ⊢[PRAAx] rationalLE A (natCode a))
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero H)
    (high : Γ ⊢[PRAAx] rationalLE H (natCode h)) :
    Γ ⊢[PRAAx] le (pw W r) (two*a*pw (b*D) r*h) := by
  have bound := product_lower_transfer comparison.andE₁ pos low comparison.andE₂ ha high
  have num := le_congr (.eqRefl _) (pw_mul_bases (b*D) V r)
    (pw_le_pw r (le_congr (.eqRefl _) (mul_assoc b D V).eqSymm ht))
  have scaled := le_trans bound (mul_le_mul_right h (mul_le_mul_left (two*a) num))
  apply Common.mul_cancel_le (pw_one_le hv r)
  exact le_congr ((pw_mul_bases W V r).eqTrans (mul_comm _ _)) (by ipra_ring) scaled

#print axioms weight_bound

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
