import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfAbsorption

/-! # A natural bound from a rational product bounded below by one half -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open GaussianEuclideanDistanceName (fraction)
open RationalAlgebra (multiply_add multiply_associative multiply_congr multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalProducts (multiply_interchange)
open RationalSignedInteger (natCode natCode_add natCode_congr natCode_multiply natCode_nonnegative
  natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply the lower bound by T and the upper bound by H.
The comparison uses no division, so zero natural factors are allowed. -/
theorem product_lower_transfer {P H A a h T R : PTm n}
    (hp : Γ ⊢[PRAAx] rationalLE scalarZero P)
    (hh : Γ ⊢[PRAAx] rationalLE scalarZero H)
    (low : Γ ⊢[PRAAx] rationalLE (fraction one two) (multiply P H))
    (cap : Γ ⊢[PRAAx] rationalLE (multiply P (natCode T)) (multiply A (natCode R)))
    (ha : Γ ⊢[PRAAx] rationalLE A (natCode a))
    (hH : Γ ⊢[PRAAx] rationalLE H (natCode h)) :
    Γ ⊢[PRAAx] le T (two*a*R*h) := by
  have pt := transitive cap (rationalLE_congr (.eqRefl _) (natCode_multiply a R)
    (multiply_monotone_right _ _ _ (natCode_nonnegative R) ha))
  have pos := product_nonneg hp (natCode_order zero T (zero_le T))
  have upper := rationalLE_congr
    ((multiply_associative P (natCode T) H).eqTrans (multiply_interchange _ _ _))
    (natCode_multiply (a*R) h) (rationalLE_mul_nonneg pos hh pt hH)
  have half := transitive (multiply_monotone (natCode T) _ _ (natCode_nonnegative T) low) upper
  apply le_of_natCode_le
  refine rationalLE_congr ?_ ?_ (rationalLE_add_nonneg half half)
  · exact ipra_chain [(multiply_add _ _ _).eqSymm, multiply_congr (.eqRefl _) half_add_half,
      natCode_multiply T one, natCode_congr (Common.mul_one_right T)]
  · exact (natCode_add _ _).eqTrans (natCode_congr (by ipra_ring))

#print axioms product_lower_transfer

end LeanProofs.IPRA.Analysis.RationalOrderLaws
