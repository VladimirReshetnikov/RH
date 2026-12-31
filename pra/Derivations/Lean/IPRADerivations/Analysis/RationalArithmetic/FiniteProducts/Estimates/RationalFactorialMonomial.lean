import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalFactorialProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalMonomialBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # A product of factorially weighted rational powers

Multiplying through by the product of all factorials turns the
individual weights into the monomial of the multinomial bound.
Only factorials are cancelled, so the bases and natural multipliers
can vanish and the family can be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalFactorialProduct

open_ipra
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound (factorials_at)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product product_zero product_succ subst_product)
open RationalGaussianEmbedding (scalarZero)
open RationalMonomialBound (powers powers_at)
open RationalNaturalProducts (multiply_shuffle multiply_interchange)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_mul_nonneg)
open RationalPowerOrder (rational_power_nonneg rational_power_monotone)
open RationalRepresentationOrder (natCode_nonneg_rat nonneg_num_of_rationalLE_zero positive_natCode_of_pos)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_mono {F G r s : PTm n} (hF : Γ ⊢[PRAAx] le F G)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero r) (hrs : Γ ⊢[PRAAx] rationalLE r s) (d : PTm n) :
    Γ ⊢[PRAAx] rationalLE (weight F r d) (weight G s d) :=
  le_weight_of_mul_le (rationalLE_congr (weight_cancel F r d).eqSymm (.eqRefl _)
    (rationalLE_mul_nonneg (natCode_nonneg_rat F) (rational_power_nonneg hr d)
      (natCode_order F G hF) (rational_power_monotone hr hrs d)))

theorem factorial_product_positive (d : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] le one (ap2 (prodF (factorials d)) N z) := by
  apply prod_one_le_bounded
  ipra_enter [_hi]
  exact le_congr (.eqRefl _) (factorials_at _ _ _).eqSymm
    (LeanProofs.IPRA.AnalyticNumberTheory.Primes.factorial_positive _)

theorem scaled_succ (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (ap2 (prodF f) (succ N) x)) (product g (succ N) y) ≐
      multiply (multiply (natCode (ap2 (prodF f) N x)) (product g N y))
        (multiply (natCode (inst2 f N x)) (inst2 g N y)) :=
  (multiply_congr ((natCode_congr (prod_succ' f N x)).eqTrans (natCode_multiply _ _).eqSymm)
    (product_succ g N y)).eqTrans (multiply_shuffle _ _ _ _)

theorem clear_product (F r d : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (ap2 (prodF (factorials d)) N z)) (product (terms F r d) N z) ≐
      multiply (natCode (ap2 (prodF F) N z)) (product (powers r d) N (pairT z z)) := by
  ipra_induct N using [subst_multiply,subst_natCode,subst_product]
  · exact multiply_congr (natCode_congr ((prod_zero _ _).eqTrans (prod_zero _ _).eqSymm))
      ((product_zero _ _).eqTrans (product_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_multiply,subst_natCode,subst_product]
    refine (scaled_succ _ _ _ _ _).eqTrans ((multiply_congr ih ?_).eqTrans (scaled_succ _ _ _ _ _).eqSymm)
    rw [terms_at]
    exact ipra_chain [multiply_congr (natCode_congr (factorials_at _ _ _)) (.eqRefl _),
      weight_cancel _ _ _,multiply_congr (.eqRefl _) (powers_at _ _ _ _ _).eqSymm]

/-- The product of coefficients and the sums of bases and degrees suffice
to bound the whole product by a single factorial weight. -/
theorem finite (F r d : PTm 2) (N z : PTm n) (rows : Γ ⊢[PRAAx] nonnegativeRows r N z) :
    Γ ⊢[PRAAx] rationalLE (product (terms F r d) N z)
      (weight (ap2 (prodF F) N z) (RationalFiniteSum.sum r N z) (ap2 (sumF d) N z)) := by
  have h := multiply_monotone (natCode (ap2 (prodF F) N z)) _ _
    (nonneg_num_of_rationalLE_zero (natCode_nonneg_rat _)) (RationalMonomialBound.finite r d N z z rows)
  apply le_weight_of_mul_le
  apply cancel_positive_rationalLE (positive_natCode_of_pos (factorial_product_positive d N z))
  refine rationalLE_congr ?_ (multiply_interchange _ _ _) h
  exact ipra_chain [multiply_interchange _ _ _,multiply_congr (.eqRefl _) (clear_product F r d N z).eqSymm,
    multiply_interchange _ _ _]

/-- Transport the product estimate to upper bounds on the coefficient
and sum and an exact count of the total degree. -/
theorem of_bounds (F r d : PTm 2) (N z : PTm n) {K R D : PTm n}
    (rows : Γ ⊢[PRAAx] nonnegativeRows r N z) (hK : Γ ⊢[PRAAx] le (ap2 (prodF F) N z) K)
    (hR : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum r N z) R)
    (hD : Γ ⊢[PRAAx] ap2 (sumF d) N z ≐ D) :
    Γ ⊢[PRAAx] rationalLE (product (terms F r d) N z) (weight K R D) := by
  refine RationalArgmin.transitive (finite F r d N z rows) ?_
  refine rationalLE_congr (.eqRefl _) ?_
    (weight_mono hK (RationalNonnegativeFiniteSums.sum_nonnegative r N z rows) hR (ap2 (sumF d) N z))
  ipra_rw [hD] using [weight]

#print axioms weight_mono
#print axioms factorial_product_positive
#print axioms scaled_succ
#print axioms clear_product
#print axioms finite
#print axioms of_bounds

end LeanProofs.IPRA.Analysis.RationalFactorialProduct
