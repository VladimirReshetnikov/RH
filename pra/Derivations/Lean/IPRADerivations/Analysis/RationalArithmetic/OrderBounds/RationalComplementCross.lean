import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductCrossBound
import IPRADerivations.Core.LinearCombination

/-! # Comparison of a fractional factor against a factor at least one

The input may be a noncanonical code. Clearing its denominator by
multiplication gives literal equality with the natural numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalAlgebra (multiply_commutative multiply_monotone_right)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize_integer)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalOrderLaws (rationalLE_of_rationalEq_right)
open RationalSignedInteger (natCode natCode_congr natCode_multiply natCode_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g R T r : PTm n}

theorem clear_fraction (ht : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] rationalEq (fraction R T) f) :
    Γ ⊢[PRAAx] multiply f (natCode T) ≐ natCode R := by
  refine (multiply_rationalEq_congr hf (rationalEq_refl (natCode T))).eqSymm.eqTrans ?_
  refine (multiply_commutative _ _).eqTrans ((nat_mul_fraction ht (.eqRefl (T*R))).eqTrans ?_)
  exact (normalize_integer _ (ZT.ofNat R) _ ht (by ipra_lc)).eqTrans
    (normalize_integer _ _ _ (le_refl _) (by ipra_lc)).eqSymm

theorem cross_of_fraction (ht : Γ ⊢[PRAAx] le one T)
    (hg : Γ ⊢[PRAAx] rationalLE scalarOne g)
    (hf : Γ ⊢[PRAAx] rationalEq (fraction (pw R r) (pw T r)) f) :
    Γ ⊢[PRAAx] cross f g R T r := by
  have hd := pw_one_le ht r
  have nonneg := fraction_order zero one (pw R r) (pw T r) (le_refl _) hd
    (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
  refine .andI (rationalLE_of_rationalEq_right hf nonneg) ?_
  have unit := (natCode_multiply (Γ := Γ) one (pw R r)).eqTrans (natCode_congr (one_mul _))
  exact rationalLE_congr (unit.eqTrans (clear_fraction hd hf).eqSymm) (.eqRefl _)
    (multiply_monotone_right _ _ _ (natCode_nonnegative _) hg)

#print axioms clear_fraction
#print axioms cross_of_fraction

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
