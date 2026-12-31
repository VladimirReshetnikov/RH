import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricSumBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumOperator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # A common operator estimate for rational weighted averages

The Gram matrix of a scalar multiple acquires the square of the
coefficient. This supplies the radii for the finite sum estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalSumOperator

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_scaleMat)
open RationalMatrixAlgebra (matEq_refl matEq_symm matEq_trans)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrderLaws (sq_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe posSemiDef)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W : PTm 2}
  {G H A m k N y x R K : PTm n}

theorem scale_rational_bound (a : PTm n)
    (h : Γ ⊢[PRAAx] loewnerLe (metricGram G A m k) (scaleMat R H k k) k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (scaleMat a A m k) m k)
      (scaleMat (multiply R (multiply a a)) H k k) k :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_scale_basis _ _ _ _ _))
    (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative _ _)) (matEq_refl _ _ _)))
    (loewnerLe_scaleMat _ _ _ _ (sq_nonneg _) h)

theorem weighted_each_bound (W : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] eachBound F N y G H m m R) :
    Γ ⊢[PRAAx] eachRationalBound (weightedBody W F) W N (data x y m) x G H m m R := by
  unfold eachRationalBound
  ipra_enter [hi] with [h] using [subst_eachBound,subst_loewnerLe,subst_metricGram,
    subst_inst2,subst_data,subst_multiply,subst_scaleMat]
  ipra_rw [weighted_at W F _ _ _ _] using [subst_loewnerLe,subst_metricGram]
  exact scale_rational_bound _ (eachBelow_at h hi)

theorem weighted_operator_bound
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ph : Γ ⊢[PRAAx] posSemiDef H m) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (cap : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum W N x) K)
    (h : Γ ⊢[PRAAx] eachBound F N y G H m m R) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (weighted W F N x y m) m m)
      (scaleMat (multiply R (multiply K K)) H m m) m :=
  rational_sum_bound (le_refl m) (le_refl m) gs gp ph hr rows cap (weighted_each_bound W x h)

#print axioms scale_rational_bound
#print axioms weighted_each_bound
#print axioms weighted_operator_bound

end LeanProofs.IPRA.Analysis.RationalSumOperator
