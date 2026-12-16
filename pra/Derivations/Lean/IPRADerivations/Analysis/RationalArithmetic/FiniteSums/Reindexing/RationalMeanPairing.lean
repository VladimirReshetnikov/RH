import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalOrbitPairing

/-! # Test an invariant coefficient vector against the permutation mean -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open RationalFiniteSum (term sum termwiseEq sum_ext subst_term subst_sum)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode)
open RationalEnergyComparison (paired_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPermutationSum (permutes subst_permutes reindexes subst_reindexes reindex_at sum_eq)
open RationalAlgebra (add_congr multiply_add multiply_commutative)
open RationalArithmetic (add)
open RationalSumAdditivity (added_term sum_additive)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalDivision (multiply_zero_left multiply_zero_right multiply_one_left add_rationalEq_congr
  rationalEq_recode rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalSyntheticBounds (natCode_congr subst_natCode)
open RationalNaturalProducts (multiply_split_nat multiply_interchange)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
open RationalSumLinearity (scaledBody)
open RationalDivision (reciprocal positive_nonzero multiply_reciprocal_left subst_reciprocal
  rationalEq_trans rationalEq_symm)
open RationalAlgebra (multiply_associative)
open RationalOrthogonalBasis (positive_of_le_pos rationalLE_of_rationalEq)
open GaussianRationalSyntheticBounds (natCode_order)
open private positive_natCode_one from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

theorem dot_scale (c f : PTm 2) (N x y r : PTm n) :
    Γ ⊢[PRAAx] dot c (scaledBody f) N x (pairT r y) ≐ multiply r (dot c f N x y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT]
  apply rationalEq_of_eq
  refine (dot_at _ _ _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) (scaled_term _ _ _ _)).eqTrans ?_
  exact (multiply_interchange _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (dot_at _ _ _ _ _).eqSymm).eqTrans (scaled_term _ _ _ _).eqSymm)

def mean (p f : PTm 2) := scaledBody (total p f)

def meanData (K z y : PTm n) := pairT (reciprocal (natCode K)) (args K z y)

ipra_subst meanData [subst_pairT,subst_reciprocal,subst_natCode,subst_args]

theorem dot_mean (f : PTm 2) (y : PTm n) {p q c : PTm 2} {N K x z : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] invariant p q c N K x z) :
    Γ ⊢[PRAAx] rationalEq (dot c (mean p f) N x (meanData K z y)) (dot c f N x y) := by
  have pos := positive_of_le_pos positive_natCode_one (natCode_order _ _ hK)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  refine (dot_scale _ _ _ _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) ((dot_total f y h K).impE (le_refl K))).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_reciprocal_left _ (positive_nonzero pos)) (.eqRefl _)).eqTrans
      (multiply_one_left _))

theorem mean_bound (f : PTm 2) {p q c : PTm 2} {N K x y z k d s : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] invariant p q c N K x z)
    (hk : Γ ⊢[PRAAx] le one k)
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (k*(d*d))) (squares c N x)) (natCode one))
    (large : Γ ⊢[PRAAx] rationalLE (squares (mean p f) N (meanData K z y)) (natCode (k*(s*s)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (dot c f N x y)) (natCode s) :=
  rationalLE_congr (RationalDivision.multiply_rationalEq_congr (rationalEq_refl _) (dot_mean f y hK h))
    (.eqRefl _) (dot_bound c (mean p f) hk small large)

#print axioms dot_mean
#print axioms mean_bound

end LeanProofs.IPRA.Analysis.RationalSignedPairing
