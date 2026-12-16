import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGramLeft

/-! # Orthogonal projection contracts the total squared norm of an operator family -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matMul_zero_right)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_right hsInner_scale_right hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr_matEq matTrace_mul_cyclic)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data subst_weighted)
open RationalFiniteSum (sum subst_sum sum_succ sum_ext termwiseEq subst_term)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalRowSpanGaussianEmbedding (column_body_at)
open GaussianRationalRowSpan (subst_columnData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDivision (multiply_rationalEq_congr)
open RationalSymmetricFactorization (symmetric_at)

open RationalSumAdditivity (sum_additive added_term)
open RationalFiniteSum (sum_monotone termwiseLE)
open RationalArgmin (subst_rationalLE)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody)
open RationalProjectedEnergy (twice_inner)
open RationalEnergyComparison (cancel_add)
open RationalArithmetic (add)

theorem pairing_bound (X Y : PTm 2) (N x y : PTm n) {G H s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let C := pairing Y X G H s N y x
    Γ ⊢[PRAAx] rationalLE (add C C) (add (pairing Y Y G H s N y y) (pairing X X G H s N x x)) := by
  intro C
  let J := cross Y X G H s N y x
  refine rationalLE_congr (sum_additive diagSumBody diagSumBody N J J)
    (sum_additive diagSumBody diagSumBody N _ _) ?_
  apply sum_monotone
  unfold termwiseLE J
  ipra_enter [hi] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,
    subst_rationalLE,subst_term,subst_pairT,subst_cross]
  refine rationalLE_congr (added_term _ _ _ _ _).eqSymm (added_term _ _ _ _ _).eqSymm ?_
  simp only [RationalFiniteSum.term,inst2_diagSumBody]
  refine rationalLE_congr (add_congr (cross_at _ _ _ _ _ _ _ hi hi).eqSymm
      (cross_at _ _ _ _ _ _ _ hi hi).eqSymm)
    (add_congr (cross_at _ _ _ _ _ _ _ hi hi).eqSymm (cross_at _ _ _ _ _ _ _ hi hi).eqSymm) ?_
  exact twice_inner gs gp hs hp

def mass (X : PTm 2) (G H s N x : PTm n) := pairing X X G H s N x x

ipra_subst mass [subst_pairing]

theorem contraction {X Y : PTm 2} {G H M s N x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (h : Γ ⊢[PRAAx] mixes X Y M s N x y) :
    Γ ⊢[PRAAx] rationalLE (mass Y G H s N y) (mass X G H s N x) := by
  have e := projected_pairing gs hs hp sym idem h
  exact cancel_add (rationalLE_congr (add_congr e.eqSymm e.eqSymm) (.eqRefl _)
    (pairing_bound X Y N x y gs gp hs hp))

#print axioms contraction

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
