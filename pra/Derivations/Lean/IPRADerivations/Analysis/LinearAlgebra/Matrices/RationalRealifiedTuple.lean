import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorPieces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Compatibility of the tuple and complex metrics

The tuple of realified blocks is the realification of the tuple
of complex blocks. Both conventions put the real coordinate next
to the corresponding imaginary coordinate. No permutation of the
evaluation tables is needed to use the two descriptions together. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalBlockTriangular (matAdd_congr_matEq subst_matAdd)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron matKron_assoc matKron_add_right)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_congr_matEq subst_scaleMat)
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalOrthogonalBasis (symmetric_congr_matEq positivePivots_congr_matEq)
open RationalPositiveDefiniteEquivalence (subst_loewnerLe)
open RationalRealification (realify J)
open RationalSumOperator (eachBound eachBelow subst_eachBound eachBelow_at)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalTensorColumn (tuple tuple_symmetric tuple_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y b c G H K s m x N t : PTm n}
  {h w E : PTm 2}

ipra_subst pieceBounds [subst_lengths,subst_eachBound,subst_params]

theorem realify_tuple (X Y c b : PTm n) :
    Γ ⊢[PRAAx] matEq (realify (tuple X c b) (tuple Y c b) (c*b) (c*b))
      (tuple (realify X Y b b) c (b*two)) ((c*b)*two) ((c*b)*two) := by
  have e := matAdd_congr_matEq (matKron_assoc (Γ := Γ) (identityMat c) X (identityMat two) c c b two)
    (matKron_assoc (identityMat c) Y J c c b two)
  refine matEq_trans e ?_
  ipra_rw [mul_assoc c b two] using [subst_matEq,subst_matAdd]
  exact matEq_symm (matKron_add_right _ _ _ _ _ _ _)

theorem realify_tuple_metric (c : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric (realify X Y b b) (b*two))
    (hp : Γ ⊢[PRAAx] positivePivots (realify X Y b b) (b*two)) :
    let T := realify (tuple X c b) (tuple Y c b) (c*b) (c*b)
    Γ ⊢[PRAAx] symmetric T ((c*b)*two) ⋏ positivePivots T ((c*b)*two) := by
  have eq := matEq_symm (realify_tuple (Γ := Γ) X Y c b)
  refine .andI (symmetric_congr_matEq eq ?_) (positivePivots_congr_matEq eq ?_)
  · ipra_rw [mul_assoc c b two] using [subst_symmetric]
    exact tuple_symmetric c hs
  · ipra_rw [mul_assoc c b two] using [subst_positivePivots]
    exact tuple_positive c hs hp

theorem pieceBounds_metric (eq : Γ ⊢[PRAAx] matEq H K s s)
    (p : Γ ⊢[PRAAx] pieceBounds h w E s m x N G H t) :
    Γ ⊢[PRAAx] pieceBounds h w E s m x N G K t := by
  refine .andI p.andE₁ ?_
  have q := p.andE₂
  unfold eachBound eachBelow
  ipra_enter [hi] with [eq,q] using [subst_matEq,subst_eachBound,subst_scaleMat,
    subst_loewnerLe,subst_metricGram,subst_params,subst_inst2]
  exact loewnerLe_congr_matEq (matEq_refl _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) eq) (eachBelow_at q hi)

theorem realify_tuple_pieces
    (p : Γ ⊢[PRAAx] pieceBounds h w E (c*(b*two)) m x N G (tuple (realify X Y b b) c (b*two)) t) :
    Γ ⊢[PRAAx] pieceBounds h w E ((c*b)*two) m x N G
      (realify (tuple X c b) (tuple Y c b) (c*b) (c*b)) t := by
  refine pieceBounds_metric (matEq_symm (realify_tuple X Y c b)) ?_
  ipra_rw [mul_assoc c b two] using [subst_pieceBounds]
  exact p

#print axioms realify_tuple
#print axioms realify_tuple_metric
#print axioms pieceBounds_metric
#print axioms realify_tuple_pieces

end LeanProofs.IPRA.Analysis.RationalRowProducts
