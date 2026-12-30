import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassInsertion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointOperator

/-! # Reading one component of a tuple

The transpose of the injection is its adjoint for the orthogonal
sum of copies of a metric. Thus reading a component does not
increase squared length, regardless of the number of components. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalRowIndependence (transpose)
open RationalGramPullback (metricGram_congr_matEq)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq symmetric_matKron)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalMetricGraph (kron_one_left)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_eq_of_pair)
open RationalOrderLaws (positive_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe symmetric_identityMat positivePivots_identityMat
  positivePivots_matKron)
open RationalPositiveDefiniteInverse (stdBasisVec symmetric_to_matEq_transpose)
open RationalProjectedEnergy (adjoint_operator)
open RationalRepresentationOrder (scalar_one_positive)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c b i H : PTm n}

def tuple (H c b : PTm n) := matKron (identityMat c) H c c b b

def read (c b i : PTm n) := transpose (inject c b i) (c*b) b

theorem tuple_symmetric (c : PTm n) (hs : Γ ⊢[PRAAx] symmetric H b) :
    Γ ⊢[PRAAx] symmetric (tuple H c b) (c*b) :=
  symmetric_matKron _ _ _ _ (symmetric_identityMat c) hs

theorem tuple_positive (c : PTm n) (hs : Γ ⊢[PRAAx] symmetric H b)
    (hp : Γ ⊢[PRAAx] positivePivots H b) :
    Γ ⊢[PRAAx] positivePivots (tuple H c b) (c*b) :=
  positivePivots_matKron _ _ _ _ (symmetric_identityMat c) (positivePivots_identityMat c) hs hp

theorem tensor_intertwine (x H c b : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (tuple H c b) (insert x c b) (c*b) (c*b) b)
      (matMul (insert x c b) H (c*b) b b) (c*b) b := by
  have left := matEq_trans (matMul_matKron (Γ := Γ) (identityMat c) H x (identityMat b) c c one b b b)
    (matKron_congr_matEq (matMul_id_left _ _ _) (matMul_id_right _ _ _))
  have right := matEq_trans (matMul_matKron (Γ := Γ) x (identityMat b) (identityMat one) H c one one b b b)
    (matKron_congr_matEq (matMul_id_right _ _ _) (matMul_id_left _ _ _))
  ipra_rw [one_mul b] at left using [subst_matEq,subst_matMul]
  ipra_rw [one_mul b] at right using [subst_matEq,subst_matMul]
  exact ipra_chain matEq_trans with matEq_symm [left, ← right,
    matMul_congr_right _ _ _ _ (kron_one_left H b b)]

theorem tuple_adjoint (c i : PTm n) (hs : Γ ⊢[PRAAx] symmetric H b)
    (hp : Γ ⊢[PRAAx] positivePivots H b) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint (tuple H c b) H (inject c b i) (c*b) b)
      (read c b i) b (c*b) := by
  apply rectMetricAdjoint_eq_of_pair (symmetric_positive_nonzero _ _ hs hp)
  have e := transpose_congr_matEq (tensor_intertwine (Γ := Γ) (stdBasisVec c i) H c b)
  have rev := matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _))
    (matEq_trans e (transpose_matMul _ _ _ _ _))
  exact ipra_chain matEq_trans with matEq_symm [
    ← matMul_congr_left _ _ _ _ (symmetric_to_matEq_transpose hs), ← rev,
    matMul_congr_right _ _ _ _ (symmetric_to_matEq_transpose (tuple_symmetric c hs))]

theorem read_contraction (hs : Γ ⊢[PRAAx] symmetric H b)
    (hp : Γ ⊢[PRAAx] positivePivots H b) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] loewnerLe (metricGram H (read c b i) b (c*b)) (tuple H c b) (c*b) := by
  have e := loewnerLe_congr_matEq (matEq_symm (tuple_gram H b hi))
    (matEq_symm (scaleMat_one H b b)) (loewnerLe_refl _ _)
  have cap := adjoint_operator (tuple_symmetric c hs) (tuple_positive c hs hp) hs hp
    (positive_nonneg scalar_one_positive) e
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _) (tuple_adjoint c i hs hp))
    (scaleMat_one _ _ _) cap

#print axioms tuple_symmetric
#print axioms tuple_positive
#print axioms tensor_intertwine
#print axioms tuple_adjoint
#print axioms read_contraction

end LeanProofs.IPRA.Analysis.RationalTensorColumn
