import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealification
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceComplexGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback

/-! # Complex scalars on a rational realification

Multiplication by a + i b scales both the Euclidean and alternating forms
of a coordinate plane by a² + b². Tensoring gives the same identity on
any realified form, including direct sums with arbitrary weights. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra

open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalBlockTriangular (matAdd subst_matAdd matNeg matNeg_congr_matEq matAdd_congr_matEq)
open RationalBorderMetric (cross cross_scale gram_add_cancel)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalGramPullback (metricGram_id_basis)
open RationalKroneckerProduct (matKron subst_matKron metricGram_matKron matKron_congr_matEq
  matKron_scale_right)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add scaleMat_neg)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalNaturalScaling (scalar_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarNormSq (a b : PTm n) := add (multiply a a) (multiply b b)

def scalarPlane (a b : PTm n) :=
  matAdd (scaleMat a (identityMat two) two two) (scaleMat b J two two) two two

def scalarAction (a b s : PTm n) := matKron (identityMat s) (scalarPlane a b) s s two two

ipra_subst scalarNormSq [subst_add,subst_multiply]
ipra_subst scalarPlane [subst_matAdd,subst_scaleMat,subst_identityMat,subst_J]
ipra_subst scalarAction [subst_matKron,subst_identityMat,subst_scalarPlane]

theorem plane_gram (a b : PTm n) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] matEq (metricGram I (scalarPlane a b) two two)
      (scaleMat (scalarNormSq a b) I two two) two two := by
  intro I
  have skew : Γ ⊢[PRAAx] matEq (cross I J I two two two)
      (matNeg (cross I I J two two two) two two) two two := by
    dsimp only [cross,I]
    ipra_mat_expr [transpose_J (Γ := Γ)]
  have iso : Γ ⊢[PRAAx] matEq (metricGram I J two two) I two two :=
    matEq_trans (matMul_congr_left J two two two (matMul_id_right _ _ _)) gram_J
  have swap := matEq_trans (cross_scale (Γ := Γ) I J I two two b a)
    (scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative _ _)) skew)
  have mix := matEq_trans swap (matEq_trans (scaleMat_neg _ _ two two)
    (matNeg_congr_matEq (matEq_symm (cross_scale I I J two two a b))))
  have left := matEq_trans (metricGram_scale_basis I a I two two)
    (scaleMat_congr_matEq (rationalEq_refl _) (metricGram_id_basis (Γ := Γ) I two))
  have right := matEq_trans (metricGram_scale_basis I b J two two)
    (scaleMat_congr_matEq (rationalEq_refl _) iso)
  exact matEq_trans (gram_add_cancel mix) (matEq_trans (matAdd_congr_matEq left right)
    (scalar_add _ _ _ _ _))

theorem plane_alternating (a b : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram J (scalarPlane a b) two two)
      (scaleMat (scalarNormSq a b) J two two) two two := by
  let Q := scalarPlane a b
  have comm : Γ ⊢[PRAAx] matEq (matMul J Q two two two) (matMul Q J two two two) two two := by
    dsimp only [Q,scalarPlane]
    ipra_mat_expr
  let T := transpose Q two two
  have h := matEq_trans (matEq_symm (matMul_congr_left Q two two two (matMul_id_right T two two)))
    (plane_gram (Γ := Γ) a b)
  exact ipra_chain matEq_trans [matMul_replace_right T two comm, matMul_replace_left J two h,
    scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left J two two)]

theorem tensor_similarity (a b X s : PTm n) {K : PTm n}
    (hk : Γ ⊢[PRAAx] matEq (metricGram K (scalarPlane a b) two two)
      (scaleMat (scalarNormSq a b) K two two) two two) :
    let H := matKron X K s s two two
    Γ ⊢[PRAAx] matEq (metricGram H (scalarAction a b s) (s*two) (s*two))
      (scaleMat (scalarNormSq a b) H (s*two) (s*two)) (s*two) (s*two) :=
  matEq_trans (metricGram_matKron X K (identityMat s) (scalarPlane a b) s s two two)
    (matEq_trans (matKron_congr_matEq (metricGram_id_basis X s) hk)
      (matKron_scale_right _ _ _ _ _ _ _))

theorem scalar_similarity (a b X Y s : PTm n) :
    let H := realify X Y s s
    Γ ⊢[PRAAx] matEq (metricGram H (scalarAction a b s) (s*two) (s*two))
      (scaleMat (scalarNormSq a b) H (s*two) (s*two)) (s*two) (s*two) :=
  matEq_trans (metricGram_add_metric _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (tensor_similarity a b X s (plane_gram a b))
      (tensor_similarity a b Y s (plane_alternating a b))) (matEq_symm (scaleMat_add _ _ _ _ _)))

#print axioms plane_gram
#print axioms plane_alternating
#print axioms tensor_similarity
#print axioms scalar_similarity

end LeanProofs.IPRA.Analysis.RationalRealification
