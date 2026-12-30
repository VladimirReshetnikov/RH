import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassMetric

/-! # Inserting a vector at one weighted class

A column supported on a single class has squared length
divided by the order of the stabilizer. Concentration at one
class therefore costs no factor depending on the class count. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalClassMetric (blocks weight_at)
open RationalDivision (positive_nonzero reciprocal rationalEq_symm rationalEq_trans
  rationalEq_of_eq multiply_reciprocal_right rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalKroneckerProduct (matKron)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOperatorBound (scale_mono)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_of_rationalEq)
open RationalPositiveDefiniteEquivalence (quadForm_stdBasisVec loewnerLe posSemiDef)
open RationalPositiveDefiniteInverse (quadForm stdBasisVec)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i c b H a G x m : PTm n}

theorem insertion_bound (ph : Γ ⊢[PRAAx] posSemiDef H b)
    (q : Γ ⊢[PRAAx] rationalLE (quadForm G x m) a) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (matKron G H m m b b) (insert x m b) (m*b) b)
      (scaleMat a H b b) b :=
  loewnerLe_congr_matEq (matEq_symm (insertion_gram _ _ _ _ _)) (matEq_refl _ _ _) (scale_mono ph q)

def inject (c b i : PTm n) := insert (stdBasisVec c i) c b

theorem tuple_gram (H b : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] matEq (metricGram (matKron (identityMat c) H c c b b) (inject c b i) (c*b) b)
      H b b := by
  have unit := rationalEq_trans (quadForm_stdBasisVec (identityMat c) c i hi)
    (rationalEq_of_eq (identityMat_diag _ _ _ hi hi (.eqRefl _)))
  exact ipra_chain matEq_trans [insertion_gram _ _ _ _ _,
    scaleMat_congr_matEq unit (matEq_refl _ _ _),scaleMat_one H b b]

theorem class_gram (w : PTm 2) (H b z : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] matEq (metricGram (blocks w H c b z) (inject c b i) (c*b) b)
      (scaleMat (reciprocal (natCode (inst2 w i z))) H b b) b b := by
  let D := diagMat c (RationalClassMetric.weights w c z)
  have diag := (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans (weight_at w z hi)
  have eq := rationalEq_trans (quadForm_stdBasisVec D c i hi) (rationalEq_of_eq diag)
  exact matEq_trans (insertion_gram D H _ _ _) (scaleMat_congr_matEq eq (matEq_refl _ _ _))

theorem reciprocal_le_one (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] rationalLE (reciprocal (natCode a)) scalarOne := by
  have pos := positive_natCode_of_pos h
  exact cancel_positive_rationalLE pos (rationalLE_of_rationalEq
    (rationalEq_of_eq (multiply_reciprocal_right _ (positive_nonzero pos)).eqSymm)
    (rationalEq_symm (rationalEq_multiply_one_right _)) (natCode_order _ _ h))

theorem class_contraction {w : PTm 2} {z : PTm n}
    (ph : Γ ⊢[PRAAx] posSemiDef H b) (hi : Γ ⊢[PRAAx] lt i c)
    (order : Γ ⊢[PRAAx] le one (inst2 w i z)) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (blocks w H c b z) (inject c b i) (c*b) b) H b :=
  loewnerLe_congr_matEq (matEq_symm (class_gram w H b z hi)) (scaleMat_one _ _ _)
    (scale_mono ph (reciprocal_le_one order))

#print axioms insertion_bound
#print axioms tuple_gram
#print axioms class_gram
#print axioms reciprocal_le_one
#print axioms class_contraction

end LeanProofs.IPRA.Analysis.RationalTensorColumn
