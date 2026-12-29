import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Evaluating a translation by a repeated block

Compressing a repeated block between the same row and column in
each coordinate produces a scalar matrix. Clearing the translated
matrix first multiplies both compressed terms by the same factor.
These identities hold over the rationals for arbitrary rows and columns. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCharacteristicVariation (blockShift blockTranslate blockShift_scalarMat)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq)
open RationalLocalInversion (clearMat clearMatExp clearMatScale)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixScaling (scaleMat scalarMat subst_scalarMat scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_eq_mul_left)
open RationalSignedInteger (natCode)
open RationalSingleBlock (one_by_one single_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalEvaluation (m h u L A : PTm n) :=
  matMul (matMul (readRow m h L) A m (m*h) (m*h)) (inject m h u) m (m*h) m

def scalarEvaluation (h u L Z : PTm n) :=
  cell (matMul (matMul L Z one h h) u one h one) zero zero

ipra_subst rationalEvaluation [subst_matMul,subst_readRow,subst_inject]
ipra_subst scalarEvaluation [subst_cell,subst_matMul]

theorem evaluation_scale (m h u L A s : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (scaleMat s A (m*h) (m*h)))
      (scaleMat s (rationalEvaluation m h u L A) m m) m m :=
  matEq_trans (matMul_congr_left (inject m h u) m (m*h) m
    (scaleMat_mul_left s (readRow m h L) A m (m*h) (m*h)))
    (scaleMat_mul_right _ _ _ _ _ _)

theorem evaluation_blockShift (m h u L Z : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (blockShift Z m h))
      (scaleMat (scalarEvaluation h u L Z) (identityMat m) m m) m m := by
  let I := identityMat m
  let W := matMul L Z one h h
  let z := scalarEvaluation h u L Z
  have sing : Γ ⊢[PRAAx] matEq (matMul W u one h one) (scalarMat z one) one one :=
    one_by_one (rationalEq_of_eq (single_at z).eqSymm)
  have a := matEq_trans (matMul_matKron (Γ := Γ) I L I Z m m m one h h)
    (matKron_congr_matEq (matMul_id_left I m m) (matEq_refl W one h))
  have b := matEq_trans (matMul_matKron I W I u m m m one h one)
    (matEq_trans (matKron_congr_matEq (matMul_id_left I m m) sing) (blockShift_scalarMat m one z))
  have e := matEq_trans (matMul_congr_left (inject m h u) (m*one) (m*h) (m*one) a) b
  ipra_rw* [Common.mul_one_right m] at e using [subst_matEq,subst_matMul,subst_scalarMat]
  exact matEq_trans e (matEq_symm (matEq_trans (scaleMat_eq_mul_left z I m m) (matMul_id_right _ _ _)))

theorem evaluation_translate (m h u L A Z : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (blockTranslate A Z m h))
      (matAdd (rationalEvaluation m h u L A)
        (scaleMat (scalarEvaluation h u L Z) (identityMat m) m m) m m) m m := by
  let H := readRow m h L
  let J := inject m h u
  let t := m*h
  exact ipra_chain matEq_trans [
    matMul_congr_left J m t m (matMul_add_right H A (blockShift Z m h) m t t),
    matMul_add_left (matMul H A m t t) (matMul H (blockShift Z m h) m t t) J m t m,
    matAdd_congr_matEq (matEq_refl (rationalEvaluation m h u L A) m m) (evaluation_blockShift m h u L Z)]

theorem clearMatScale_natCode (p X r c : PTm n) :
    Γ ⊢[PRAAx] clearMatScale p X r c ≐ natCode (pw p (clearMatExp p X r c)) := by
  unfold clearMatScale RationalPrimeValuation.ratio natCode
  ipra_rw [pw_zero p]

theorem evaluation_clear_translate (p m h u L A Z : PTm n) :
    let X := blockTranslate A Z m h
    let D := pw p (clearMatExp p X (m*h) (m*h))
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (clearMat p X (m*h) (m*h)))
      (scaleMat (natCode D) (matAdd (rationalEvaluation m h u L A)
        (scaleMat (scalarEvaluation h u L Z) (identityMat m) m m) m m) m m) m m := by
  intro X D
  exact matEq_trans (evaluation_scale m h u L X (clearMatScale p X (m*h) (m*h)))
    (scaleMat_congr_matEq (rationalEq_of_eq (clearMatScale_natCode p X (m*h) (m*h)))
      (evaluation_translate m h u L A Z))

#print axioms evaluation_scale
#print axioms evaluation_blockShift
#print axioms evaluation_translate
#print axioms clearMatScale_natCode
#print axioms evaluation_clear_translate

end LeanProofs.IPRA.Analysis.RationalSplitColumn
