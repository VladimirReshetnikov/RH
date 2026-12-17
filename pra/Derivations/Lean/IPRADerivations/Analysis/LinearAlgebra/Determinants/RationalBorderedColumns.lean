import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices

/-! # Determinant from a prescribed set of final columns

If adding combinations of the first columns to the last ones clears
their upper block, the determinant factors without inverting either block. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (interchange upper split_rows)
open RationalBlockTriangular (zeroMat matEq_hcatMat blockUpperTri determinant_blockUpperTri
  determinant_blockLowerTri)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_multiply_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private rationalEq_multiply_one_right from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices

variable {n : ℕ} {Γ : List (Fm PTm n)} {W Y R j h : PTm n}

def initial (j h : PTm n) := vcatMat (identityMat j) (zeroMat h j) j h j

def leading (W j h : PTm n) :=
  matMul (upper j h) (matMul W (initial j h) (j+h) (j+h) j) j (j+h) j

theorem determinant_of_columns {A C : PTm n}
    (first : Γ ⊢[PRAAx] matEq (matMul W (initial j h) (j+h) (j+h) j)
      (vcatMat A C j h j) (j+h) j)
    (last : Γ ⊢[PRAAx] matEq (matMul W (vcatMat Y (identityMat h) j h h) (j+h) (j+h) h)
      (vcatMat (zeroMat j h) R j h h) (j+h) h) :
    Γ ⊢[PRAAx] rationalEq (determinant W (j+h))
      (multiply (determinant A j) (determinant R h)) := by
  let S := blockUpperTri (identityMat j) Y (identityMat h) j h
  have unit := rationalEq_trans (determinant_blockUpperTri (Γ := Γ) (identityMat j) Y (identityMat h) j h)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat j) (determinant_identityMat h))
      (rationalEq_multiply_one_right _))
  have keep := rationalEq_trans (determinant_matMul W S (j+h))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) unit)
      (rationalEq_multiply_one_right _))
  have lower := matEq_trans (matMul_congr_right W (j+h) (j+h) (j+h)
      (matEq_symm (interchange (identityMat j) Y (zeroMat h j) (identityMat h) j h j h)))
    (matEq_trans (matMul_hcat_right _ _ _ _ _ _ _)
      (matEq_trans (matEq_hcatMat first last) (interchange A (zeroMat j h) C R j h j h)))
  exact rationalEq_trans (rationalEq_symm keep)
    (rationalEq_trans (determinant_congr_matEq _ _ _ lower) (determinant_blockLowerTri A C R j h))

theorem determinant_of_last
    (last : Γ ⊢[PRAAx] matEq (matMul W (vcatMat Y (identityMat h) j h h) (j+h) (j+h) h)
      (vcatMat (zeroMat j h) R j h h) (j+h) h) :
    Γ ⊢[PRAAx] rationalEq (determinant W (j+h))
      (multiply (determinant (leading W j h) j) (determinant R h)) :=
  determinant_of_columns (split_rows _ j h j) last

#print axioms determinant_of_columns
#print axioms determinant_of_last

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
