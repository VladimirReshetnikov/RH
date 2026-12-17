import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReaderDual

/-! # Reading a stabilized frame in the order dual, isotropic, retained

The first rows are exactly the prescribed integral reader. The remaining
rows pair against the common and retained columns together. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat shiftPermMat determinant_blockDiag_id_right)
open RationalBlockTriangular (transpose_hcatMat matMul_vcat_left matMul_blockDiag_vcat matEq_vcatMat
  transpose_shiftPermMat shiftPerm_inv_left)
open RationalDivision (rationalEq_trans)
open RationalLocalDefect (matEq_shiftPerm_vcat)
open RationalLocalJacobi (vcatMat_assoc matEq_dim_congr)
open RationalMatrixAlgebra
open RationalOrthogonalDeterminant (abs_det)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J b : PTm n}

def pairRows (J X b m : PTm n) := matMul (transpose X b m) J m b b

def dualFirst (k p : PTm n) := blockDiagMat (shiftPermMat k k) (identityMat p) (k+k) p

theorem dual_first_abs (k p : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (dualFirst k p) (k+k+p))) (natCode one) :=
  rationalEq_trans (abs_congr (determinant_blockDiag_id_right _ (k+k) p))
    (abs_det _ _ (matEq_trans (matMul_congr_left _ _ _ _ (transpose_shiftPermMat k k))
      (shiftPerm_inv_left k k)))

theorem pair_rows (J X Y b k p : PTm n) :
    Γ ⊢[PRAAx] matEq (pairRows J (hcatMat X Y b k p) b (k+p))
      (vcatMat (pairRows J X b k) (pairRows J Y b p) k p b) (k+p) b :=
  matEq_trans (matMul_congr_left J _ _ _ (transpose_hcatMat X Y b k p))
    (matMul_vcat_left _ _ J k p b b)

theorem stabilized_rows (U W R k p : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J b)) :
    let D := readerDual J R b k
    let Z := stabilize U D W b k p
    let L := hcatMat U W b k p
    Γ ⊢[PRAAx] matEq (matMul (dualFirst k p) (pairRows J Z b (k+k+p)) (k+k+p) (k+k+p) b)
      (vcatMat R (pairRows J L b (k+p)) k (k+p) b) (k+k+p) b := by
  intro D Z L
  let X := pairRows J U b k
  let Y := pairRows J W b p
  have rows := matEq_trans (pair_rows (Γ := Γ) J (hcatMat U D b k k) W b (k+k) p)
    (matEq_vcatMat (matEq_trans (pair_rows J U D b k k)
      (matEq_vcatMat (matEq_refl X k b) (dual_reader R k sj nz))) (matEq_refl Y p b))
  refine matEq_trans (matMul_congr_right _ _ _ _ rows)
    (matEq_trans (matMul_blockDiag_vcat _ _ _ _ (k+k) p b) ?_)
  exact matEq_trans (matEq_vcatMat (matEq_shiftPerm_vcat X R k k b) (matMul_id_left Y p b))
    (matEq_trans (vcatMat_assoc R X Y k k p b)
      (matEq_dim_congr (add_assoc k k p).eqSymm (.eqRefl _)
        (matEq_vcatMat (matEq_refl R k b) (matEq_symm (pair_rows J U W b k p)))))

#print axioms dual_first_abs
#print axioms stabilized_rows

end LeanProofs.IPRA.Analysis.RationalBorderMetric
