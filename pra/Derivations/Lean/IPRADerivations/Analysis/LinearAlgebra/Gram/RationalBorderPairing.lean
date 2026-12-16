import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Pairing two concatenated column families

A vanishing upper-right pairing makes the product block lower triangular.
This determinant factorization requires neither symmetry nor invertibility. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat blockLowerTri determinant_blockLowerTri matEq_hcatMat
  matEq_vcatMat transpose_hcatMat matMul_vcat_left matMul_zero_right matMul_zero_left)
open RationalDivision (rationalEq_trans)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_rows (H X Y W b p q r : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (hcatMat X Y b p q) b (p+q)) H (p+q) b b) W (p+q) b r)
      (vcatMat (matMul (matMul (transpose X b p) H p b b) W p b r)
        (matMul (matMul (transpose Y b q) H q b b) W q b r) p q r) (p+q) r := by
  have adj := matEq_trans (matMul_congr_left H (p+q) b b (transpose_hcatMat (Γ := Γ) X Y b p q))
    (matMul_vcat_left _ _ H p q b b)
  exact matEq_trans (matMul_congr_left W (p+q) b r adj) (matMul_vcat_left _ _ W p q b r)

theorem pairing_lower (H X Y A B b p q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b p) H p b b) B p b q) (zeroMat p q) p q) :
    Γ ⊢[PRAAx] matEq (pairing H (hcatMat X Y b p q) (hcatMat A B b p q) b (p+q))
      (blockLowerTri (pairing H X A b p) (matMul (matMul (transpose Y b q) H q b b) A q b p)
        (pairing H Y B b q) p q) (p+q) (p+q) := by
  refine matEq_trans (pairing_rows H X Y (hcatMat A B b p q) b p q (p+q)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ A B p b p q) (matEq_hcatMat (matEq_refl _ p p) orth)
  exact matMul_hcat_right _ A B q b p q

theorem determinant_border (H X Y A B b p q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b p) H p b b) B p b q) (zeroMat p q) p q) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (pairing H (hcatMat X Y b p q) (hcatMat A B b p q) b (p+q)) (p+q))
      (multiply (determinant (pairing H X A b p) p) (determinant (pairing H Y B b q) q)) :=
  rationalEq_trans (determinant_congr_matEq _ _ _ (pairing_lower H X Y A B b p q orth))
    (determinant_blockLowerTri _ _ _ p q)

/-- The two zero blocks are products with a common zero matrix. -/
theorem vcat_zero (p q r : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (zeroMat p r) (zeroMat q r) p q r) (zeroMat (p+q) r) (p+q) r := by
  have split := matMul_vcat_left (Γ := Γ) (zeroMat p zero) (zeroMat q zero) (zeroMat zero r) p q zero r
  have both := matEq_vcatMat (matMul_zero_right (Γ := Γ) p zero r (zeroMat p zero))
    (matMul_zero_right q zero r (zeroMat q zero))
  exact matEq_trans (matEq_symm (matEq_trans split both)) (matMul_zero_right _ _ _ _)

theorem hcat_zero (r p q : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (zeroMat r p) (zeroMat r q) r p q) (zeroMat r (p+q)) r (p+q) := by
  have split := matMul_hcat_right (Γ := Γ) (zeroMat r zero) (zeroMat zero p) (zeroMat zero q) r zero p q
  have both := matEq_hcatMat (matMul_zero_left (Γ := Γ) r zero p (zeroMat zero p))
    (matMul_zero_left r zero q (zeroMat zero q))
  exact matEq_trans (matEq_symm (matEq_trans split both)) (matMul_zero_left _ _ _ _)

theorem orthogonal_hcat_left (H X Y W b p q r : PTm n)
    (hx : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b p) H p b b) W p b r) (zeroMat p r) p r)
    (hy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Y b q) H q b b) W q b r) (zeroMat q r) q r) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (hcatMat X Y b p q) b (p+q)) H (p+q) b b) W (p+q) b r)
      (zeroMat (p+q) r) (p+q) r :=
  matEq_trans (pairing_rows H X Y W b p q r) (matEq_trans (matEq_vcatMat hx hy) (vcat_zero p q r))

theorem orthogonal_hcat_right (H X Y W b p q r : PTm n)
    (hx : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose W b r) H r b b) X r b p) (zeroMat r p) r p)
    (hy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose W b r) H r b b) Y r b q) (zeroMat r q) r q) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose W b r) H r b b) (hcatMat X Y b p q) r b (p+q))
      (zeroMat r (p+q)) r (p+q) :=
  matEq_trans (matMul_hcat_right _ X Y r b p q) (matEq_trans (matEq_hcatMat hx hy) (hcat_zero r p q))

#print axioms determinant_border
#print axioms orthogonal_hcat_left
#print axioms orthogonal_hcat_right

end LeanProofs.IPRA.Analysis.RationalBorderPairing
