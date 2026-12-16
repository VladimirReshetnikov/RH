import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Splitting the Gram matrix of orthogonal column families

Both cross products must vanish for a general form. For a symmetric
form the second vanishing follows by transposition. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalSplit

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at transpose_zeroMat
  matEq_hcatMat matEq_vcatMat transpose_hcatMat matMul_vcat_left)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalLocalLattice (matMul_hcat_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tail_lt {i r m : PTm n} (lo : Γ ⊢[PRAAx] le r i) (hi : Γ ⊢[PRAAx] lt i (r+m)) :
    Γ ⊢[PRAAx] lt (monus i r) m := by
  have e := eq_add_of_le lo
  ipra_le! with [e,hi]

private theorem block_at (A B : PTm n) {r m i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (r+m)) (hj : Γ ⊢[PRAAx] lt j (r+m)) :
    Γ ⊢[PRAAx] cell (vcatMat (hcatMat A (zeroMat r m) r r m)
      (hcatMat (zeroMat m r) B m r m) r m (r+m)) i j ≐ cell (blockDiagMat A B r m) i j := by
  ipra_rcases lt_or_le i r as a | a with [hi,hj]
  · refine (vcatMat_top _ _ _ _ _ _ _ a hj).eqTrans ?_
    ipra_rcases lt_or_le j r as c | c with [a,hj]
    · exact (hcatMat_left _ _ _ _ _ _ _ a c).eqTrans (blockDiagMat_tl _ _ _ _ _ _ a c).eqSymm
    exact (hcatMat_right _ _ _ _ _ _ _ a c hj).eqTrans
      ((zeroMat_at _ _ _ _ a (tail_lt c hj)).eqTrans (blockDiagMat_tr _ _ _ _ _ _ a c hj).eqSymm)
  refine (vcatMat_bot _ _ _ _ _ _ _ a hi hj).eqTrans ?_
  have h := tail_lt a hi
  ipra_rcases lt_or_le j r as c | c with [a,h,hi,hj]
  · exact (hcatMat_left _ _ _ _ _ _ _ h c).eqTrans
      ((zeroMat_at _ _ _ _ h c).eqTrans (blockDiagMat_bl _ _ _ _ _ _ a hi c).eqSymm)
  exact (hcatMat_right _ _ _ _ _ _ _ h c hj).eqTrans (blockDiagMat_br _ _ _ _ _ _ a hi c hj).eqSymm

theorem block_of_zero_cross (A B r m : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (hcatMat A (zeroMat r m) r r m)
      (hcatMat (zeroMat m r) B m r m) r m (r+m)) (blockDiagMat A B r m) (r+m) (r+m) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_hcatMat,subst_vcatMat,
    subst_zeroMat,subst_blockDiagMat]
  exact rationalEq_of_eq (block_at _ _ hi hj)

theorem gram_split (H X Y b r m : PTm n)
    (hxy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m) (zeroMat r m) r m)
    (hyx : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Y b m) H m b b) X m b r) (zeroMat m r) m r) :
    Γ ⊢[PRAAx] matEq (metricGram H (hcatMat X Y b r m) b (r+m))
      (blockDiagMat (metricGram H X b r) (metricGram H Y b m) r m) (r+m) (r+m) := by
  let Z := hcatMat X Y b r m
  have adj := matEq_trans (matMul_congr_left H (r+m) b b (transpose_hcatMat (Γ := Γ) X Y b r m))
    (matMul_vcat_left _ _ H r m b b)
  have rows := matEq_trans (matMul_congr_left Z (r+m) b (r+m) adj)
    (matMul_vcat_left _ _ Z r m b (r+m))
  refine matEq_trans rows (matEq_trans (matEq_vcatMat ?_ ?_) (block_of_zero_cross _ _ r m))
  · exact matEq_trans (matMul_hcat_right _ X Y r b r m) (matEq_hcatMat (matEq_refl _ r r) hxy)
  exact matEq_trans (matMul_hcat_right _ X Y m b r m) (matEq_hcatMat hyx (matEq_refl _ m m))

theorem determinant_split (H X Y b r m : PTm n)
    (hxy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m) (zeroMat r m) r m)
    (hyx : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Y b m) H m b b) X m b r) (zeroMat m r) m r) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H (hcatMat X Y b r m) b (r+m)) (r+m))
      (multiply (determinant (metricGram H X b r) r) (determinant (metricGram H Y b m) m)) :=
  rationalEq_trans (determinant_congr_matEq _ _ _ (gram_split H X Y b r m hxy hyx))
    (determinant_blockDiag _ _ r m)

theorem cross_symm (H X Y b r m : PTm n) (sh : Γ ⊢[PRAAx] symmetric H b)
    (hxy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Y b m) H m b b) X m b r) (zeroMat m r) m r := by
  have adj := matEq_trans (transpose_matMul (Γ := Γ) (transpose X b r) H r b b)
    (matEq_trans (matMul_congr_left _ b b r (symmetric_to_matEq_transpose sh))
      (matMul_congr_right H b b r (transpose_transpose X b r)))
  have flip := matEq_trans (transpose_matMul (Γ := Γ) _ Y r b m)
    (matMul_congr_right _ m b r adj)
  exact matEq_trans (matMul_assoc _ H X m b b r)
    (matEq_trans (matEq_symm flip) (matEq_trans (transpose_congr_matEq hxy) (transpose_zeroMat r m)))

theorem gram_split_symm (H X Y b r m : PTm n) (sh : Γ ⊢[PRAAx] symmetric H b)
    (hxy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (metricGram H (hcatMat X Y b r m) b (r+m))
      (blockDiagMat (metricGram H X b r) (metricGram H Y b m) r m) (r+m) (r+m) :=
  gram_split H X Y b r m hxy (cross_symm H X Y b r m sh hxy)

theorem determinant_split_symm (H X Y b r m : PTm n) (sh : Γ ⊢[PRAAx] symmetric H b)
    (hxy : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H (hcatMat X Y b r m) b (r+m)) (r+m))
      (multiply (determinant (metricGram H X b r) r) (determinant (metricGram H Y b m) m)) :=
  determinant_split H X Y b r m hxy (cross_symm H X Y b r m sh hxy)

#print axioms gram_split
#print axioms determinant_split
#print axioms gram_split_symm
#print axioms determinant_split_symm

end LeanProofs.IPRA.Analysis.RationalOrthogonalSplit
