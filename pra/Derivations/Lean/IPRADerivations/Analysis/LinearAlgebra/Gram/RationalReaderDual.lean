import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobiRetraction

/-! # A rational dual for a prescribed retraction

For a trace metric the columns of its inverse need not be integral.
Pairing the dual columns with an arbitrary family still computes
the prescribed reader exactly, without an ambient unit hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat transpose_identityMat)
open RationalBorderPairing (orthogonal_hcat_left)
open RationalFrameIndex (removeColumns kill_remove read_remove)
open RationalLocalJacobiRetraction (dualRetractionCols)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalSplit (cross_symm)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J U R W V b k p m : PTm n}

def readerDual (J R b k : PTm n) := dualRetractionCols (ratInv J b) R b k

theorem dual_image (R k : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant J b)) :
    Γ ⊢[PRAAx] matEq (matMul J (readerDual J R b k) b b k) (transpose R k b) b k :=
  matEq_trans (matEq_symm (matMul_assoc J (ratInv J b) _ b b b k))
    (matEq_trans (matMul_congr_left _ _ _ _ (ratInv_mul_right _ _ nz)) (matMul_id_left _ _ _))

theorem dual_reader (R k : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J b)) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (readerDual J R b k) b k) J k b b) R k b := by
  let D := readerDual J R b k
  have flip := matEq_trans (transpose_matMul (Γ := Γ) J D b b k)
    (matMul_congr_right _ _ _ _ (symmetric_to_matEq_transpose sj))
  exact matEq_trans (matEq_symm flip)
    (matEq_trans (transpose_congr_matEq (dual_image R k nz)) (transpose_transpose R k b))

theorem dual_pair (nz : Γ ⊢[PRAAx] nonzero (determinant J b))
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k) :
    Γ ⊢[PRAAx] matEq (cross J U (readerDual J R b k) b k k) (identityMat k) k k :=
  matEq_trans (matMul_assoc _ _ _ k b b k)
    (matEq_trans (matMul_congr_right _ _ _ _ (dual_image R k nz))
      (matEq_trans (matEq_symm (transpose_matMul R U k b k))
        (matEq_trans (transpose_congr_matEq ru) (transpose_identityMat k))))

theorem stabilized_perp (sj : Γ ⊢[PRAAx] symmetric J b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J b))
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (uv : Γ ⊢[PRAAx] matEq (cross J U V b k m) (zeroMat k m) k m)
    (wv : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m) :
    let W' := removeColumns W U R b p k
    let V' := removeColumns V U R b m k
    let D := readerDual J R b k
    Γ ⊢[PRAAx] matEq (cross J (stabilize U D W' b k p) V' b (k+k+p) m)
      (zeroMat (k+k+p) m) (k+k+p) m := by
  intro W' V' D
  have u := matEq_trans (read_remove V R m uu) uv
  have d := matEq_trans (matMul_congr_left V' _ _ _ (dual_reader R k sj nz)) (kill_remove V m ru)
  have w := matEq_trans (remove_cross R R uu (cross_symm _ _ _ _ _ _ sj uw) uv) wv
  exact orthogonal_hcat_left _ _ _ _ _ _ _ _ (orthogonal_hcat_left _ _ _ _ _ _ _ _ u d) w

#print axioms dual_image
#print axioms dual_reader
#print axioms dual_pair
#print axioms stabilized_perp

end LeanProofs.IPRA.Analysis.RationalBorderMetric
