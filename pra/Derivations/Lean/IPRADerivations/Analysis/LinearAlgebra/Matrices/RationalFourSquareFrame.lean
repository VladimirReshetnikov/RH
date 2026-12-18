import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFourSquareFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Four copies of a positive rational metric admit a rational square frame

The positive pivot certificate gives a natural weighted Gram matrix.
Lagrange's four-square witnesses realize the four copies of each
weight without adjoining square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuaternion

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open RationalBlockProjection (scalar_block_gram scalarGrams)
open RationalFullRankSolver (blockBases subst_blockBases)
open RationalGramDiagonal (metric)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq metricGram_matKron)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (matEq_gramMatrix_metricGram)
open RationalPositiveDefiniteInverse (sameCells_to_matEq)
open RationalSymmetricFactorization (pivotWeight scaledFactor subst_scaledFactor
  symmetric positivePivots symmetric_positive_certificate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H m i : PTm n}

def factorList (w : PTm 2) (m x : PTm n) := sequence (factor w) m x

def diagonalFrame (w : PTm 2) (m x : PTm n) := blockBases (factorList w m x) (num 4) m

def frame (H m : PTm n) :=
  let k := m*num 4
  matMul (diagonalFrame pivotWeight m (pairT H m))
    (matKron (scaledFactor H m) (identityMat (num 4)) m m (num 4) (num 4)) k k k

ipra_subst factorList [subst_sequence]
ipra_subst diagonalFrame [subst_blockBases,subst_factorList]
ipra_subst frame [subst_matMul,subst_diagonalFrame,subst_matKron,subst_scaledFactor,subst_identityMat]

theorem factorList_at (w : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (factorList w m x) i ≐ factor (inst2 w i x) := by
  simpa only [factorList,inst2,subst_factor] using sequence_decode (factor w) (x := x) hi

theorem diagonalFrame_gram (w : PTm 2) (m x : PTm n) :
    let k := m*num 4
    Γ ⊢[PRAAx] matEq (metricGram (identityMat k) (diagonalFrame w m x) k k)
      (matKron (metric w m x) (identityMat (num 4)) m m (num 4) (num 4)) k k := by
  apply scalar_block_gram
  unfold scalarGrams
  ipra_enter [hi] using [subst_factorList,RationalLocalInversion.subst_scaleMat,
    Foundations.MasterCertificate.subst_entry,subst_matEq,subst_metricGram,subst_identityMat,
    GaussianRationalSyntheticBounds.subst_natCode,subst_inst2]
  ipra_rw [factorList_at _ _ hi] using [subst_matEq,subst_metricGram]
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _)) (factor_gram _)

theorem frame_gram (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m) :
    let k := m*num 4
    Γ ⊢[PRAAx] matEq (metricGram (identityMat k) (frame H m) k k)
      (matKron H (identityMat (num 4)) m m (num 4) (num 4)) k k := by
  have h := matEq_trans (sameCells_to_matEq (symmetric_positive_certificate H m hs hp))
    (matEq_gramMatrix_metricGram _ _ _)
  refine matEq_trans (metricGram_right_factor _ _ _ _ _ _)
    (matEq_trans (metricGram_congr_matEq (diagonalFrame_gram _ _ _) (matEq_refl _ _ _)) ?_)
  exact matEq_trans (metricGram_matKron _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_symm h) (metricGram_id_basis _ _))

#print axioms diagonalFrame_gram
#print axioms frame_gram

end LeanProofs.IPRA.Analysis.RationalQuaternion
