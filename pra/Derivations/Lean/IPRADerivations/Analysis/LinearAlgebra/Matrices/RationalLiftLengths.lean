import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameLengths
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank

/-! # Lengths in the ambient metric of a lift

A nonsingular pairing already guarantees independence of the
lifted columns. Check both length caps in the ambient metric
before forming the Gram matrix on the source. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalIndependentColumns (columnCap column_cap_gram selectedRank selectedBlock
  independent_short_columns)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMeasuredLattice (completionCaps diagonal_of_columns)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V U m k X u a b : PTm n}

theorem completion_of_pairing (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing G V U m k) k))
    (hx : Γ ⊢[PRAAx] fullColumns X k u)
    (short : Γ ⊢[PRAAx] columnCap G (matMul V X m k u) m u a)
    (aux : Γ ⊢[PRAAx] columnCap G V m k b) :
    Γ ⊢[PRAAx] completionCaps (metricGram G V m k) X k u a b := by
  have sym := metricGram_symmetric G V m k gs
  have pos := gram_of_rank _ _ _ _ gs gp (full_of_pairing nz)
  exact .andI sym (.andI pos (.andI (gram_of_rank _ _ _ _ sym pos hx)
    (.andI (column_cap_gram short) (diagonal_of_columns aux))))

theorem completion_of_paired_pool {t : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing G V U m k) k))
    (enough : Γ ⊢[PRAAx] le u (selectedRank (metricGram G V m k) X k t))
    (short : Γ ⊢[PRAAx] columnCap G (matMul V X m k t) m t a)
    (aux : Γ ⊢[PRAAx] columnCap G V m k b) :
    let H := metricGram G V m k
    Γ ⊢[PRAAx] completionCaps H (selectedBlock H X k t u) k u a b := by
  have sym := metricGram_symmetric G V m k gs
  have pos := gram_of_rank _ _ _ _ gs gp (full_of_pairing nz)
  have pick := independent_short_columns _ _ _ _ _ _ sym pos enough (column_cap_gram short)
  exact .andI sym (.andI pos (.andI pick.andE₁ (.andI pick.andE₂ (diagonal_of_columns aux))))

#print axioms completion_of_pairing
#print axioms completion_of_paired_pool

end LeanProofs.IPRA.Analysis.RationalLiftCompression
