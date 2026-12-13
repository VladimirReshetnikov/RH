import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksInclusions

/-! For a rational lattice and rational column images, compare
the replacement determinants with the basis determinant. This gives
the integral inclusion even for a nonintegral basis. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalHorner (qzero)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadCodedPAdicIntegrality (matIntegral_matId matDivisible_of_same)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalSquareInverse (left_identity right_identity)
open GaussianRationalTransposeRank (full)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open TerminalLatticePolynomial (inversePair exactTraces annihilator adjusted subst_adjusted)
open RationalRowSpanGaussianEmbedding (matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeSpan (coords tests subst_tests)
open TerminalLatticeApprox (dilate_integral)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open RationalMatrixProductDeterminant (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inclusion (p B A Y s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] nonzero (determinant B s))
    (g : Γ ⊢[PRAAx] same (rightMap A (lift B s) s s s) (lift Y s) s s)
    (t : Γ ⊢[PRAAx] tests p B Y s) :
    Γ ⊢[PRAAx] stable p (lift B s) A s :=
  preserve (dilate_integral _ _ _ _ hp (TerminalLatticeSpan.integral _ _ _ _ hp e t))
    (chain g (TerminalLatticeSpan.solved _ _ _ _ hp e))

theorem by_minors (p c D G V m u M s B X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] nonzero (determinant B s))
    (g : Γ ⊢[PRAAx] same (rightMap M (lift B s) s s s) (lift X s) s s)
    (z : Γ ⊢[PRAAx] same (rightMap (adjusted c M D G V s m u) (lift B s) s s s) (lift Y s) s s)
    (t : Γ ⊢[PRAAx] tests p B X s) (v : Γ ⊢[PRAAx] tests p B Y s) :
    Γ ⊢[PRAAx] lattice p c D G V m u M s :=
  choose_lattice _ _ _ _ _ _ _ _ _ (lift B s) (matrix_shape _ _ _)
    (scalar_det_nonzero_of_rank _ _ (matrix_shape _ _ _) (TerminalLocalMinor.rank _ _ _ hp e))
    (inclusion _ _ _ _ _ hp e g t) (inclusion _ _ _ _ _ hp e z v)

#print axioms inclusion
#print axioms by_minors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
