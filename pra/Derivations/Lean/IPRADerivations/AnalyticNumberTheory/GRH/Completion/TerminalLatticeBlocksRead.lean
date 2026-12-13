import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksVector

/-! The fixed diagonal functional reads the trace of a vectorized
matrix. Each inner sum is a single row of the identity matrix. -/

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
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_canonical same_refl rightMap_id_left)
open SpreadCodedPAdicIntegrality (matIntegral_matId qDivisible_qmul matDivisible_congr_exp)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qmul_congr qmul_zero_left
  qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborTraceReduction (tensor_product)
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open SpreadCodedMatrixAlgebra (canonicalCells canonical_at rightMap_id_right)
open SpreadMatrixTrace (tr subst_tr diagonal_at)
open GaussianVandermondeCompletionElimination (delta_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_block (A r k : PTm n) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k
      (pairT r (scalarData (diagonalRow r) (vector A r) zero zero)) ≐
        cell (rightMap (matId r) A r r r) k k := by
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hk hk).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hk] using [subst_scalarData,subst_diagonalRow,subst_vector,subst_matId]
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (diagonal_pair _ _ _ hk ht) (vector_pair _ _ _ _ hk ht)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

theorem trace_vector (A r : PTm n) (h : Γ ⊢[PRAAx] canonicalCells A r r) :
    Γ ⊢[PRAAx] cell (rightMap (diagonalRow r) (vector A r) one (r*r) one) zero zero ≐ tr A r := by
  refine (right_map_cell _ _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans
    ((sum_blocks scalarBody _ _ _).eqTrans ?_)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [h] using [subst_scalarData,subst_diagonalRow,subst_vector,
    SpreadCodedMatrixAlgebra.subst_canonicalCells]
  rw [diagonal_at]
  exact (read_block _ _ _ hk).eqTrans (read (rightMap_id_left _ _ _ h) hk hk)

#print axioms read_block
#print axioms trace_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
