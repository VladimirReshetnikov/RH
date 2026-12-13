import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksRead

/-! The action on a vectorized input is ordinary matrix
multiplication column by column. Compute the inner product on a
single block before contracting the outer identity factor. -/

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

theorem block_term (A B r i k t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (r*r)) (hk : Γ ⊢[PRAAx] lt k r) (ht : Γ ⊢[PRAAx] lt t r) :
    Γ ⊢[PRAAx] inst2 scalarBody (r*k+t) (scalarData (repeatMatrix A r) (vector B r) i zero) ≐
      qmul (cell (matId r) (quo i r) k) (inst2 scalarBody t (scalarData A B (rem i r) k)) := by
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr
    (SpreadNeighborTraceReduction.column_pair _ _ hk ht hi) (vector_pair _ _ _ _ hk ht)).eqTrans ?_)
  exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

theorem block_sum (A B r i k : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] lt i (r*r)) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k
      (pairT r (scalarData (repeatMatrix A r) (vector B r) i zero)) ≐
        qmul (cell (matId r) (quo i r) k) (cell (rightMap A B r r r) (rem i r) k) := by
  refine (block_body_at _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ (inner i hr) hk).eqSymm))
  refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hi,hk] using [subst_repeatMatrix,subst_vector,subst_scalarData,subst_matId,
    subst_cell]
  exact (offset_at _ _ _ _).eqTrans ((block_term _ _ _ _ _ _ hi hk ht).eqTrans
    (multiply_body_at _ _ _ _).eqSymm)

theorem block_entry (A B r i k : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] lt i (r*r)) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k
      (pairT r (scalarData (repeatMatrix A r) (vector B r) i zero)) ≐
        inst2 scalarBody k (scalarData (rightMap A B r r r) (matId r) (rem i r) (quo i r)) := by
  have a := outer hr hi
  have s := (matId_at _ _ _ a hk).eqTrans ((delta_symm _ _).eqTrans (matId_at _ _ _ hk a).eqSymm)
  exact (block_sum _ _ _ _ _ hr hi hk).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl _) s).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms block_term
#print axioms block_sum
#print axioms block_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
