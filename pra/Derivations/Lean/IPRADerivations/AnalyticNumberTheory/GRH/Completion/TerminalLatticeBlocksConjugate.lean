import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksModel

/-! In any invertible coordinates the transformed generator is
determined. Integrality of two conjugates suffices for the local data. -/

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
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical)
open TerminalLatticeKrylov (only_zero orbit subst_orbit orbit_zero orbit_succ sample subst_sample)
open SpreadCodedMatrixAlgebra (rightMap_canonical)
open TerminalLatticePolynomial (localData offer vector_root powerTraces annihilator adjusted)
open TerminalLatticeKrylov (matchesTrace)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalGaussianEmbedding (embed subst_embed)
open TerminalTraceRecovery (trace subst_trace)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open TerminalLatticePolynomial (inversePair mapped exactTraces local_traces change_relation change_adjusted
  subst_localData subst_exactTraces subst_annihilator subst_inversePair subst_adjusted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def conjugate (C M B r s : PTm n) := rightMap (rightMap C M r s s) B r s r
ipra_subst conjugate

theorem intertwine (C B M r s : PTm n) (e : Γ ⊢[PRAAx] inversePair C B r s) :
    Γ ⊢[PRAAx] mapped C M (conjugate C M B r s) r s :=
  flip (chain (assoc _ _ _ _ _ _ _) (chain (pre _ _ e.andE₂)
    (rightMap_id_right _ _ _ (rightMap_canonical _ _ _ _ _))))

theorem change_model (p v T c F D G V m u M s C B r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le one r)
    (t : Γ ⊢[PRAAx] exactTraces M s T m) (a : Γ ⊢[PRAAx] annihilator F M s m)
    (e : Γ ⊢[PRAAx] inversePair C B r s)
    (hu : Γ ⊢[PRAAx] matIntegral p (conjugate C M B r s) r r)
    (hz : Γ ⊢[PRAAx] matIntegral p (conjugate C (adjusted c M D G V s m u) B r s) r r) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  have h := intertwine C B M r s e
  refine model _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr hu
    (local_traces _ _ _ _ _ _ _ _ _ _ hp e h t) (change_relation _ _ _ _ _ _ _ _ e h a) ?_
  exact SpreadCodedPAdicIntegrality.matDivisible_of_same
    (flip (change_adjusted _ _ _ _ _ _ _ _ _ _ _ _ e h)) hz

#print axioms intertwine
#print axioms change_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
