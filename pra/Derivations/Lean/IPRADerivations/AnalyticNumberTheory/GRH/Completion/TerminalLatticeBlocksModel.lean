import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksOrbit

/-! Use the repeated generator in the local test. Its fixed input
and output recover the given traces without a commuting basis. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem readings (p k T m U r : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (e : Γ ⊢[PRAAx] powerTraces p k U r T m) :
    Γ ⊢[PRAAx] matchesTrace p k (repeatMatrix U r) (diagonalRow r) (seed r) (r*r) T m := by
  unfold matchesTrace
  ipra_enter [hi] with [hr] using [subst_repeatMatrix,subst_diagonalRow,subst_seed,
    subst_sample,subst_trace,subst_qDivisible,subst_qsub,subst_embed]
  ipra_scope j sh Δ shifting [U]
  exact qDivisible_congr _ _ (qsub_congr (.eqRefl _) (power_sample U' _ j hr).eqSymm)
    (e.allOpen.wk.impE hi)

theorem model (p v T c F D G V m u U r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le one r)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r)
    (ht : Γ ⊢[PRAAx] powerTraces p (succ v) U r T m)
    (he : Γ ⊢[PRAAx] annihilator F U r m)
    (hz : Γ ⊢[PRAAx] matIntegral p (adjusted c U D G V r m u) r r) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  refine offer _ _ _ _ _ _ _ _ _ _ (repeatMatrix U r) (diagonalRow r) (seed r) (r*r) ?_
  exact .andI (repeat_integral _ _ _ hp hr hu) (.andI (row_integral _ _ hp hr)
    (.andI (seed_integral _ _ hp hr) (.andI (readings _ _ _ _ _ _ hr ht)
      (.andI (vector_root _ _ _ _ _ hm (repeat_annihilator _ _ _ _ hr he))
        (adjusted_integral _ _ _ _ _ _ _ _ _ hp hr hz)))))

#print axioms readings
#print axioms model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
