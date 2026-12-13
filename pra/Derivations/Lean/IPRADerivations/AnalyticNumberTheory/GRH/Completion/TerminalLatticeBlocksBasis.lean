import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksConjugate

/-! The exceptional prime chooses only an invertible coordinate
change. Both operators are computed from the original model. -/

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

def admissible (p c D G V m u M s C B r : PTm n) :=
  le one r ⋏ inversePair C B r s ⋏ matIntegral p (conjugate C M B r s) r r ⋏
    matIntegral p (conjugate C (adjusted c M D G V s m u) B r s) r r

def basis (p c D G V m u M s : PTm n) :=
  let t : PTm (n+1) := var 0
  Fm.ex (admissible (Syn.shift p) (Syn.shift c) (Syn.shift D) (Syn.shift G)
    (Syn.shift V) (Syn.shift m) (Syn.shift u) (Syn.shift M) (Syn.shift s)
    (fstT (fstT t)) (sndT (fstT t)) (sndT t))

ipra_subst admissible
ipra_subst basis [Syn.subst_shift,Syn.shift_subst]

theorem choose_basis (p c D G V m u M s C B r : PTm n)
    (h : Γ ⊢[PRAAx] admissible p c D G V m u M s C B r) :
    Γ ⊢[PRAAx] basis p c D G V m u M s := by
  refine .exI (pairT (pairT C B) r) ?_
  simp only [subst_admissible,Syn.subst_inst_shift,subst_fstT,subst_sndT,Syn.subst_var,Syn.inst_zero]
  ipra_transport h using [subst_admissible] <;> ipra_pair_simp

theorem of_basis (p v T c F D G V m u M s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (t : Γ ⊢[PRAAx] exactTraces M s T m) (a : Γ ⊢[PRAAx] annihilator F M s m)
    (h : Γ ⊢[PRAAx] basis p c D G V m u M s) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  ipra_obtain hw := h with [hp,hm,t,a] using [Fermat.subst_prime,subst_exactTraces,
    subst_annihilator,subst_localData]
  unfold admissible at hw
  ipra_rcases hw as ⟨hr,e,hu,hz⟩
  exact change_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr t a e hu hz

#print axioms choose_basis
#print axioms of_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
