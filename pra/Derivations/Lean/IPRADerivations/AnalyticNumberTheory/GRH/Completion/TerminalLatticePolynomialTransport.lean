import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialChange

/-! Evaluate any fixed coefficients before or after the basis
change. In particular the same monic relation works at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at rightMap_id_left_at same_refl)
open TerminalLatticeKrylov (orbit orbit_zero orbit_succ subst_orbit)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matScale matScale_at subst_matScale
  matAdd_congr matScale_congr rightMap_add_left rightMap_add_right rightMap_scale_left rightMap_scale_right)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalLatticeKrylov (reversed subst_reversed back_at column_at only_zero)
open TerminalLatticeKrylov (agrees commutes certificate relation matchesTrace exact_near
  evaluate existsLocal provide charge)
open TerminalLatticeApprox (factor)
open TerminalIndexedDenominator (digits)
open SpreadCodedMatrixAlgebra (matScale_mul)
open RationalGaussianEmbedding (embed subst_embed)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalLatticeKrylov (col col_at col_product col_orbit subst_col
  reversed subst_reversed columns subst_columns reverse_product down subst_down
  follows subst_follows transition subst_transition top_power positive stages initial_vector)
open TerminalIndexedAction (action subst_action)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadCodedPAdicIntegrality (qIntegral_qone matIntegral_matId qDivisible_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalFiberVandermonde (subst_table)
open SpreadMatrixTrace (tr subst_tr diagonal_at)
open SpreadCodedMatrixAlgebra (rightMap_canonical canonical_at)
open TerminalLatticeKrylov (sample subst_sample subst_matchesTrace)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open TerminalTraceRecovery (trace subst_trace)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells rightMap_id_left)
open TerminalLatticeKrylov (col_integral)
open SpreadCodedMatrixAlgebra (matId_canonical matAdd_canonical matScale_canonical rightMap_id_right)
open SpreadMatrixTrace (trace_eq cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_map (c : PTm n) {C A U r m : PTm n} (h : Γ ⊢[PRAAx] mapped C A U r m) :
    Γ ⊢[PRAAx] mapped C (matScale c A m m) (matScale c U r r) r m :=
  chain (rightMap_scale_right _ _ _ _ _ _) (chain (matScale_congr (.eqRefl c) h)
    (flip (rightMap_scale_left _ _ _ _ _ _)))

theorem add_map {C A B U V r m : PTm n}
    (h : Γ ⊢[PRAAx] mapped C A U r m) (g : Γ ⊢[PRAAx] mapped C B V r m) :
    Γ ⊢[PRAAx] mapped C (matAdd A B m m) (matAdd U V r r) r m :=
  chain (rightMap_add_right _ _ _ _ _ _) (chain (matAdd_congr h g)
    (flip (rightMap_add_left _ _ _ _ _ _)))

theorem change_polynomial (C M U B r s m : PTm n) (h : Γ ⊢[PRAAx] mapped C M U r s) :
    Γ ⊢[PRAAx] mapped C (polynomial M B s m) (polynomial U B r m) r s := by
  suffices ∀ j, Γ ⊢[PRAAx] mapped C (accum M B s m j) (accum U B r m j) r s from this m
  intro j
  ipra_binduct_upto j using [subst_mapped,subst_accum]
  · ipra_rw [accum_zero,accum_zero] using [subst_mapped]
    exact scale_map _ (identity _ _ _)
  · ipra_step [ih,_hj] with [h] using [subst_mapped,subst_accum]
    ipra_rw [accum_succ,accum_succ] using [subst_mapped]
    exact add_map ih (scale_map _ (change_power _ _ _ _ _ _ h))

theorem polynomial_canonical (U B r m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (polynomial U B r m) r r := by
  suffices ∀ j, Γ ⊢[PRAAx] canonicalCells (accum U B r m j) r r from this m
  intro j
  ipra_rcases zero_or_succ j as z | z
  · ipra_rw [z,accum_zero] using [subst_canonicalCells,subst_accum]
    exact matScale_canonical _ _ _ _
  · ipra_rw [z,accum_succ] using [subst_canonicalCells,subst_accum]
    exact matAdd_canonical _ _ _ _

theorem change_relation (C D M U F r s m : PTm n)
    (e : Γ ⊢[PRAAx] inversePair C D r s) (h : Γ ⊢[PRAAx] mapped C M U r s)
    (a : Γ ⊢[PRAAx] annihilator F M s m) : Γ ⊢[PRAAx] annihilator F U r m := by
  let B := col (transition F m) m zero
  have l := recover e (change_polynomial C M U B r s m h) (polynomial_canonical _ _ _ _)
  have v := recover e (change_power C M U r s m h) (power_canonical _ _ _)
  exact chain (flip l) (chain (post D r (pre C r a)) v)

#print axioms scale_map
#print axioms add_map
#print axioms change_polynomial
#print axioms polynomial_canonical
#print axioms change_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
