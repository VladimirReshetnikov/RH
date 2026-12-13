import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialRegular

/-! A change of representation transports powers without any
assumption of integrality on the change or its inverse. -/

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

def inversePair (C D r m : PTm n) :=
  same (rightMap C D r m r) (matId r) r r ⋏ same (rightMap D C m r m) (matId m) m m
ipra_subst inversePair

theorem power_canonical (U r j : PTm n) : Γ ⊢[PRAAx] canonicalCells (power U r j) r r := by
  ipra_rcases zero_or_succ j as z | z
  · ipra_rw [z,power_zero] using [subst_canonicalCells,subst_power]
    exact matId_canonical _
  · ipra_rw [z,power_succ] using [subst_canonicalCells,subst_power]
    exact rightMap_canonical _ _ _ _ _

theorem change_power (C M U r m j : PTm n) (h : Γ ⊢[PRAAx] mapped C M U r m) :
    Γ ⊢[PRAAx] mapped C (power M m j) (power U r j) r m := by
  ipra_binduct_upto j using [subst_mapped,subst_power]
  · ipra_rw [power_zero,power_zero] using [subst_mapped]
    exact identity _ _ _
  · ipra_step [ih,_hj] with [h] using [subst_mapped,subst_power]
    ipra_rw [power_succ,power_succ] using [subst_mapped]
    exact compose (same_refl _ _ _) h ih

theorem recover {C D M U r m : PTm n} (e : Γ ⊢[PRAAx] inversePair C D r m)
    (h : Γ ⊢[PRAAx] mapped C M U r m) (hu : Γ ⊢[PRAAx] canonicalCells U r r) :
    Γ ⊢[PRAAx] same (rightMap (rightMap C M r m m) D r m r) U r r :=
  chain (post D r h) (chain (assoc _ _ _ _ _ _ _)
    (chain (pre _ _ e.andE₁) (rightMap_id_right _ _ _ hu)))

theorem trace_power (C D M U r m j : PTm n)
    (e : Γ ⊢[PRAAx] inversePair C D r m) (h : Γ ⊢[PRAAx] mapped C M U r m) :
    Γ ⊢[PRAAx] tr (power U r j) r ≐ tr (power M m j) m := by
  have a := recover e (change_power _ _ _ _ _ j h) (power_canonical _ _ _)
  refine (trace_eq a).eqSymm.eqTrans ((cyclic _ _ _ _).eqTrans ?_)
  exact trace_eq (chain (flip (assoc _ _ _ _ _ _ _))
    (chain (post _ _ e.andE₂) (rightMap_id_left _ _ _ (power_canonical _ _ _))))

#print axioms power_canonical
#print axioms change_power
#print axioms recover
#print axioms trace_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
