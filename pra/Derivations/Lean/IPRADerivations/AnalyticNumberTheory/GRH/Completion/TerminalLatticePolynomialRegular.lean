import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialTrace

/-! Pass from a matrix annihilator and ordinary power traces to
the vector relation and scalar observations used in the descent. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerTraces (p k U r T m : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m + Syn.shift m) ⟶
    qDivisible (Syn.shift p) (Syn.shift k) (qsub (embed (trace (Syn.shift T) (var 0)))
      (tr (power (Syn.shift U) (Syn.shift r) (var 0)) (Syn.shift r))))

def annihilator (F U r m : PTm n) :=
  same (polynomial U (col (transition F m) m zero) r m) (power U r m) r r

ipra_subst powerTraces [Syn.subst_shift,Syn.shift_subst]
ipra_subst annihilator

theorem readings (p k T m E U b r : PTm n)
    (h : Γ ⊢[PRAAx] frame U b E r) (e : Γ ⊢[PRAAx] powerTraces p k U r T m) :
    Γ ⊢[PRAAx] matchesTrace p k U (observation E r) b r T m := by
  unfold matchesTrace
  ipra_enter [hi] with [h] using [subst_frame,subst_observation,subst_sample,subst_trace,
    subst_qDivisible,subst_qsub,subst_embed]
  ipra_scope j sh Δ shifting [U,b,E,r]
  exact qDivisible_congr _ _ (qsub_congr (.eqRefl _) (sample_trace U' b' E' r' j h).eqSymm)
    (e.allOpen.wk.impE hi)

theorem vector_root (F U b r m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] annihilator F U r m) :
    Γ ⊢[PRAAx] root F U b r m := by
  have a : Γ ⊢[PRAAx] canonicalCells (orbit U b r m) r one := by
    ipra_rw [RationalIntegerNormalization.positive_form hm,orbit_succ] using [subst_canonicalCells,subst_orbit]
    exact rightMap_canonical _ _ _ _ _
  refine chain (flip (polynomial_on _ _ _ _ _)) (chain (post b one h) ?_)
  exact chain (power_on _ _ _ _) (rightMap_id_left _ _ _ a)

theorem regular_model (p v T c F D G V m u U E r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le one r)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hi : Γ ⊢[PRAAx] integralBasis p E r)
    (ha : Γ ⊢[PRAAx] frame U (col (matId r) r zero) E r)
    (ht : Γ ⊢[PRAAx] powerTraces p (succ v) U r T m)
    (he : Γ ⊢[PRAAx] annihilator F U r m)
    (hz : Γ ⊢[PRAAx] matIntegral p (adjusted c U D G V r m u) r r) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  refine offer _ _ _ _ _ _ _ _ _ _ U (observation E r) (col (matId r) r zero) r ?_
  exact .andI hu (.andI (observation_integral _ _ _ hp hi)
    (.andI (col_integral (matIntegral_matId p r hp) hr)
      (.andI (readings _ _ _ _ _ _ _ _ ha ht) (.andI (vector_root _ _ _ _ _ hm he) hz))))

#print axioms readings
#print axioms vector_root
#print axioms regular_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
