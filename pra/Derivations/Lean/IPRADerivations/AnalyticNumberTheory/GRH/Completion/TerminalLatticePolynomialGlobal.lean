import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialTransport

/-! Use a single rational model for all primes. The local basis
need only make the generator and the conjugated charged product
integral. The trace identifications are exact in the original model. -/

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

def exactTraces (M s T m : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m + Syn.shift m) ⟶
    embed (trace (Syn.shift T) (var 0)) ≐
      tr (power (Syn.shift M) (Syn.shift s) (var 0)) (Syn.shift s))
ipra_subst exactTraces [Syn.subst_shift,Syn.shift_subst]

theorem local_traces (p k C B M U r s T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] inversePair C B r s) (h : Γ ⊢[PRAAx] mapped C M U r s)
    (t : Γ ⊢[PRAAx] exactTraces M s T m) :
    Γ ⊢[PRAAx] powerTraces p k U r T m := by
  unfold powerTraces
  ipra_enter [hi] with [hp,e,h] using [Fermat.subst_prime,subst_inversePair,subst_mapped,
    subst_qDivisible,subst_qsub,subst_embed,subst_trace,subst_tr,subst_power]
  ipra_scope j sh Δ
  have a := (t.allOpen.wk.impE hi).eqTrans (trace_power _ _ _ _ _ _ j e h).eqSymm
  exact qDivisible_congr _ _ ((qsub_congr a (.eqRefl _)).eqTrans
    (GaussianCoefficientNormOrder.qsub_self _)).eqSymm
      (SpreadCodedPAdicIntegrality.qDivisible_qzero _ _ hp)

theorem change_adjusted (C B M U c D G V r s m u : PTm n)
    (e : Γ ⊢[PRAAx] inversePair C B r s) (h : Γ ⊢[PRAAx] mapped C M U r s) :
    Γ ⊢[PRAAx] same (rightMap (rightMap C (adjusted c M D G V s m u) r s s) B r s r)
      (adjusted c U D G V r m u) r r := by
  have q := fun H => change_polynomial C M U (matrix H m one) r s m h
  have a := compose (same_refl _ _ _) (q D) (change_power _ _ _ _ _ u (q G))
  have b := compose (same_refl _ _ _) a (q V)
  exact recover e (scale_map _ b) (matScale_canonical _ _ _ _)

theorem change_model (p v T c F D G V m u M s C B U E r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le one r)
    (t : Γ ⊢[PRAAx] exactTraces M s T m) (a : Γ ⊢[PRAAx] annihilator F M s m)
    (e : Γ ⊢[PRAAx] inversePair C B r s) (h : Γ ⊢[PRAAx] mapped C M U r s)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hi : Γ ⊢[PRAAx] integralBasis p E r)
    (ha : Γ ⊢[PRAAx] frame U (col (matId r) r zero) E r)
    (hz : Γ ⊢[PRAAx] matIntegral p
      (rightMap (rightMap C (adjusted c M D G V s m u) r s s) B r s r) r r) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  refine regular_model _ _ _ _ _ _ _ _ _ _ U E r hp hm hr hu hi ha
    (local_traces _ _ _ _ _ _ _ _ _ _ hp e h t) (change_relation _ _ _ _ _ _ _ _ e h a) ?_
  exact SpreadCodedPAdicIntegrality.matDivisible_of_same
    (flip (change_adjusted _ _ _ _ _ _ _ _ _ _ _ _ e h)) hz

#print axioms local_traces
#print axioms change_adjusted
#print axioms change_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
