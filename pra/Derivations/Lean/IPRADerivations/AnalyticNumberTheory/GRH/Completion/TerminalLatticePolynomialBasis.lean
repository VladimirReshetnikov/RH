import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialGlobal

/-! Separate the common trace comparison from the local choice
of integral basis. Neither the new basis nor its inverse is used in
the primitive recursive pivot clock. -/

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

def admissible (p c D G V m u M s C B U E r : PTm n) :=
  le one r ⋏ inversePair C B r s ⋏ mapped C M U r s ⋏ matIntegral p U r r ⋏
    integralBasis p E r ⋏ frame U (col (matId r) r zero) E r ⋏
    matIntegral p (rightMap (rightMap C (adjusted c M D G V s m u) r s s) B r s r) r r

def basis (p c D G V m u M s : PTm n) :=
  let t : PTm (n+1) := var 0
  Fm.ex (admissible (Syn.shift p) (Syn.shift c) (Syn.shift D) (Syn.shift G)
    (Syn.shift V) (Syn.shift m) (Syn.shift u) (Syn.shift M) (Syn.shift s)
    (fstT (fstT t)) (sndT (fstT t)) (fstT (fstT (sndT t))) (sndT (fstT (sndT t))) (sndT (sndT t)))

ipra_subst admissible
ipra_subst basis [Syn.subst_shift,Syn.shift_subst]

theorem choose_basis (p c D G V m u M s C B U E r : PTm n)
    (h : Γ ⊢[PRAAx] admissible p c D G V m u M s C B U E r) :
    Γ ⊢[PRAAx] basis p c D G V m u M s := by
  refine .exI (pairT (pairT C B) (pairT (pairT U E) r)) ?_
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
  ipra_rcases hw as ⟨hr,e,g,hu,hi,ha,hz⟩
  exact change_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr t a e g hu hi ha hz

#print axioms choose_basis
#print axioms of_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
