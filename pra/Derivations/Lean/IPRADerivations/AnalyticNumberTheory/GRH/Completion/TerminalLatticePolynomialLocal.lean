import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialResidues

/-! Only the source data and the original trace window enter the
global computation. The local representation and its test vectors
may be chosen afresh at every exceptional prime. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open SpreadCodedMatrixAlgebra (matId_at)
open TerminalLocalRemainder (iterate subst_iterate)
open TerminalLatticeKrylov (lifted_dilation rows rows_integral columns_integral recovery
  subst_matchesTrace subst_charge sufficient subst_sufficient)
open TerminalTraceRecovery (hankel subst_hankel)
open TerminalIndexedMatrix (lift)
open TerminalLatticeApprox (witness supply)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCorrectedElement (element)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localData (p v T c F D G V m u : PTm n) :=
  let t : PTm (n+1) := var 0
  Fm.ex (tests (Syn.shift p) (Syn.shift v) (Syn.shift T) (Syn.shift c) (Syn.shift F)
    (Syn.shift D) (Syn.shift G) (Syn.shift V) (Syn.shift m) (Syn.shift u)
    (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t)))

ipra_subst localData [Syn.subst_shift,Syn.shift_subst]

theorem offer (p v T c F D G V m u U a b r : PTm n)
    (h : Γ ⊢[PRAAx] tests p v T c F D G V m u U a b r) :
    Γ ⊢[PRAAx] localData p v T c F D G V m u := by
  refine .exI (pairT (pairT U a) (pairT b r)) ?_
  simp only [subst_tests,Syn.subst_inst_shift,subst_fstT,subst_sndT,Syn.subst_var,Syn.inst_zero]
  ipra_transport h using [subst_tests] <;> ipra_pair_simp

theorem local_residues (p v T c F D G V m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] localData p v T c F D G V m u) :
    Γ ⊢[PRAAx] witness p v (hankel T m) (charge c F (element F D G V m u) m) m := by
  change Γ ⊢[PRAAx] sufficient p v (hankel T m) (charge c F (element F D G V m u) m) m
  ipra_obtain hw := h with [hp,hm,len,hf] using [Fermat.subst_prime,subst_rowShape,subst_length,
    subst_sufficient,subst_hankel,subst_charge,element,subst_productRemainder,subst_iterate]
  exact residues _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm len hf hw

#print axioms offer
#print axioms local_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
