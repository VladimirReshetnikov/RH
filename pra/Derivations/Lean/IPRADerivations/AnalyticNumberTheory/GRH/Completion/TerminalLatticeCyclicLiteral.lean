import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicObservation

/-! Exact mixed readings recover the original element as a literal
list of normalized rationals. Apply this to the same integer power
table that recovers the source modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open TerminalCrossScalar (row_at)
open GaussianRationalMonicReduction (singleton_lookup)
open RationalNormalForm (wellFormed)
open RationalArithmetic (guard_congr recode recode_guard)
open RationalGaussianEmbedding (embed_recode)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalTraceRecovery (nonsingular subst_nonsingular polynomial subst_polynomial)
open TerminalLatticePolynomial (exactTraces subst_exactTraces)
open TerminalLatticeSource (integers)
open TerminalLatticeBlocks (ascending)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem element_guard (T V D m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (entry (polynomial T V D m) i) := by
  have e := (entry_congr (row_at (polynomial T V D m) m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact guard_congr e.eqSymm (TerminalLatticeSolver.original _ _ _ _ hi)

theorem element_at (A H s T m V D i : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] exactTraces A s T m) (v : Γ ⊢[PRAAx] observes A H s m V D)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (polynomial T V D m) i ≐ recode (entry H i) := by
  have t := observation_solution _ _ _ _ _ _ _ hs hn h v
  have e := TerminalTraceDual.unique _ _ _ _ _ hn t hi
  exact canonical_equal_of_embedding _ _ (element_guard _ _ _ _ _ hi) (recode_guard _)
    (e.eqTrans (embed_recode _).eqSymm)

theorem literal_element (A H s T m V D : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] exactTraces A s T m) (v : Γ ⊢[PRAAx] observes A H s m V D) :
    Γ ⊢[PRAAx] polynomial T V D m ≐ normalized H m := by
  apply sequence_congr_bounded
  ipra_enter [hi] with [hs,hn,h,v] using [subst_nonsingular,subst_exactTraces,subst_observes,
    TerminalLocalSolver.subst_solve,TerminalTraceRecovery.subst_hankel,TerminalTraceRecovery.subst_target]
  have e := element_at _ _ _ _ _ _ _ _ hs hn h v hi
  exact (sequence_decode TerminalInverseColumn.body hi).eqSymm.eqTrans (e.eqTrans
    ((normalized_at _ _ _ hi).eqSymm.eqTrans (sequence_decode canonicalBody hi)))

theorem arithmetic_element (F H m V D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (v : Γ ⊢[PRAAx] observes (op (ascending F m) m) H m m V D) :
    Γ ⊢[PRAAx] polynomial (moments F m) V D m ≐ normalized H m :=
  literal_element _ _ _ _ _ _ _ hm (integer_rank _ _ hm int rank)
    (initial_prefix _ _ _ _ (exact_moments _ _ int)) v

#print axioms element_guard
#print axioms element_at
#print axioms literal_element
#print axioms arithmetic_element

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
