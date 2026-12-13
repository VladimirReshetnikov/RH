import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicInteger

/-! Two initial tables read from the same model give literally
the same Hankel matrix and modulus. In particular the integral
companion supplies both objects by exact rational arithmetic. -/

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
open TerminalLatticeMixed (whole subst_whole whole_integer lifted_trace)
open TerminalLatticeJoint (lift_walk)
open TerminalLatticePolynomial (power subst_power)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalTraceRecovery (trace signed subst_trace)
open RationalGaussianEmbedding (embed embed_congr embed_recode subst_embed)
open RationalIntegerNormalization (integerCode integerCode_congr normalize normalize_integer)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalArithmetic (recode guard_congr)
open RationalSupMetric (denominatorOf numeratorOf)
open SpreadMatrixTrace (trace_eq tr subst_tr)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)
open TerminalLatticeChart (extendsTrace same_hankel same_modulus)
open TerminalTraceRecovery (hankel subst_hankel modulus nonsingular)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalLatticeBlocks (ascending subst_ascending)
open TerminalIndexedCompanion (companion subst_companion)
open TerminalLatticeMixed (companion_entries)
open TerminalLatticeSource (integers packet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_readings (A s T U m : PTm n)
    (t : Γ ⊢[PRAAx] initial A s T m) (u : Γ ⊢[PRAAx] initial A s U m) :
    Γ ⊢[PRAAx] extendsTrace T U m := by
  unfold extendsTrace
  ipra_enter [hi] with [t,u] using [subst_initial,subst_trace]
  exact canonical_equal_of_embedding _ _ (trace_guard _ _) (trace_guard _ _)
    ((initial_at _ _ _ _ _ t hi).eqTrans (initial_at _ _ _ _ _ u hi).eqSymm)

theorem same_rank (A s T U m : PTm n) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (t : Γ ⊢[PRAAx] initial A s T m) (u : Γ ⊢[PRAAx] initial A s U m) :
    Γ ⊢[PRAAx] nonsingular U m := by
  unfold nonsingular
  ipra_rw [← same_hankel _ _ _ (same_readings _ _ _ _ _ t u)] using [TerminalInverseColumn.subst_regular]
  exact hn

def moments (F m : PTm n) := tableOf (companion (ascending F m) m) m
ipra_subst moments

theorem exact_moments (F m : PTm n) (h : Γ ⊢[PRAAx] integers F m) :
    Γ ⊢[PRAAx] initial (op (ascending F m) m) m (moments F m) m :=
  direct_table _ _ (companion_entries _ _ _ (packet _ _ h)).andE₁

theorem stable (F m T : PTm n) (h : Γ ⊢[PRAAx] integers F m)
    (t : Γ ⊢[PRAAx] initial (op (ascending F m) m) m T m) :
    Γ ⊢[PRAAx] hankel T m ≐ hankel (moments F m) m ⋏ modulus T m ≐ modulus (moments F m) m := by
  have a := same_readings _ _ _ _ _ t (exact_moments _ _ h)
  exact .andI (same_hankel _ _ _ a) (same_modulus _ _ _ a)

#print axioms same_readings
#print axioms same_rank
#print axioms exact_moments
#print axioms stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
