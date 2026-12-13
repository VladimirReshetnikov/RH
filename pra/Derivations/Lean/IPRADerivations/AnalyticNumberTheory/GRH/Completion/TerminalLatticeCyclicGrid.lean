import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicAgreement

/-! The monic root solver gives a separated witness for rank.
The resulting matrix, recovered polynomial and local test
parameters are invariant under the extra precision of this grid. -/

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
open TerminalTraceGenerator (powers regular)
open TerminalGeneratorRank (denominator)
open TerminalLatticeSource (grid grid_data gap_positive radius_one)
open TerminalCrossScalar (rows)
open TerminalLatticePolynomial (annihilator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_model (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] regular (grid F m u) m ⋏
      initial (op (ascending F m) m) m (powers (grid F m u) m) m := by
  have v := grid_data _ _ u hm rank
  ipra_rcases v as ⟨hb,h,sep,e⟩
  exact certified_model _ _ _ _ _ _ _ (le_refl _) hb (radius_one _ _) (gap_positive _ _)
    h sep (packet _ _ int) e

theorem grid_agreement (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] hankel (powers (grid F m u) m) m ≐ hankel (moments F m) m ⋏
      TerminalTraceGenerator.relation (grid F m u) m ≐ normalized F m := by
  have t := grid_model _ _ u hm int rank
  exact .andI (stable _ _ _ int t.andE₂).andE₁ (literal_modulus _ _ _ t.andE₁ t.andE₂)

theorem integer_rank (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] nonsingular (moments F m) m := by
  have t := grid_model _ _ zero hm int rank
  exact same_rank _ _ _ _ _ t.andE₁ t.andE₂ (exact_moments _ _ int)

theorem exact_recovery (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] modulus (moments F m) m ≐ normalized F m :=
  literal_modulus _ _ _ (integer_rank _ _ hm int rank) (exact_moments _ _ int)

#print axioms grid_model
#print axioms grid_agreement
#print axioms integer_rank
#print axioms exact_recovery

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
