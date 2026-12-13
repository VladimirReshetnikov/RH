import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointRounding

/-! Use the same matrix residual for rank and exact traces. The
rounded observations are fixed by the matrix at the original
precision, before testing any local product. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticePolynomial (power subst_power power_zero power_succ exactTraces)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedLattice (walk subst_walk start)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeMixed (orbit whole whole_integer lifted_trace)
open TerminalTraceGenerator (pure powers)
open TerminalTraceSamples (total at_sample)
open TerminalTraceRecovery (trace)
open RationalSupMetric (denominatorOf)
open RationalIntegerNormalization (integerCode_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open TerminalLatticeMixed (eigen subst_eigen spectralDemand subst_spectralDemand
  dual_data trace_error spectral_final integer_of_separation close_of_integer dualCap inverseCap spectralError)
open GaussianCharacteristicFactorBounds (entryBounds subst_entryBounds)
open TerminalGeneratorHankel (images)
open TerminalGeneratorRank (denominator certified)
open GaussianRationalSeparatedDeflation (separation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (m C H Q : PTm n) :=
  spectralDemand m C H Q (m+m) (num 4 + denominator m H Q)
ipra_subst demand [TerminalGeneratorRank.subst_denominator]

theorem spectral_data (B X m C H Q : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (hx : Γ ⊢[PRAAx] integerMatrix X m)
    (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C)
    (e : Γ ⊢[PRAAx] eigen B X m (demand m C H Q)) :
    Γ ⊢[PRAAx] TerminalTraceGenerator.regular B m ⋏ exactTraces (lift X m) m (powers B m) m := by
  have hd : Γ ⊢[PRAAx] le one (num 4 + denominator m H Q) :=
    le_trans (Common.one_le_succ _) (le_add_left _ _)
  have y := integer_of_separation _ _ _ _ _ _ _ _ hb hh hq hd h sep hx a e
  refine .andI (certified _ _ _ _ _ hb hh hq h sep (le_refl _)
    (close_of_integer _ _ _ (Common.one_le_succ _) y)) ?_
  have t := dual_data _ _ _ _ hb hh hq h sep
  have v := t.andE₁
  have b := t.andE₂
  have u : Γ ⊢[PRAAx] le one (demand m C H Q) := Common.one_le_mul _ _ (Common.one_le_succ _) hd
  unfold exactTraces
  ipra_enter [hj] with [hd,hx,a,b,v,h,e,u] using [subst_integerMatrix,subst_entryBounds,subst_lift,
    TerminalLatticePolynomial.subst_inversePair,subst_eigen,subst_demand,TerminalGeneratorRank.subst_denominator,
    TerminalLatticeMixed.subst_inverseCap,TerminalLatticeBlocks.subst_dual,TerminalTraceGenerator.subst_powers,
    TerminalTraceRecovery.subst_trace,SpreadMatrixTrace.subst_tr,subst_power]
  have hj' := le_trans (le_succ_self _) hj
  have z := trace_error _ _ _ _ _ _ _ _ _ _ u a b v e h (le_of_lt hj')
  exact recorded_power _ _ _ _ _ hj' (le_add_right _ _) hx
    (distance_radius_mono _ _ _ _ _ _ u hd (spectral_final _ _ _ _ _ _ (le_of_lt hj')) z)

#print axioms spectral_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
