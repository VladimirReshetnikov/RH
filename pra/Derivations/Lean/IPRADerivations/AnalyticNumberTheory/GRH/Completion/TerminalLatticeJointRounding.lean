import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointDirect

/-! Identify the rounded power table with the traces of an actual
integer matrix. Keep the integer witness from the spectral estimate
through the rounding step. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_walk (X m j : PTm n) :
    Γ ⊢[PRAAx] same (lift (orbit X m j) m) (power (lift X m) m j) m m := by
  unfold orbit
  ipra_binduct_upto j using [subst_walk,subst_power,subst_same,subst_lift]
  · ipra_rw [start,power_zero] using [subst_same,subst_lift]
    exact lift_unit _
  · ipra_step [ih,_hi] using [subst_same,subst_walk,subst_power,subst_lift,subst_unit]
    ipra_rw [power_succ] using [subst_same]
    exact chain (flip (TerminalLatticeSpan.next _ _ _ _)) (pre _ _ ih)

theorem record (B m j x D : PTm n) (hj : Γ ⊢[PRAAx] lt j (m+m))
    (hd : Γ ⊢[PRAAx] le (num 4) D) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (h : Γ ⊢[PRAAx] distanceBounded (total (pure B m) m j) (embed x) one D) :
    Γ ⊢[PRAAx] embed (trace (powers B m) j) ≐ embed x := by
  have t := at_sample (pure B m) m (m+m) j hj
  exact (embed_congr (integerCode_congr t)).eqTrans
    (TerminalLatticeMixed.read_integer _ _ hx (distance_radius_mono_den (by ipra_pos) hd h))

theorem recorded_power (B X m j D : PTm n) (hj : Γ ⊢[PRAAx] lt j (m+m))
    (hd : Γ ⊢[PRAAx] le (num 4) D) (hx : Γ ⊢[PRAAx] integerMatrix X m)
    (h : Γ ⊢[PRAAx] distanceBounded (total (pure B m) m j) (embed (whole X m j)) one D) :
    Γ ⊢[PRAAx] embed (trace (powers B m) j) ≐ SpreadMatrixTrace.tr (power (lift X m) m j) m :=
  (record _ _ _ _ _ hj hd (whole_integer _ _ _ hx) h).eqTrans
    ((lifted_trace _ _).eqSymm.eqTrans (SpreadMatrixTrace.trace_eq (lift_walk _ _ _)))

#print axioms lift_walk
#print axioms record
#print axioms recorded_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
