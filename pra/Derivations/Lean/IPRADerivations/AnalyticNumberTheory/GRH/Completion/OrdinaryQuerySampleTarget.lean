import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairChartRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselMoments

/-! # The two selected primes as a target for the chart ranks

The principal norm certificate gives the strict order of the two
primes. Each filtered rank list contains the identity, and their
product is the sample count used in the moment estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan (RankTarget)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeWindowTowerFinalSupply (principal_norm_above_cutoff)
open SelectedLevelFinalPrime (sixteen_of_orig)
open NearRowsCofinal (cutoffCoordinate)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero)
open RSA (gcd_distinct_primes)

variable (r : Request) (w : RegularWitness)

def sampleTarget : RankTarget 1 :=
  let e := querySpan r w.projection.span
  ⟨keep,keep,e.q,e.p,Tuple.total e.q e.d e.f,Tuple.total e.p e.d e.f,
    sampleParameters e e.q,sampleParameters e e.p⟩

theorem sampleTarget_valid (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (sampleTarget r w).valid := by
  let e := querySpan r w.projection.span
  let t := r.tailOrder
  have src := r.supply_sources t
  have orig := (selected_query r hN).andE₂.andE₁
  have ordered : [r.supplyGuard t] ⊢[PRAAx] lt e.q e.p :=
    (principal_norm_above_cutoff r.movingInputs cutoffCoordinate (movingOrder t)
      src.andE₁ src.andE₂ Prf.hyp0.andE₂.andE₂ (sixteen_of_orig _ orig.wk) Prf.hyp0.andE₂.andE₁).andE₁
  have fields := bessel_fields r w false hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁.andE₁
  have cop := gcd_distinct_primes fields.andE₁.andE₂.andE₂ fields.andE₂.andE₁.andE₂.andE₂
    (.impI (lt_irrefl e.p _ (lt_congr Prf.hyp0 (.eqRefl _) ordered.wk)))
  refine .andI (le_trans Common.one_le_two hq) (.andI (le_trans Common.one_le_two hp)
    (.andI cop ?_))
  change _ ⊢[PRAAx] le one (sampleCount r w)
  exact Common.one_le_mul _ _
    (Simultaneous.Samples.size_pos e.d e.f hq (keep_zero _ _ e.f hq))
    (Simultaneous.Samples.size_pos e.d e.f hp (keep_zero _ _ e.f hp))

#print axioms sampleTarget_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
