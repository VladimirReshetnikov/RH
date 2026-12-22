import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow

/-! Compute the clearing and signed row from each proposed norm.
Only the global inequalities on that exact price remain to be supplied
alongside the scale, nonvanishing and rank conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalDeterminantProduct (clearing principalNet valuationClearing valuationRow
  principal_valuation_row)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator)

def valuationNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B : PTm 1) (Q h r v : PTm 1) (arch : ZT 1),
      let z := principalData a t B
      let R := valuationRow z Q h r
      let A := valuationClearing z h
      let extra := succ (denominatorOf Q)
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate T B)
        (ZT.ofNat h*arch) ∈ Ω ∧
      principalNet s T B (fieldDiscriminant s) A h r R extra v arch ∈ Ω

theorem local_of_valuation_norms (y : PTm 1) (h : valuationNorms y) : localNorms y := by
  intro M x gen dom guard
  obtain ⟨B,Q,h,r,v,arch,pos,rep,nz,fit,rate,net⟩ := h M x gen dom guard
  let a := (ordinary y).actual cutoff y
  let z := principalData a a.tailOrder B
  refine ⟨B,valuationRow z Q h r,Q,valuationClearing z h,h,r,v,arch,pos,rep,nz,fit,?_,rate,net⟩
  intro p _ hp
  have primeCtx : Uses (theory M x) [prime p] := by simp [Uses,hp]
  exact close (maximal M x) primeCtx (principal_valuation_row z Q h r p .hyp0)

theorem rh_of_valuation_norms_at_cutoff (h : valuationNorms cutoff) : RHDerivable :=
  rh_of_local_norms_at_cutoff (local_of_valuation_norms _ h)

theorem rh_of_valuation_norms (first : valuationNorms cutoff) (_second : valuationNorms (two*cutoff)) :
    RHDerivable := rh_of_valuation_norms_at_cutoff first

#print axioms local_of_valuation_norms
#print axioms rh_of_valuation_norms_at_cutoff
#print axioms rh_of_valuation_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
