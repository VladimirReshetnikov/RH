import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryValuationNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalMaximum

/-! Eliminate the free archimedean numerator at both ordinary queries. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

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
open OrdinaryInvolutionQueryRule (Request)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalDeterminantProduct (clearing valuationClearing valuationRow
  principalMaximum net_at_maximum height_at_maximum)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator)

def maximumHeight (a : Request) (t B Q h r v : PTm 1) :=
  let s := a.movingInputs
  let z := principalData a t B
  principalMaximum s (movingOrder t) B (fieldDiscriminant s) (valuationClearing z h) h r
    (valuationRow z Q h r) (succ (denominatorOf Q)) v

/-- One height comparison with a computed integer replaces the paired
height and net tests, using precisely the same norm and dimensions. -/
def maximumNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B : PTm 1) (Q h r v : PTm 1),
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate T B)
        (ZT.ofNat h*maximumHeight a t B Q h r v) ∈ Ω

theorem maximum_iff_valuation (y : PTm 1) : maximumNorms y ↔ valuationNorms y := by
  constructor
  · intro bound M x gen dom guard
    obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,rate⟩ := bound M x gen dom guard
    let a := (ordinary y).actual cutoff y
    let t := a.tailOrder
    let s := a.movingInputs
    let z := principalData a t B
    have supply := dom.ordinary_supply y
    have src := a.supply_sources t
    have large := a.supply_large t
    have nil : Uses (theory M x) [] := by simp [Uses]
    refine ⟨B,Q,h,r,v,maximumHeight a t B Q h r v,pos,rep,nz,fit,rate,?_⟩
    have ctx := prepend rep (prepend supply nil)
    exact close (maximal M x) ctx (net_at_maximum s (movingOrder t) B (fieldDiscriminant s)
      (valuationClearing z h) h r (valuationRow z Q h r) (succ (denominatorOf Q)) v
      src.wk large.wk (item ctx 0))
  · intro bound M x gen dom guard
    obtain ⟨B,Q,h,r,v,arch,pos,rep,nz,fit,rate,net⟩ := bound M x gen dom guard
    let a := (ordinary y).actual cutoff y
    let t := a.tailOrder
    let s := a.movingInputs
    let z := principalData a t B
    have supply := dom.ordinary_supply y
    have src := a.supply_sources t
    have large := a.supply_large t
    have nil : Uses (theory M x) [] := by simp [Uses]
    refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
    have ctx := prepend rep (prepend pos (prepend rate (prepend net (prepend supply nil))))
    exact close (maximal M x) ctx (height_at_maximum s (movingOrder t) B (fieldDiscriminant s)
      (valuationClearing z h) h r (valuationRow z Q h r) (succ (denominatorOf Q)) v
      _ _ arch src.wk.wk.wk.wk large.wk.wk.wk.wk (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

theorem rh_of_maximum_norms_at_cutoff (h : maximumNorms cutoff) : RHDerivable :=
  rh_of_valuation_norms_at_cutoff ((maximum_iff_valuation _).mp h)

theorem rh_of_maximum_norms (first : maximumNorms cutoff) (_second : maximumNorms (two*cutoff)) :
    RHDerivable := rh_of_maximum_norms_at_cutoff first

#print axioms maximum_iff_valuation
#print axioms rh_of_maximum_norms_at_cutoff
#print axioms rh_of_maximum_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
