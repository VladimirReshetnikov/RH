import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeilingTest

/-! Test the height at the computed maximum with arithmetic on positive rational bounds. -/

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
open TerminalDeterminantProduct (clearing valuationClearing)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (top bottom fits under_of_ceiling)
open TerminalRateClearing (denominator exact_scale)

/-- The relaxed test at the maximum is necessary for these witnesses.
The test one numerator unit below the maximum is sufficient. -/
def ceilingNorms (y : PTm 1) (reserve : Bool) : Prop :=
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
      let D := denominator s cutoffCoordinate T B
      let bound := ZT.ofNat h*maximumHeight a t B Q h r v
      let num := if reserve then bound-ZT.ofNat one else bound
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le (zabs (numeratorOf Q)*bottom D num) (top D num*denominatorOf Q) ∈ Ω

theorem ordinary_scale_pos {M : PRAModel} {x : M.V} (y B : PTm 1)
    (dom : dominates M x) (pos : le one B ∈ theory M x) :
    let a := (ordinary y).actual cutoff y
    le one (denominator a.movingInputs cutoffCoordinate (movingOrder a.tailOrder) B) ∈
      theory M x := by
  intro a
  have src := a.supply_sources a.tailOrder
  have large := a.supply_large a.tailOrder
  have ctx := prepend pos (prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx
    (exact_scale a.movingInputs _ _ B src.andE₁.wk src.andE₂.wk large.wk Prf.hyp0).andE₁

theorem ceiling_of_maximum (y : PTm 1) (bound : maximumNorms y) : ceilingNorms y false := by
  intro M x gen dom guard
  obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,rate⟩ := bound M x gen dom guard
  refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
  have ctx := prepend (ordinary_scale_pos y B dom pos) (prepend rate (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (fits _ _ _ _ Prf.hyp0 Prf.hyp1)

theorem maximum_of_reserved_ceiling (y : PTm 1) (bound : ceilingNorms y true) :
    maximumNorms y := by
  intro M x gen dom guard
  obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,test⟩ := bound M x gen dom guard
  let a := (ordinary y).actual cutoff y
  refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
  have ctx := prepend (ordinary_scale_pos y B dom pos) (prepend nz (prepend test
    (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (under_of_ceiling _ _ _
    (ZT.ofNat h*maximumHeight a a.tailOrder B Q h r v) (item ctx 0)
    (.andI (item ctx 1) (RationalNormalForm.denominator_positive Q)) (item ctx 2))

theorem rh_of_reserved_ceilings_at_cutoff (h : ceilingNorms cutoff true) : RHDerivable :=
  rh_of_maximum_norms_at_cutoff (maximum_of_reserved_ceiling _ h)

theorem rh_of_reserved_ceilings (first : ceilingNorms cutoff true)
    (_second : ceilingNorms (two*cutoff) true) :
    RHDerivable := rh_of_reserved_ceilings_at_cutoff first

#print axioms ceiling_of_maximum
#print axioms maximum_of_reserved_ceiling
#print axioms rh_of_reserved_ceilings_at_cutoff
#print axioms rh_of_reserved_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
