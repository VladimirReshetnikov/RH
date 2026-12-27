import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFixedProjector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceInputs

/-! # A determinant criterion before choosing the terminal mesh

Two class bounds determine one projection integer at every prime.
The local threshold and index allowance can be tested at any one
positive harmonic mesh. No cutoff depending on the resulting norms
occurs in the hypotheses. The rank, arithmetic data and real
estimates still have to be realized together. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (rankFraction)
open TerminalRateHeckeBudget (classBound)

def classTests (q : Request) (r v e g y O J M : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let w := clearingPair q r v e g y
  let z := principalData q q.tailOrder one
  let l := e*z.lifts*z.rank
  le one r ∈ Ω ∧ le r v ∈ Ω ∧
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
    le one e ∈ Ω ∧ classBound O cutoffCoordinate ∈ Ω ∧ classBound J cutoffCoordinate ∈ Ω ∧
    le one M ∈ Ω ∧ ∀ p : PTm 1, prime p ∈ Ω →
      w.sampledValue q M (fixedProjector q e O J) l p ∈ Ω

def classInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ (r v e g y O J M : PTm 1), classTests q r v e g y O J M (theory D x) ∧
      realInputs q (clearingPair q r v e g y) (theory D x)

theorem local_of_class_tests {D : PRAModel} {x : D.V} (q : Request)
    {r v e g y O J M : PTm 1} (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (tests : classTests q r v e g y O J M (theory D x)) :
    localInputs q r v e g y (fixedProjector q e O J) (theory D x) := by
  obtain ⟨hr,rv,rank,he,odd,classes,hm,values⟩ := tests
  let w := clearingPair q r v e g y
  let d := fixedProjector q e O J
  refine ⟨hr,rv,rank,he,?_,?_⟩
  · ipra_derive [guard,odd,classes]
    exact fixed_projector_fits q r v e g y O J guard odd classes
  · intro p _ hp
    have h := values p hp
    ipra_derive [guard,hm,h]
    exact w.value_of_sampled q M d _ p guard hm h

theorem source_of_classes (u : PTm 1) (inputs : classInputs u) : sourceInputs u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,g,y,O,J,M,tests,cap⟩ := inputs D x gen dom
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  exact ⟨r,v,e,g,y,_,local_of_class_tests q guard tests,cap⟩

theorem rh_of_class_inputs_at_cutoff (inputs : classInputs cutoff) : RHDerivable :=
  rh_of_source_inputs_at_cutoff (source_of_classes cutoff inputs)

#print axioms local_of_class_tests
#print axioms source_of_classes
#print axioms rh_of_class_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
