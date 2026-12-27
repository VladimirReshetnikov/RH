import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleSupport

/-! # A bounded prime test with the two maximal order class contributions -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_or_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open TerminalJoinNearBound (rankFraction)
open RHEndpointUnit (cutoff)

variable {D : PRAModel} {x : D.V} (q : Request)

/-- This bound only uses the two unpowered rational denominators. -/
def sampleLimit (w : NormPair) :=
  succ ((principalData q q.tailOrder one).far + denominatorOf w.gram + denominatorOf w.lifts)

theorem sample_until (w : NormPair) (M d l : PTm 1) {p : PTm 1}
    (hp : prime p ∈ theory D x)
    (test : lt p (sampleLimit q w) ∈ theory D x → w.sampledValue q M d l p ∈ theory D x) :
    w.sampledValue q M d l p ∈ theory D x := by
  rcases mem_or_iff.mp (of_derivation (M := D) (x := x) .nil (lt_or_le p (sampleLimit q w)))
    with early | late
  · exact test early
  ipra_derive [hp,late]
  unfold sampleLimit at late
  refine w.sampled_after q M d l hp ?_ ?_ ?_
  · exact le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
      (le_trans (le_succ_self _) late)
  · exact le_trans (Common.succ_le_succ (le_trans (le_add_left _ _) (le_add_right _ _))) late
  · exact le_trans (Common.succ_le_succ (le_add_left _ _)) late

def finiteSamples (r v e g y M : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let w := clearingPair q r v e g y
  let z := principalData q q.tailOrder one
  le one r ∈ Ω ∧ le r v ∈ Ω ∧
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
    le one e ∈ Ω ∧ le one M ∈ Ω ∧
    ∀ p, prime p ∈ Ω → lt p (sampleLimit q w) ∈ Ω → sampleSupport q w p ∈ Ω →
      w.sampledValue q M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p ∈ Ω

theorem represented_of_finite {r v e g y M : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (h : finiteSamples q r v e g y M (theory D x)) :
    representedTests q r v e g y M D x := by
  obtain ⟨hr,rv,rank,he,hm,test⟩ := h
  refine represented_of_support q r v e g y M hN hr rv rank he hm ?_
  intro w z p hp hs
  exact sample_until q _ _ _ _ hp (fun early => test p hp early hs)

def finiteSampleInputs (u : PTm 1) :=
  let t := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ r v e g y M, finiteSamples t r v e g y M (theory D x) ∧
      realInputs t (clearingPair t r v e g y) (theory D x)

theorem represented_of_finite_inputs (u : PTm 1) (h : finiteSampleInputs u) : representedInputs u := by
  intro D x gen dom
  obtain ⟨r,v,e,g,y,M,tests,real⟩ := h D x gen dom
  exact ⟨r,v,e,g,y,M,represented_of_finite _ (le_add_left _ _) tests,real⟩

theorem rh_of_finite_samples_at_cutoff (h : finiteSampleInputs cutoff) : RHDerivable :=
  rh_of_represented_inputs_at_cutoff (represented_of_finite_inputs cutoff h)

#print axioms sample_until
#print axioms represented_of_finite
#print axioms represented_of_finite_inputs
#print axioms rh_of_finite_samples_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
