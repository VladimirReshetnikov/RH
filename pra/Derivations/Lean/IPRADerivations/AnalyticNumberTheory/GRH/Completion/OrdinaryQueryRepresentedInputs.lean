import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRepresentedClasses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwistProduct

/-! # A primewise criterion for the determinant argument

The positive twist integer is computed from the query. The ordinary
and level class contributions may use quotients
chosen after the prime. Their orders need no growth hypotheses.
The sampled prime inequalities and the real estimates on the same
rational data remain hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (rankFraction)

def representedTests (q : Request) (r v e g y M : PTm 1) (D : PRAModel) (x : D.V) :=
  let w := clearingPair q r v e g y
  let z := principalData q q.tailOrder one
  let l := e*z.lifts*z.rank
  let Ω := theory D x
  le one r ∈ Ω ∧ le r v ∈ Ω ∧
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
    le one e ∈ Ω ∧
    le one M ∈ Ω ∧ ∀ p : PTm 1, prime p ∈ Ω → ∃ a b c : PTm 1,
      primeClasses q p a b c (twistInteger q) D x ∧
      w.sampledValue q M (pw p (projectorCharge q e p a b c)) l p ∈ Ω

def representedInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ (r v e g y M : PTm 1), representedTests q r v e g y M D x ∧
      realInputs q (clearingPair q r v e g y) (theory D x)

theorem class_tests_of_represented {D : PRAModel} {x : D.V} (q : Request)
    {r v e g y M : PTm 1} (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (tests : representedTests q r v e g y M D x) :
    classTests q r v e g y (traceIndex q*twistInteger q) (traceIndex q*levelGroup q q.tailOrder)
      M (theory D x) := by
  obtain ⟨hr,rv,rank,he,hm,values⟩ := tests
  have bounds := of_derivation (ipra_uses [guard]) (twist_integer_bounds q q.tailOrder hN)
  have level := of_derivation (ipra_uses [guard]) (trace_level_fits q q.tailOrder hN)
  refine ⟨hr,rv,rank,he,?_,level,hm,?_⟩
  · ipra_derive [guard,bounds]
    exact trace_product_fits q q.tailOrder hN guard (b := num 2000)
      (by ipra_le 1971) (le_refl _) bounds
  · intro p hp
    obtain ⟨a,b,c,classes,test⟩ := values p hp
    exact NormPair.sampled_of_classes q (clearingPair q r v e g y) M e _ hN guard hp bounds.1 classes test

theorem classes_of_represented (u : PTm 1) (inputs : representedInputs u) : classInputs u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  obtain ⟨r,v,e,g,y,M,tests,cap⟩ := inputs D x gen dom
  exact ⟨r,v,e,g,y,_,_,M,class_tests_of_represented q hN guard tests,cap⟩

theorem rh_of_represented_inputs_at_cutoff (inputs : representedInputs cutoff) : RHDerivable :=
  rh_of_class_inputs_at_cutoff (classes_of_represented cutoff inputs)

#print axioms class_tests_of_represented
#print axioms classes_of_represented
#print axioms rh_of_represented_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
