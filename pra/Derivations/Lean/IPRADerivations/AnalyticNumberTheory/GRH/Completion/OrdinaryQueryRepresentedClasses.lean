import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRepresented
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledCharge

/-! # Class quotients of the selected trace order

The ordinary class charge and the class charge at the chosen level
may use different represented quotients. They only need to account
for the powers at the prime currently being tested. The denominator
is common to all of these choices. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (representedQuotient)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (atLevel index_data)
open OrdinaryTwistParameter (coefficient)
open Primes (prime)

variable {D : PRAModel} {x : D.V} (q : Request) {p a b c U R : PTm 1}

def classQuotient (R : PTm 1) (D : PRAModel) (x : D.V) :=
  let d := q.movingInputs.twist
  representedQuotient (atLevel d cutoffCoordinate) (coefficient d) R D x

theorem class_quotient_dvd (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (rep : classQuotient q R D x) : dvd R (traceIndex q) ∈ theory D x := by
  have src := (selected_query q hN).andE₁
  have h := index_data cutoffCoordinate src.andE₂.andE₁ (query_twist_residue q hN)
  exact h.represented_dvd .nil rep

def primeClasses (p a b c U : PTm 1) (D : PRAModel) (x : D.V) :=
  ∃ S R : PTm 1, classQuotient q S D x ∧ classQuotient q R D x ∧
    dvd (pw p a) S ∈ theory D x ∧ dvd (pw p b) U ∈ theory D x ∧
    dvd (pw p c) (R*levelGroup q q.tailOrder) ∈ theory D x

theorem NormPair.sampled_of_classes (w : NormPair) (M e l : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x) (hp : prime p ∈ theory D x)
    (hU : le one U ∈ theory D x) (classes : primeClasses q p a b c U D x)
    (test : w.sampledValue q M (pw p (projectorCharge q e p a b c)) l p ∈ theory D x) :
    w.sampledValue q M
      (fixedProjector q e (traceIndex q*U) (traceIndex q*levelGroup q q.tailOrder)) l p
      ∈ theory D x := by
  obtain ⟨S,R,hS,hR,ha,hb,hc⟩ := classes
  have ds := class_quotient_dvd q hN hS
  have dr := class_quotient_dvd q hN hR
  have hH := of_derivation (ipra_uses [guard]) (trace_index_bits q q.tailOrder hN).andE₁
  ipra_derive [guard,hp,hH,hU,ha,hb,hc,ds,dr,test]
  exact w.sampled_of_charge q M e l guard hp hH hU (dvd_trans_all ha ds) hb
    (dvd_trans_all hc (dvd_mul_pair dr (dvd_refl _))) test

#print axioms class_quotient_dvd
#print axioms NormPair.sampled_of_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
