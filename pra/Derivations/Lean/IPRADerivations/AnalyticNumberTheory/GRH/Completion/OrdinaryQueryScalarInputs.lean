import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramCross
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrescribedPair

/-! # An ordinary RH criterion with one scalar comparison

The rank, dimension, degree, sampling stage and prime cutoff determine
both factors. Test the size of the computed Gram factor at its frame
price. The condition below still requires a proof of that comparison
for suitable parameters at every dominating generated point. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalSupMetric (numeratorOf denominatorOf)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (rankFraction)

def sampleComparison (q : Request) (r v e M N : PTm 1) :=
  let g := chosenGram q r v e M N
  let w := clearingPair q r v e g (chosenLift q v e)
  w.gramCross q (zabs (numeratorOf g)) (denominatorOf g)

def scalarInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    let Ω := theory D x
    ∃ r v e M N, le one r ∈ Ω ∧ le r v ∈ Ω ∧
      rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
      le one e ∈ Ω ∧ le one M ∈ Ω ∧ le (principalData q q.tailOrder one).far N ∈ Ω ∧
      sampleComparison q r v e M N ∈ Ω

theorem cleared_of_scalar (u : PTm 1) (inputs : scalarInputs u) : clearedNorms u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,M,N,hr,rv,rank,he,hm,far,test⟩ := inputs D x gen dom
  let g := chosenGram q r v e M N
  let y := chosenLift q v e
  let w := clearingPair q r v e g y
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  obtain ⟨arith,vol⟩ := chosen_arithmetic q r v e M N hN guard hr rv rank he hm far
  refine ⟨r,v,e,g,y,chosenProjector q e,w.volumeCeiling q,arith,?_,vol⟩
  have hg := arith.1
  ipra_derive [guard,hg,test]
  exact w.gram_of_estimate q (w.framePrice q) guard (w.estimate_of_gram_cross q guard hg test)

theorem rh_of_scalar_inputs_at_cutoff (h : scalarInputs cutoff) : RHDerivable :=
  rh_of_cleared_at_cutoff (cleared_of_scalar cutoff h)

#print axioms cleared_of_scalar
#print axioms rh_of_scalar_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
