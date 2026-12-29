import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleRate

/-! # From the two weighted sums to the scalar Gram comparison -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)
open RationalLogarithmRate (primeSignedPrices)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)} (q : Request) (M B L : PTm 1)

def orderLimit := count (sampleSource q M)

def orderPair :=
  let P := samplePower q
  clearingPair q one one P (chosenGram q one one P M (orderLimit q M)) (chosenLift q one P)

def orderBudget (cost : ZT 1) :=
  let w := orderPair q M
  let T := B*fact L
  let D := orderScale q M
  let A := liftScale q
  zle (ZT.ofNat (w.factors.scale q).K*(ZT.ofNat A*cost+
       ZT.ofNat (D*T)*(liftOrder q one (samplePower q)+ZT.ofNat one)))
    (ZT.ofNat (D*(T*A))*(w.framePrice q-ZT.ofNat one))

def weightedTest :=
  let N := orderLimit q M
  orderBudget q M B L (orderTotal q M B L N)

theorem sample_budget_of_orders (cost : ZT 1)
    (bound : let f := sampleOrders q one one (samplePower q) M
             let N := orderLimit q M
             Γ ⊢[PRAAx] zle (ZT.ofNat (orderScale q M)*(primeSignedPrices f B L).sum N (var 0)) cost)
    (test : Γ ⊢[PRAAx] orderBudget q M B L cost) :
    Γ ⊢[PRAAx] sampleBudgetAt q one one (samplePower q) M (orderLimit q M) B L := by
  apply IntOrder.zle_scale_cancel (order_scale_positive q M)
  ipra_zle [orderBudget,orderPair,sampleBudgetAt]
    zsl test + 𝔞 (((orderPair q M).factors.scale q).K*liftScale q)*zsl bound

theorem comparison_of_weighted {D : PRAModel} {x : D.V}
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hk : le one (sampleSource q M).rank ∈ theory D x)
    (far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x)
    (hb : le one B ∈ theory D x)
    (hl : le (B*orderLimit q M) L ∈ theory D x)
    (test : weightedTest q M B L ∈ theory D x) :
    sampleComparison q one one (samplePower q) M (orderLimit q M) ∈ theory D x := by
  let N := orderLimit q M
  have bound := order_total_bound q M B L N hk far
  ipra_derive [guard,hb,hl,bound,test]
  exact sample_comparison_of_budget_at q one one (samplePower q) M N B L guard hb hl
    (sample_budget_of_orders q M B L (orderTotal q M B L N) bound test)

#print axioms sample_budget_of_orders
#print axioms comparison_of_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
