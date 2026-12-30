import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDividedInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBudget

/-! # A single mesh for the full-rank product

Take the dimension and rank equal to the denominator of the sampled
base logarithm. This makes the step count an exact multiple of the
numerator. The mesh is the only choice left in the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)
open RationalLogarithmRate (bounded_divide_of_joint_rate lowerMeshDen_positive)
open RHEndpointUnit (cutoff)


variable (q : Request) (M : PTm 1)

def pricedBalance (price : PTm 1 → PTm 1 → ZT 1) :=
  let w := orderPair q M
  let r := (sampleSource q M).baseLogDen
  let e := samplePower q
  let K := liftCoefficient q
  let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
  let c := w.factors.price q
  let σ := price c.mesh c.horizon
  zle (ZT.ofNat (K*E)*σ + ZT.ofNat (orderScale q M)*w.jointLiftUpper q r r e)
    (ZT.ofNat (orderScale q M*K)*ZT.ofNat (E*(w.levelSaving q r r e M+e*r*w.cyclicSaving q)))

theorem divided_price_of_comparison {D : PRAModel} {x : D.V}
    (price : PTm 1 → PTm 1 → ZT 1)
    (bound : ∀ B L, samplePriceComparison q (sampleSource q M).baseLogDen M B L (price B L))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hm : le one M ∈ theory D x) (fit : pricedBalance q M price ∈ theory D x) :
    dividedPrice q (sampleSource q M).baseLogDen (samplePower q) M ∈ theory D x := by
  let w := orderPair q M
  let e := samplePower q
  let r := (sampleSource q M).baseLogDen
  let z := principalData q q.tailOrder one
  let c := w.factors.price q
  have clock := of_derivation (ipra_uses [guard]) (w.factors.price_window q Prf.hyp0)
  simp only [mem_and_iff] at clock
  have hr : le one r ∈ theory D x := of_derivation .nil (lowerMeshDen_positive _ _)
  have rate := sample_price_under q r M c.mesh c.horizon (price c.mesh c.horizon)
    (bound c.mesh c.horizon) hN guard hr hm clock.1 clock.2.1 clock.2.2.1
  ipra_derive [guard,hr,fit,rate]
  have scales := NormPair.price_scales q guard
  have inv := w.divided_inverse q r e M hN guard
  have joint := w.joint_lift_upper q r r e hN guard hr (le_refl r) (Common.one_le_succ _) (by
    ipra_rw [monus_self r]
    ipra_le!)
  exact .andI inv.andE₁.andE₁ (bounded_divide_of_joint_rate (X := sampleProduct q r r e M z.far)
    (price := liftOrder q r e) (order_scale_positive q M) (factorial_positive c.horizon)
    scales.andE₁ scales.andE₂ rate inv joint fit)

theorem rh_of_priced_balance_at_cutoff
    (price : PTm 1 → PTm 1 → PTm 1 → ZT 1)
    (bound : let s := (ordinary cutoff).actual cutoff cutoff
             ∀ M B L, samplePriceComparison s (sampleSource s M).baseLogDen M B L (price M B L))
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
           ∃ M, le one M ∈ theory D x ∧ pricedBalance s M (price M) ∈ theory D x) :
    RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D x gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨M,hm,fit⟩ := h D x gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  have guard := dom.ordinary_supply cutoff
  let r := (sampleSource s M).baseLogDen
  exact ⟨_,_,_,_,_,divided_product s r (samplePower s) M hN guard
    (of_derivation .nil (lowerMeshDen_positive _ _)) (of_derivation .nil (Common.one_le_succ _)) hm
    (divided_price_of_comparison s M (price M) (bound M) hN guard hm fit)⟩

def fullWindowPrice :=
  let r := (sampleSource q M).baseLogDen
  windowPrice q r r M

def dividedBalance := pricedBalance q M (fullWindowPrice q M)

theorem full_window_comparison (B L : PTm 1) :
    samplePriceComparison q (sampleSource q M).baseLogDen M B L (fullWindowPrice q M B L) :=
  fun {_Γ} guard hr paid =>
    let r := (sampleSource q M).baseLogDen
    ranked_price_le_window q r r M B L guard hr paid

theorem divided_price_of_balance {D : PRAModel} {x : D.V}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hm : le one M ∈ theory D x) (fit : dividedBalance q M ∈ theory D x) :
    dividedPrice q (sampleSource q M).baseLogDen (samplePower q) M ∈ theory D x :=
  divided_price_of_comparison q M (fullWindowPrice q M) (full_window_comparison q M) hN guard hm fit

theorem rh_of_divided_balance_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
           ∃ M, le one M ∈ theory D x ∧ dividedBalance s M ∈ theory D x) :
    RHDerivable := by
  let s := (ordinary cutoff).actual cutoff cutoff
  exact rh_of_priced_balance_at_cutoff (fullWindowPrice s) (full_window_comparison s) h

#print axioms divided_price_of_comparison
#print axioms rh_of_priced_balance_at_cutoff
#print axioms full_window_comparison
#print axioms divided_price_of_balance
#print axioms rh_of_divided_balance_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
