import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDividedSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseWindow

/-! # The prime window for a product with the prescribed orders

At full rank the prime estimate reads the orders directly from the
product. There is no choice of a basis or of auxiliary columns here. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)
open RationalLogarithmRate (under under_drop_factor)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeCeilingAndMultiModulusBounds (under_prescribed_of_row_bounds)

def samplePriceComparison (q : Request) (r M B L : PTm 1) (σ : ZT 1) : Prop :=
  ∀ {Γ : List (Fm PTm 1)}, (Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) → (Γ ⊢[PRAAx] le one r) →
    (Γ ⊢[PRAAx] endpointsPaid q M B L (sampleSource q M).far) →
    (Γ ⊢[PRAAx] zle (rankedPrice q r r M B L (sampleSource q M).far) (ZT.ofNat B*σ))

theorem sample_price_under {D : PRAModel} {x : D.V}
    (q : Request) (r M B L : PTm 1) (σ : ZT 1)
    (bound : samplePriceComparison q r M B L σ)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hr : le one r ∈ theory D x) (hm : le one M ∈ theory D x)
    (hB : le one B ∈ theory D x)
    (mesh : le (cutoffCoordinate*(principalData q q.tailOrder one).base) B ∈ theory D x)
    (hl : le (B*orderLimit q M) L ∈ theory D x) :
    let N := (sampleSource q M).far
    let X := sampleProduct q r r (samplePower q) M N
    under (zabs (numeratorOf X)) (denominatorOf X) (orderScale q M*fact L) σ ∈ theory D x := by
  intro N X
  let z := sampleSource q M
  have far : le z.far z.exceptionPrime ∈ theory D x := by
    ipra_derive [guard]
    exact ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂.andE₂.andE₁
  have hL : le (B*z.far) L ∈ theory D x := by
    ipra_derive [far,hl]
    exact le_trans (mul_le_mul_left B (le_trans far (le_succ_self _))) hl
  have paid := endpoints_paid_through q M B L z.far guard hm far mesh hl
  have rate : under (zabs (numeratorOf X)) (denominatorOf X) (orderScale q M*(B*fact L))
      (rankedPrice q r r M B L N) ∈ theory D x := by
    refine under_prescribed_of_row_bounds (sampleOrders q r r (samplePower q) M)
      (rankedAllowanceRow q r M) (rankedDiscountRow q r r M) B L (orderScale q M) N
      (of_derivation .nil (order_scale_positive q M)) hB hL ?_
    intro p _
    ipra_derive [guard]
    ipra_enter [hp] with [guard]
    rw [ranked_discount_at,ranked_allowance_at]
    have row := ranked_order_bound q r r M p hN guard hp (le_refl r)
    ipra_zle [requiredOrder] zsl row
  ipra_derive [guard,hr,paid,hB,rate]
  have cmp := bound guard hr paid
  exact under_drop_factor (order_scale_positive q M) hB (factorial_positive L) rate cmp

theorem sample_window_under {D : PRAModel} {x : D.V}
    (q : Request) (r M B L : PTm 1) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hr : le one r ∈ theory D x) (hm : le one M ∈ theory D x)
    (hB : le one B ∈ theory D x)
    (mesh : le (cutoffCoordinate*(principalData q q.tailOrder one).base) B ∈ theory D x)
    (hl : le (B*orderLimit q M) L ∈ theory D x) :
    let N := (sampleSource q M).far
    let X := sampleProduct q r r (samplePower q) M N
    under (zabs (numeratorOf X)) (denominatorOf X) (orderScale q M*fact L)
      (windowPrice q r r M B L) ∈ theory D x :=
  sample_price_under q r M B L (windowPrice q r r M B L)
    (fun {_Γ} guard hr paid => ranked_price_le_window q r r M B L guard hr paid)
    hN guard hr hm hB mesh hl

#print axioms sample_price_under
#print axioms sample_window_under

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
