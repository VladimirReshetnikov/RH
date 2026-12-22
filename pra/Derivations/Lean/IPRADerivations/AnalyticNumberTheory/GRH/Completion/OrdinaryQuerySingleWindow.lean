import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # A fixed prime product sufficient for ordinary RH

Compactness is applied after deriving the near estimate. Only a
single arithmetic inequality in the original model remains open. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

open PrimeRemainderCofinalNearScale (cutoffFloor)
open PrimeRemainderCenterName (source)

/-- Test a fixed formula in the generated submodel at the original query. -/
def windowModels (F : PrimeRemainderPairedSourceConfiguration.Inputs → PTm 1 → Fm PTm 1) (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    r.cofinalGuard r.tailOrder ∈ theory M x →
    F r.movingInputs (movingOrder r.tailOrder) ∈ theory M x

theorem windowModels.map {F G : PrimeRemainderPairedSourceConfiguration.Inputs → PTm 1 → Fm PTm 1} {y : PTm 1}
    (h : windowModels F y)
    (step : ∀ {Γ : List (Fm PTm 1)} (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1),
      (Γ ⊢[PRAAx] source s.leftModulus s.twist) →
      (Γ ⊢[PRAAx] source s.rightModulus s.twist) →
      (Γ ⊢[PRAAx] le (cutoffFloor s t) cutoffCoordinate) →
      (Γ ⊢[PRAAx] F s t) → (Γ ⊢[PRAAx] G s t)) : windowModels G y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  change r.cofinalGuard t ∈ theory M x at guard
  ipra_derive [bound := h M x gen dom guard,guard]
  have src := r.cofinal_source t
  exact step r.movingInputs (movingOrder t) src.andE₁.wk src.andE₂.wk
    (le_trans (le_add_right _ _) guard.andE₂) bound

def singlePrimeModels (y : PTm 1) : Prop :=
  windowModels (fun s => singleWindow s cutoffCoordinate) y

theorem rh_of_single_window_at_cutoff (h : singlePrimeModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  apply rh_of_eventual_at_cutoff
  refine eventual_of_near_models cutoff ?_
  exact windowModels.map (G := TerminalContext.nearRow) h
    (fun s t => single_window_power s cutoffCoordinate t)

def primeProductModels (y : PTm 1) : Prop :=
  windowModels (fun s => singleProduct s cutoffCoordinate) y

theorem single_prime_of_product (y : PTm 1) (h : primeProductModels y) : singlePrimeModels y :=
  windowModels.map h (fun s t => window_of_single_product s cutoffCoordinate t)

theorem rh_of_prime_product_at_cutoff (h : primeProductModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_single_window_at_cutoff (single_prime_of_product cutoff h)

#print axioms rh_of_single_window_at_cutoff
#print axioms single_prime_of_product
#print axioms rh_of_prime_product_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
