import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingleWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeClassWindow

/-! # Alternative product estimates sufficient for ordinary RH

All three estimates use the same input, order and selected cutoff. Any of them suffices. Their validity in the generated models is still open. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open RHEndpointUnit (cutoff)

def classProductModels (y : PTm 1) : Prop :=
  windowModels (fun s => singleClassProduct s cutoffCoordinate) y

theorem prime_product_of_class (y : PTm 1) (h : classProductModels y) : primeProductModels y :=
  windowModels.map h (fun s t => product_of_single_class s cutoffCoordinate t)

theorem rh_of_class_product_at_cutoff (h : classProductModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_prime_product_at_cutoff (prime_product_of_class cutoff h)

def factorialModels (y : PTm 1) : Prop :=
  windowModels (fun s => singleFactorial s cutoffCoordinate) y

theorem class_of_factorial (y : PTm 1) (h : factorialModels y) : classProductModels y :=
  windowModels.map h (fun s t => class_of_single_factorial s cutoffCoordinate t)

theorem rh_of_factorial_at_cutoff (h : factorialModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_class_product_at_cutoff (class_of_factorial cutoff h)

#print axioms rh_of_factorial_at_cutoff

def layerProductModels (y : PTm 1) : Prop :=
  windowModels (fun s => singleLayerProduct s cutoffCoordinate) y

theorem prime_product_of_layers (y : PTm 1) (h : layerProductModels y) : primeProductModels y :=
  windowModels.map h (fun s t => product_of_single_layers s cutoffCoordinate t)

theorem rh_of_layer_product_at_cutoff (h : layerProductModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_prime_product_at_cutoff (prime_product_of_layers cutoff h)

#print axioms prime_product_of_class
#print axioms rh_of_class_product_at_cutoff
#print axioms prime_product_of_layers
#print axioms rh_of_layer_product_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
