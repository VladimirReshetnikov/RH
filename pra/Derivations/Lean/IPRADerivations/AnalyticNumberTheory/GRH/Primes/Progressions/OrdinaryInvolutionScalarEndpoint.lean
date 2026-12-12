import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIntegerEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarRange

/-! Ordinary RH from two scalar estimates in iPRA. The required
inequality is the eleven-unit comparison at the doubled order.
It suffices to derive it on each finite interval. A uniform proof
under the cofinal guard also supplies those two intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff unitContext)
open ScalarElevenCofinal (scalarAtCutoff11)

def ordinary (y : PTm 1) := Path.chosen cutoff y (Path.tailIndex cutoff y)

structure ScalarRange (y : PTm 1) where
  M : PTm 1
  positive :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx] le one M
  bound : unitContext ⊢[PRAAx] (ordinary y).scalarRange cutoff y M

theorem ScalarRange.integers {y : PTm 1} (a : ScalarRange y) :
    unitContext ⊢[PRAAx] integerRange y (Path.tailIndex cutoff y) :=
  (ordinary y).integers_of_scalar cutoff y a.M (le_add_left _ _) a.positive a.bound

theorem rh_of_scalar_ranges (a : ScalarRange cutoff) (b : ScalarRange (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_integer_ranges (Path.tailIndex cutoff cutoff) (Path.tailIndex cutoff (two*cutoff))
    a.integers b.integers

def scalarEstimate (y M : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  [r.cofinalGuard r.tailOrder] ⊢[PRAAx] le one M ⋏
    scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) M

def ScalarRange.of_guard (y M : PTm 1) (h : scalarEstimate y M) : ScalarRange y :=
  ⟨M,h.andE₁,(ordinary y).range_of_guarded cutoff y M (le_add_left _ _) h.andE₂⟩

theorem rh_of_scalar11 (M P : PTm 1)
    (first : scalarEstimate cutoff M) (second : scalarEstimate (two*cutoff) P) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_ranges (ScalarRange.of_guard cutoff M first) (ScalarRange.of_guard (two*cutoff) P second)

#print axioms rh_of_scalar_ranges
#print axioms rh_of_scalar11

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
