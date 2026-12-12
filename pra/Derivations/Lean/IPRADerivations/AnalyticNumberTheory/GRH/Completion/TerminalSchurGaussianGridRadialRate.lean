import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridRadialReference

/-! The actual quadrature has one observation clock per axis. Its
unweighted product agrees with the radial Gaussian, with a finite
precision allowance depending only on the dimension and paid clock. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameRingLaws (three)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_at cross_symm point_at)
open GaussianNamedFiniteProduct (sample rowBoundsAt rowDistance amplification)
open GaussianNamedFiniteProductFamily (rowF radius)
open GaussianNamedFiniteProductName (clock clock_later)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors distance_triangle_same)
open GaussianRationalReciprocal (bound_congr)
open TerminalSchurGaussianGridRadialProduct (axisF)
open TerminalSchurGaussianGridRadialRows (decaySample clock_floor)
open TerminalSchurGaussianSignedNodes (step left numerator denominator axisSquare axisSquareBody)
open TerminalSchurGaussianRadialFactor (axisDataBody coordinateProductF coordinateProductData)
open TerminalSchurGaussianGridRadialReference

variable {n : ℕ} {Γ : List (Fm PTm n)}

def error (D : PTm n) := two*(amplification three D+one)

/-- The original signed word product tracks the native radial Gaussian
at independent clocks. The bound is uniform over all words. -/
theorem unweighted (p q r k D E c d z : PTm n)
    (ha : Γ ⊢[PRAAx] le one (left z)) (hM : Γ ⊢[PRAAx] le one (step z))
    (hE : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le k p) (hq : Γ ⊢[PRAAx] le k q) (hr : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] distanceBounded (sample axisF p D (TerminalSchurGaussianGridRadialProduct.data E c d z))
      (ap2 decayF r (radialData D E c d z)) (error D) (unit k) := by
  let x := TerminalSchurGaussianGridRadialProduct.data E c d z
  let y := refData E c d z
  let F := GaussianNamedFiniteProductName.nameF refF
  let Y := GaussianNamedFiniteProductFamily.productData decayF (axisDataBody scaledAxisBody) D y
  let L := radius decayF (axisDataBody scaledAxisBody) D y
  let t := clock D L one q
  have ht := le_trans hq (clock_later (Γ := Γ) D L one q)
  have rows := rows_distance p t k D E c d z hp ht
  have first := GaussianNamedFiniteProduct.sample_distance axisF refF p t D three two (unit k) x y (unit_positive k)
    (raw_bounds D E c d z p ha hM hE hc hd) (ref_bounds D E c d z t ha hM hE hc hd) rows
  have eq : Γ ⊢[PRAAx] ap2 F q Y ≐ sample refF t D y :=
    GaussianNamedFiniteProductName.name_at refF q D L one y
  have native := cross_at F decayF Y (radialData D E c d z) q r
    (cross_symm _ _ _ _ (radial_cross D E c d z hE hd hM))
  have last := distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive r) (unit_positive k)
    (GaussianExponentialReference.unit_monotone hq) (GaussianExponentialReference.unit_monotone hr) native
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold error; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive k) first
      (distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) last))

#print axioms unweighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialRate
