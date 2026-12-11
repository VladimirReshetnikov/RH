import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCofinalTransform
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentSolve
import IPRADerivations.Core.LogicTactics

/-! The bilateral first Gaussian moment uses the same funded spatial
quadrature as the even transform. Solve its checked residual and then
replace the even mass by the Gaussian model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCofinalOddTransform

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFastValueCut (exponent)
open GaussianFourierCofinalTransform (gridWithRatioPanels initialReference cofinal_fourier_transform_with_residual)
open GaussianFourierFrequencyRecurrence (mass moment)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierMomentSolve (first_moment_near)
open GaussianFourierPhasePoint (point point_bound)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient of the odd Gaussian is the even Gaussian model
times the original imaginary frequency and inverse Gaussian slope. -/
def oddGaussian (p k b c d Z : PTm n) : PTm n :=
  qmul (qmul (fraction d (two*c)) (point false k b)) (gaussian p k b c d Z)

/-- The actual odd bilateral quadrature at every node of the same
cofinal Fourier grid, including the original terminal frequency. -/
theorem cofinal_odd_transform_ratio (adjust : PTm n → PTm n) (B t e b₀ c d i : PTm n)
    (grow : Γ ⊢[PRAAx] le (gridWithRatioPanels id B t e b₀ c d).frequencyPanels
      (gridWithRatioPanels adjust B t e b₀ c d).frequencyPanels)
    (hi : Γ ⊢[PRAAx] le i (gridWithRatioPanels adjust B t e b₀ c d).frequencyPanels)
    (ratio : Γ ⊢[PRAAx] le e (B*b₀)) (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := gridWithRatioPanels adjust B t e b₀ c d
    let k := e*i
    let b := b₀*g.frequencyPanels
    Γ ⊢[PRAAx] distanceBounded
      (moment g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d)
      (oddGaussian g.clock k b c d (initialReference g.cutoff c d)) (d+(d*B)*num 3) ((two*c)*unit t) := by
  intro g k b
  let F := g.frequencyPanels
  let F₀ := (gridWithRatioPanels id B t e b₀ c d).frequencyPanels
  let s := g.residual
  let E := two*c
  let S := fraction d E
  let w := point false k b
  let V := mass g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d
  let X := moment g.clock g.phaseRadius k b one g.width g.spatialDenominator g.spatialPanels c d
  let G := gaussian g.clock k b c d (initialReference g.cutoff c d)
  have hF₀ : Γ ⊢[PRAAx] le one F₀ := by
    dsimp only [F₀, gridWithRatioPanels, id]
    ipra_le!
  have hF : Γ ⊢[PRAAx] le one F := le_trans hF₀ grow
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hb₀ hF
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ Common.one_le_two hc
  have hU := unit_positive (Γ := Γ) t
  have hs := unit_positive (Γ := Γ) s
  ipra_rcases (cofinal_fourier_transform_with_residual adjust B t e b₀ c d i grow hi ratio he hb₀ hc hd) as ⟨even, residual⟩
  have algebra := first_moment_near k b c d V X one (unit s) hc hd hs residual
  have late : Γ ⊢[PRAAx] le t s := by
    change Γ ⊢[PRAAx] le t (exponent (num 3*B*d) t)
    exact le_add_right _ _
  have first := distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right d) (.eqRefl _)
    (distance_radius_mono_den (positive_product _ _ hE hU) (mul_le_mul_left E (dyadic_monotone t s late)) algebra)
  have scaled : Γ ⊢[PRAAx] bounded S d E :=
    bound_congr (fraction_is_radius_point d E hE).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded d E hE)
  have ip : Γ ⊢[PRAAx] le k (B*b) := le_trans (mul_le_mul_left e hi)
    (le_congr (.eqRefl _) (mul_assoc B b₀ F) (mul_le_mul_right F ratio))
  have imaginary := point_bound false k b B one hb (le_refl one) (le_congr (one_mul k).eqSymm (.eqRefl _) ip)
  have strength := bounded_product_one_right hE scaled imaginary
  have second := distance_mul_left hE hU strength even
  exact distance_triangle_same X (qmul (qmul S w) V) (qmul (qmul S w) G) d ((d*B)*num 3) (E*unit t)
    (positive_product _ _ hE hU) first second

#print axioms cofinal_odd_transform_ratio

end LeanProofs.IPRA.Analysis.GaussianFourierCofinalOddTransform
