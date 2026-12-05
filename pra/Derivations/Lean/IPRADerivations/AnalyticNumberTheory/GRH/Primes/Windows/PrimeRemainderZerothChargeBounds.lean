import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothGeometricCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMoment

/-! Quantitative finite normalization of the original center mass
and harmonic pole charge, using the exact terminal corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothChargeBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radius_multiply radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianRationalTravelScaling (diagonal_point)
open PrimeRemainderZerothGeometricCharges
  (constant_boundary constantNumerator linear_boundary linearNumerator massDenominator)
open PrimeRemainderZerothTerminal (geometric_terminal_power)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantMass (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  radiusPoint (constantNumerator grid horizon x) (massDenominator grid horizon x)

def linearMass (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  radiusPoint (linearNumerator grid horizon x) (massDenominator grid horizon x)

private theorem normalized_boundary_distance (A B W D R U : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (e : Γ ⊢[PRAAx] A+W ≐ B) (pay : Γ ⊢[PRAAx] le (W*U) (R*D)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint A D) (radiusPoint B D) R U := by
  have norm := bounded_radius_mono _ _ _ _ _ hD hU pay (radius_bounded W D hD)
  have form : Γ ⊢[PRAAx] radiusPoint B D ≐ qadd (radiusPoint A D) (radiusPoint W D) :=
    (radius_congr e.eqSymm (.eqRefl _)).eqTrans (radius_add_same A W D hD).eqSymm
  have diff : Γ ⊢[PRAAx] qsub (radiusPoint B D) (radiusPoint A D) ≐ radiusPoint W D :=
    (qsub_congr form (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))
  exact distance_symmetric _ _ _ _ hU (bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) norm)

/-- The normalized literal constant and linear moments have their
dyadic terminal radii at the original geometric horizon. -/
theorem mass_errors (grid : Grid) (horizon : PTm 1) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*r) (scalarAt horizon x)) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    Γ ⊢[PRAAx] distanceBounded (constantMass grid horizon x) qone one (unit r) ⋏
      distanceBounded (linearMass grid horizon x) (radiusPoint S one) (H+S) (unit r) := by
  intro S H
  let A := succ S
  let D := massDenominator grid horizon x
  let W := num 9*pw S H
  let T := A*W
  let U := unit r
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ S
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le hA _)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have den : Γ ⊢[PRAAx] (A*num 9)*pw A H ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] (A*num 9)*pw A H ≐ num 9*(pw A H*A)).eqTrans
      (congrMul (.eqRefl _) (pw_succ A H).eqSymm)
  have tail : Γ ⊢[PRAAx] le (T*U) D :=
    le_congr (by dsimp only [T,W]; ipra_ring) den
      (mul_le_mul_left (A*num 9) (geometric_terminal_power grid horizon r x hS hH))
  have c := normalized_boundary_distance _ D T D one U hD hU (constant_boundary grid horizon x)
    (le_congr (.eqRefl _) (one_mul D).eqSymm tail)
  have l := normalized_boundary_distance _ (S*D) (A*(H+S)*W) D (H+S) U hD hU (linear_boundary grid horizon x)
    (le_congr (by dsimp only [T]; ipra_ring) (.eqRefl _) (mul_le_mul_left (H+S) tail))
  have read : Γ ⊢[PRAAx] radiusPoint (S*D) D ≐ radiusPoint S one :=
    (radius_congr (.eqRefl _) (one_mul D).eqSymm).eqTrans (radius_rescale S one D (le_refl _) hD)
  exact .andI (distance_congr (.eqRefl _) (diagonal_point D hD) (.eqRefl _) (.eqRefl _) c)
    (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) l)

/-- The literal finite harmonic slope, multiplied by the grid scale,
differs from the cubic inverse rate by at most the one-mesh correction. -/
theorem harmonic_slope_payment (a S M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*succ S) L) :
    let E := pw a (num 3)
    let F := fact L
    let Z := harmonicSlope a S M L
    Γ ⊢[PRAAx] bounded (radiusPoint Z F) E S ⋏
      distanceBounded (radiusPoint (S*Z) F) (radiusPoint E one) E (succ S) := by
  intro E F Z
  let D := monus (E*F) (S*Z)
  let A := succ S
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ S
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have obs := harmonic_slope_bounds (Γ := Γ) a S M L hM hL
  have slope : Γ ⊢[PRAAx] bounded (radiusPoint Z F) E S :=
    bounded_radius_mono _ _ _ _ _ hF hS (le_congr (mul_comm _ _) (.eqRefl _) obs.andE₂) (radius_bounded Z F hF)
  have split : Γ ⊢[PRAAx] S*Z+D ≐ E*F := (eq_add_of_le obs.andE₂).eqSymm
  have lifted : Γ ⊢[PRAAx] le (S*(E*F)) (A*(S*Z)) :=
    le_congr (.eqRefl _) (by dsimp only [A,Z]; ipra_ring) (mul_le_mul_left S obs.andE₁)
  have size : Γ ⊢[PRAAx] le ((D*A)+A*(S*Z)) (E*F+A*(S*Z)) := by
    have low := add_le_add_left (E*F) lifted
    have left : Γ ⊢[PRAAx] E*F+S*(E*F) ≐ D*A+A*(S*Z) :=
      (by dsimp only [A]; ipra_ring : Γ ⊢[PRAAx] E*F+S*(E*F) ≐ A*(E*F)).eqTrans
        ((congrMul (.eqRefl A) split.eqSymm).eqTrans (by ipra_ring))
    exact le_congr left (.eqRefl _) low
  have payment : Γ ⊢[PRAAx] le (D*A) (E*F) := le_of_add_le_add_right size
  have close := normalized_boundary_distance (S*Z) (E*F) D F E A hF hA split payment
  have read : Γ ⊢[PRAAx] radiusPoint (E*F) F ≐ radiusPoint E one :=
    (radius_congr (.eqRefl _) (one_mul F).eqSymm).eqTrans (radius_rescale E one F (le_refl _) hF)
  exact .andI slope (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) close)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothChargeBounds
