import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDensity

/-!
# The dyadic density sample is a nonnegative canonical fraction without any near bound

Notation of `PrimeRemainderPositiveLaplaceDensity`: the sample is

  `densityPoint a b j w D P N Q = radiusPoint (a·gap a b j w D P N Q) (b·D·Q)`,

a fraction of two natural numbers, whose numerator contains the truncated difference
`gap = (Q·barrier + D·N) ∸ D·P`.

`PrimeRemainderPositiveLaplaceDensity.density_readback` has four conclusions. The first, the identity
`Q·barrier + D·N = D·P + gap` (the truncated difference is the signed difference), is the only one
that reads the power budget, hence the only one for which `dyadic_density_from_near` needs the near
bound. The other three (`positive z`, `canonical z`, `represents z …`) are proved there from the
positivity of the denominator `b·D·Q` alone. This module states them separately.

## Results (arbitrary terms, arbitrary context)

* `density_point_positive`: `positive z ⋏ canonical z ⋏ represents z (a·gap) (b·D·Q)` from
  `1 ≤ b`, `1 ≤ D`, `1 ≤ Q`; the numerators `P`, `N`, the order `j` and the exponent `w` are
  arbitrary;
* `fractional_den_positive`: `1 ≤ fractionalDen data a x` from `1 ≤ a` and `1 ≤ q(x)`;
* `dyadic_density_positive`: the sample of `dyadic_density_from_near` (`b = 2^v`,
  `Q = fractionalDen data a x`) is nonnegative and canonical from `2^v ≤ a`, `1 ≤ q(x)`, `1 ≤ D`.
  Relative to `dyadic_density_from_near` the hypotheses `hp` (`v ≤ p`), `mesh`, the cutoff bound and
  the near bound are not used, and `P`, `N`, `w` are arbitrary.

Not proved here: nothing about the VALUE of the sample. Without the near bound `gap` may be the
truncation `0` of a negative difference, so the sample is then not the signed barrier-minus-remainder
density; only its sign and canonical form are stated.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeDensityPoint

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radius_represents)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product represents)
open PrimeRemainderFractionalCenteredBound (fractionalDen)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderPositiveLaplaceDensity (gap densityPoint)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The density sample is a nonnegative canonical fraction** as soon as its denominator `b·D·Q` is
positive. No relation between `P`, `N` and the barrier is read. -/
theorem density_point_positive (a b j w D P N Q : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] positive (densityPoint a b j w D P N Q) ⋏ canonical (densityPoint a b j w D P N Q) ⋏
      represents (densityPoint a b j w D P N Q) (radiusNumerator (a*gap a b j w D P N Q)) (b*D*Q) :=
  have den := positive_product _ _ (positive_product _ _ hb hD) hQ
  .andI (actual_positive_fraction _ _ den) (.andI (ofGaussian_canonical _ _ den) (radius_represents _ _ den))

/-- The fractional denominator `φ(q)·a·cutoff!·horizon!` is positive. -/
theorem fractional_den_positive (data : SmoothingData) (a x : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x)) :
    Γ ⊢[PRAAx] le one (fractionalDen data a x) :=
  positive_product _ _ (positive_product _ _
    (positive_product _ _ (totient_positive _ hq) ha) (GammaEulerMesh.factorial_positive _))
    (GammaEulerMesh.factorial_positive _)

/-- **The dyadic sample of `dyadic_density_from_near` is nonnegative and canonical without the near
bound**: only `2^v ≤ a`, `1 ≤ q(x)` and `1 ≤ D` are read. -/
theorem dyadic_density_positive (data : SmoothingData) (a v j w x D P N : PTm n)
    (ha : Γ ⊢[PRAAx] le (unit v) a) (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x))
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] positive (densityPoint a (unit v) j w D P N (fractionalDen data a x)) ⋏
      canonical (densityPoint a (unit v) j w D P N (fractionalDen data a x)) :=
  have h := density_point_positive a (unit v) j w D P N (fractionalDen data a x) (unit_positive v) hD
    (fractional_den_positive data a x (le_trans (unit_positive v) ha) hq)
  .andI h.andE₁ h.andE₂.andE₁

#print axioms density_point_positive
#print axioms fractional_den_positive
#print axioms dyadic_density_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeDensityPoint
