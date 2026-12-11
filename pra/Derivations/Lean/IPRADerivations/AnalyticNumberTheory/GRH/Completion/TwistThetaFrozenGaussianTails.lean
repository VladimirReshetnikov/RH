import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianFourierPrefixTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianIntegerSeam
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenGaussianMass

/-! Bounds for the literal Gaussian tails whose constants depend
only on the physical time range. The prefix can be chosen before
freezing the square root of π. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianTails

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierPeriodization (period)
open GaussianFourierPeriodizationTail (periodization_tail)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (norm_from_distance)
open TwistThetaFejerCesaro (bilateral)
open TwistThetaFrozenGaussianMass (numerator denominator mass_at_frozen_scale)
open TwistThetaGaussianFourierPrefixTail (bilateral_tail)
open TwistThetaGaussianIntegerSeam (seam_distance)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem parameters_positive (h U V : PTm n) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] le one (a*a) ⋏ le one (b*b) := by
  intro a b
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hα := le_trans hβ (root_range (Γ := Γ) h).andE₁
  have ha : Γ ⊢[PRAAx] le one a := positive_product _ _ hα hU
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hβ hV
  exact .andI (positive_product _ _ ha ha) (positive_product _ _ hb hb)

theorem spatial_parameter_ratio (h U V L : PTm n) (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] le (b*b) ((L*L)*(a*a)) := by
  intro a b
  have roots := (root_range (Γ := Γ) h).andE₁
  have ratio : Γ ⊢[PRAAx] le b (L*a) := by
    dsimp only [a, b, numerator, denominator]
    ipra_le 𝔞 (rootDenominator h)*sl range+𝔞 L*𝔞 U*sl roots
  exact le_congr (.eqRefl _) (by ipra_ring) (sq_le_sq ratio)

theorem reciprocal_parameter_ratio (h U V : PTm n) (ordered : Γ ⊢[PRAAx] le U V) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] le (a*a) (num 4*(b*b)) := by
  intro a b
  have roots := (root_range (Γ := Γ) h).andE₂
  have ratio : Γ ⊢[PRAAx] le a (two*b) := by
    dsimp only [a, b, numerator, denominator]
    ipra_le 2*𝔞 (rootDenominator h)*sl ordered+𝔞 U*sl roots
  exact le_congr (.eqRefl _) (by ipra_ring) (sq_le_sq ratio)

def massCap (L : PTm n) : PTm n := num 3*L+num 6

/-- A numerical bound for the Gaussian integral sample that uses
only the physical time range, regardless of the frozen clock. -/
theorem frozen_mass_bound (p h U V x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] bounded (initialReference p (a*a) (b*b)) (massCap L) one := by
  intro a b
  let P := unit p
  let H := unit h
  let E := L*(P+H)+num 6*H
  have hP : Γ ⊢[PRAAx] le one P := unit_positive _
  have hH : Γ ⊢[PRAAx] le one H := unit_positive _
  have hD := positive_product _ _ hP hH
  have near := mass_at_frozen_scale p h U V x L hU hV range
  have cap := fraction_bound V U L hU range
  have norm := norm_from_distance _ _ E (P*H) L one hD (le_refl _) near cap
  have room : Γ ⊢[PRAAx] le ((E*one+L*(P*H))*one) (massCap L*((P*H)*one)) := by
    dsimp only [E, massCap]
    ipra_le 𝔞 L*𝔞 P*sl hH+(𝔞 L+6)*𝔞 H*sl hP
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (le_refl _)) (le_refl _) room norm

/-- Shorten the literal spatial period to an integer bilateral prefix.
The tail and the endpoint cost at most 18L²/N. -/
theorem spatial_tail (p h U V R N K L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    let c := a*a
    let d := b*b
    (Γ ⊢[PRAAx] le (two*c*((succ N+K)*(succ N+K))) (unit p)) →
    (Γ ⊢[PRAAx] distanceBounded (period p c d R (succ N+K) zero)
      (bilateral TwistThetaGaussianIntegerSeam.body N (TwistThetaGaussianIntegerSeam.data p c d))
      (num 18*(L*L)) N) := by
  intro a b c d hour
  let J := succ N
  have hg := parameters_positive h U V hU hV
  have hc : Γ ⊢[PRAAx] le one c := hg.andE₁
  have hd : Γ ⊢[PRAAx] le one d := hg.andE₂
  have ratio : Γ ⊢[PRAAx] le d ((L*L)*c) := spatial_parameter_ratio h U V L range
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have hour' : Γ ⊢[PRAAx] le (two*c*(J*J)) (unit p) :=
    le_trans (mul_le_mul_left (two*c) (sq_le_sq (le_add_right J K))) hour
  have outer := periodization_tail p c d R zero J K hR hc hd hJ (zero_le _) hour
  have endpt := seam_distance p c d R N hR hc hd hour'
  have cost₁ : Γ ⊢[PRAAx] le (num 16*d*N) ((num 16*(L*L))*(c*J)) := by
    have room : Γ ⊢[PRAAx] le N J := le_succ_self _
    ipra_le 16*(𝔞 L)^2*𝔞 c*sl room+16*𝔞 N*sl ratio
  have cost₂ : Γ ⊢[PRAAx] le (two*d*N) ((two*(L*L))*(c*(J*J))) := by
    have room : Γ ⊢[PRAAx] le N (J*J) :=
      le_trans (le_succ_self _) (le_congr (Common.mul_one_right J) (.eqRefl _) (mul_le_mul_left J hJ))
    ipra_le 2*(𝔞 L)^2*𝔞 c*sl room+2*𝔞 N*sl ratio
  have first := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hc hJ) hN cost₁ outer
  have second := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hc (positive_product _ _ hJ hJ)) hN cost₂ endpt
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hN first second)

/-- Shorten the Gaussian Fourier model with a bound uniform in both
the square snapshot and the independent mass sample. -/
theorem reciprocal_tail (p r h U V e b₀ N K J x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le one b₀) (he : Γ ⊢[PRAAx] le b₀ e)
    (hN : Γ ⊢[PRAAx] le one N) (within : Γ ⊢[PRAAx] le (N+K) J)
    (lower : Γ ⊢[PRAAx] le U V) (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    let c := a*a
    let d := b*b
    let z := initialReference r c d
    let data := TwistThetaPeriodizedCofinalModels.data p e b₀ c d z
    (Γ ⊢[PRAAx] le (two*d*(J*J)) (unit p)) →
    (Γ ⊢[PRAAx] distanceBounded
      (bilateral TwistThetaPeriodizedCofinalModels.body (N+K) data)
      (bilateral TwistThetaPeriodizedCofinalModels.body N data)
      (num 64*massCap L) N) := by
  intro a b c d z data hour
  have hg := parameters_positive h U V hU hV
  have hc : Γ ⊢[PRAAx] le one c := hg.andE₁
  have hd : Γ ⊢[PRAAx] le one d := hg.andE₂
  have amplitude := frozen_mass_bound r h U V x L hU hV range
  have ratio : Γ ⊢[PRAAx] le c (num 4*d) := reciprocal_parameter_ratio h U V lower
  have raw := bilateral_tail p e b₀ c d z (massCap L) N K J hb he hc hd hN within hour amplitude
  have cost : Γ ⊢[PRAAx] le (num 16*c*massCap L*N) (num 64*massCap L*(d*N)) := by
    ipra_le 16*𝔞 (massCap L)*𝔞 N*sl ratio
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hd hN) hN cost raw

#print axioms frozen_mass_bound
#print axioms spatial_tail
#print axioms reciprocal_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianTails
