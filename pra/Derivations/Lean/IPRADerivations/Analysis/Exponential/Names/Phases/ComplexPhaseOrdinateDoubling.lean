import IPRADerivations.Analysis.Exponential.Names.Phases.ComplexPhaseOrdinateIncrement

/-! The exponential at twice a signed ordinate is the square of the
original phase. Both sides may be sampled at the same precision, with
error at most 19/2^p independent of the Dirichlet index and ordinate. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateDoubling

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (coefficient exponentF exponentData exponent_input radius sample data nameF name_regular)
open ComplexPhaseOrdinateIncrement (coefficient_add exponent_add_of_coefficient phase_radius_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (addF addData multiplyF multiplyData)
open GaussianNameBounds (U_positive)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_at)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_radius_mono_same distance_symmetric
  distance_triangle_same distance_two_errors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_double (u v D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (coefficient u v D) (coefficient u v D) ≐ coefficient (two*u) (two*v) D :=
  coefficient_add u v u v (two*u) (two*v) D hD (by ipra_ring) (by ipra_ring)

theorem exponent_double (N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    let x := exponentData N u v D
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF (addData x x) (exponentData N (two*u) (two*v) D) :=
  exponent_add_of_coefficient N u v u v (two*u) (two*v) D hN (coefficient_double u v D hD)

theorem phase_double (N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    let z := data N u v D
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) nameF (multiplyData nameF nameF z z) (data N (two*u) (two*v) D) := by
  intro z
  let f := exponentF
  let x := exponentData N u v D
  let R := radius N u v D
  let R' := radius N (two*u) (two*v) D
  have hx := exponent_input N u v D hN
  have hx' := exponent_input N (two*u) (two*v) D hN
  have sum := GaussianExponentialReference.add_input f f R x x hx hx
  have compared := GaussianExponentialRadiusIndependence.independent_radii_proper (addF f f) f (R+R) R'
    (addData x x) (exponentData N (two*u) (two*v) D) sum hx' (exponent_double N u v D hN hD)
  exact cross_trans _ _ _ _ _ _ (GaussianExponentialAddition.exponential_add_cross f f R x x (U_positive _ _) hx hx) compared

/-- The two phase clocks are independent above the requested bit s. -/
theorem sample_double_at (s p p₂ N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le s p) (hp₂ : Γ ⊢[PRAAx] le s p₂) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample p N u v D) (sample p N u v D))
      (sample p₂ N (two*u) (two*v) D) (num 19) (unit s) := by
  let z := data N u v D
  let C := GaussianNameArithmetic.multiplyModulus nameF nameF z z+one
  have h := name_regular N u v D hN
  have raw := GaussianNameRingLaws.multiply_sample_error nameF nameF z z p h h
  have cross := distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive p₂) (unit_positive s)
    (GaussianExponentialReference.unit_monotone hp) (GaussianExponentialReference.unit_monotone hp₂)
    (cross_at _ _ _ _ p p₂ (phase_double N u v D hN hD))
  have e := distance_radius_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hp) raw
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive s) (distance_symmetric _ _ _ _ (unit_positive s) e) cross
  have cap := phase_radius_bound N u v D hN hD
  have sum : Γ ⊢[PRAAx] le (C+two) (num 19) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (add_le_add₂ (add_le_add₂ cap cap) (le_refl one)) (le_refl two))
  exact distance_radius_mono_same (unit_positive s) sum both

/-- At the caller's original precision, with no change in clock. -/
theorem sample_double (p N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample p N u v D) (sample p N u v D))
      (sample p N (two*u) (two*v) D) (num 19) (unit p) :=
  sample_double_at p p p N u v D hN hD (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateDoubling
