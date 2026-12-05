import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseOrdinateIncrement

/-! The exponential at twice a signed ordinate is the square of the
original phase. Both sides may be sampled at the same precision, with
error at most 19/2^p independent of the Dirichlet index and ordinate. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateDoubling

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (numerator coefficient coefficient_represents exponentF exponentData exponent_regular exponent_input
  radius sample data nameF name_regular)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (logF log_regular)
open GaussianGammaEulerShift (constant_sum_cross)
open GaussianNameArithmetic (addF addData multiplyF multiplyData add_fast)
open GaussianNameBounds (U U_positive)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr cross_at)
open GaussianRationalHorner (qadd qmul qadd_canonical qadd_represents canonical_unique represents_congr)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same distance_two_errors)
open GaussianRootAlgebra (equal_of_values re_add im_add re_neg im_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_double (u v D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (coefficient u v D) (coefficient u v D) ≐ coefficient (two*u) (two*v) D := by
  let a := ComplexLogarithmRemainder.neg (numerator u v)
  let c := ComplexLogarithmRemainder.neg (numerator (two*u) (two*v))
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add a a) c := by
    apply equal_of_values
    · simp only [a,c,numerator,re_add,re_neg,eval_re_code]
      simp [ZT.toZ_ofNat,Q.mk_zero]
    · rw [GaussianRootAlgebra.im_add (Γ := Γ)]
      simp only [a,c,numerator,im_neg,eval_im_code]
      simp [ZT.toZ]; ring
  have row := coefficient_represents u v D hD
  exact canonical_unique _ _ c D (qadd_canonical _ _) (qnegative_canonical _) hD
    (represents_congr (.eqRefl _) eq (.eqRefl _) (qadd_represents _ _ _ _ D hD row row))
    (coefficient_represents (two*u) (two*v) D hD)

theorem exponent_double (N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    let x := exponentData N u v D
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF (addData x x) (exponentData N (two*u) (two*v) D) := by
  intro x
  let a := coefficient u v D
  let c := coefficient (two*u) (two*v) D
  let y := multiplyData logF constantF N (qadd a a)
  have h := log_regular N hN
  have ha := constant_regular (Γ := Γ) a
  have distrib := GaussianNameRingLaws.distributive logF constantF constantF N a a h ha ha
  have aSum := GaussianGammaAdjacentCutoff.multiply_cross logF logF (addF constantF constantF) constantF
    N N (addData a a) (qadd a a) h h (add_fast constantF constantF a a ha ha)
    (constant_regular (qadd a a)) (cross_refl logF N h) (constant_sum_cross a a)
  have moved : Γ ⊢[PRAAx] y ≐ exponentData N (two*u) (two*v) D := by
    change Γ ⊢[PRAAx] y ≐ multiplyData logF constantF N c
    ipra_congr (multiplyData logF constantF (var 0) (var 1) : PTm 2) with [.eqRefl N,coefficient_double u v D hD]
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) moved
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distrib) aSum)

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
  have e := distance_radius_mono _ _ _ _ C (unit s) (unit_positive p) (unit_positive s)
    (mul_le_mul_left C (GaussianExponentialReference.unit_monotone hp)) raw
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive s) (distance_symmetric _ _ _ _ (unit_positive s) e) cross
  have atZero := ComplexPhaseMagnitude.sample_bound_three zero N u v D (.andI hN hD)
  have cap : Γ ⊢[PRAAx] le (U nameF z) (num 8) := le_congr (.eqRefl _) (by ipra_ring)
    (GaussianNamedExponentialTaylorTransport.radius_from_sample nameF z (num 3) atZero)
  have sum : Γ ⊢[PRAAx] le (C+two) (num 19) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (add_le_add₂ (add_le_add₂ cap cap) (le_refl one)) (le_refl two))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive s) (mul_le_mul_right _ sum) both

/-- At the caller's original precision, with no change in clock. -/
theorem sample_double (p N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample p N u v D) (sample p N u v D))
      (sample p N (two*u) (two*v) D) (num 19) (unit p) :=
  sample_double_at p p p N u v D hN hD (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateDoubling
