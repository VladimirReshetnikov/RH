import IPRADerivations.Analysis.Exponential.Names.Phases.ComplexPhaseVariation
import IPRADerivations.Analysis.Exponential.Names.Derivatives.GaussianNamedExponentialShiftDerivative
import IPRADerivations.Analysis.Names.Rates.Transport.GaussianNamedRateRadius
import IPRADerivations.Analysis.Names.Approximation.GaussianSampleRadius
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaEncodingRescaling

/-! A first-order estimate for the original Dirichlet phase across one ordinate mesh step. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (numerator coefficient coefficient_represents exponentF exponentData exponent_regular
  exponent_input logClock nameF data name_regular)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (logF log_regular)
open GaussianGammaEulerShift (constant_sum_cross)
open GaussianNameArithmetic (addF addData multiplyF multiplyData add_fast multiply_fast)
open GaussianNameBounds (U U_positive)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr)
open GaussianNamedDifferenceQuotientProperness (difference_proper)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedExponentialLinearRate (smallSamples)
open GaussianRationalHorner (qadd qmul qmul_canonical qadd_canonical qadd_represents canonical_unique represents_congr)
open GaussianRationalMetric (bounded qnegative_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRootAlgebra (equal_of_values re_add im_add re_neg im_neg)
open ComplexPhaseVariation (coefficient_height_bound log_sample_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Addition of signed ordinates with a common positive denominator. -/
theorem coefficient_add (u v u' v' r s D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] u+u' ≐ r) (hs : Γ ⊢[PRAAx] v+v' ≐ s) :
    Γ ⊢[PRAAx] qadd (coefficient u v D) (coefficient u' v' D) ≐ coefficient r s D := by
  let a := ComplexLogarithmRemainder.neg (numerator u v)
  let b := ComplexLogarithmRemainder.neg (numerator u' v')
  let c := ComplexLogarithmRemainder.neg (numerator r s)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add a b) c := by
    apply equal_of_values
    · simp only [a,b,c,numerator,re_add,re_neg,eval_re_code]
      simp [ZT.toZ_ofNat,Q.mk_zero]
    · rw [GaussianRootAlgebra.im_add (Γ := Γ)]
      simp only [a,b,c,numerator,im_neg,eval_im_code]
      simp only [ZT.toZ]
      rw [← natEq hr, ← natEq hs]
      simp only [IPRA.Q.mk_add, map_add]
      ring
  have sum := qadd_represents _ _ _ _ D hD
    (coefficient_represents u v D hD) (coefficient_represents u' v' D hD)
  exact canonical_unique _ _ c D (qadd_canonical _ _) (qnegative_canonical _) hD
    (represents_congr (.eqRefl _) eq (.eqRefl _) sum) (coefficient_represents r s D hD)

theorem coefficient_succ (tpos tneg D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (coefficient tpos tneg D) (coefficient one zero D) ≐ coefficient (succ tpos) tneg D :=
  coefficient_add tpos tneg one zero (succ tpos) tneg D hD (succ_eq_add_one tpos).eqSymm (add_zero tneg)

theorem step_coefficient_bound (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (coefficient one zero D) one D :=
  bound_congr (.eqRefl _) (GaussianL1.abs_ofNat one) (.eqRefl _)
    (coefficient_height_bound one zero D hD)

/-- All observations of the actual adjacent-step exponent are bounded
by the same log cap divided by the literal ordinate denominator. -/
theorem step_sample (N D B p : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (ap2 exponentF p (exponentData N one zero D)) B D ⋏
      GaussianRationalHorner.canonical (ap2 exponentF p (exponentData N one zero D)) := by
  have read := ComplexPhaseMagnitude.exponent_product (Γ := Γ) p N one zero D
  have b := bounded_product (ComplexPhase.logSample (logClock p N one zero D) N)
    (coefficient one zero D) B one one D (le_refl one) hD
    (log_sample_bounded (logClock p N one zero D) N B hN hB) (step_coefficient_bound D hD)
  exact .andI (bound_congr read.eqSymm (Common.mul_one_right B) (one_mul D) b)
    (GaussianRationalHorner.canonical_congr read (qmul_canonical _ _))

theorem step_source (N D B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] GaussianNamedExponentialLinearRate.source exponentF (exponentData N one zero D) B D := by
  refine .andI hD (.andI hBD (.andI (exponent_regular N one zero D hN) ?_))
  unfold smallSamples
  ipra_enter with [hN, hD, hB] using [GaussianCoefficientNameBounds.subst_unit, ComplexPhase.subst_exponentData, one]
  exact step_sample (Syn.shift N) (Syn.shift D) (Syn.shift B) (var 0) hN hD hB

/-- Coefficient addition distributes across the common logarithm name. -/
theorem exponent_add_of_coefficient (N u v u' v' r s D : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hsum : Γ ⊢[PRAAx] qadd (coefficient u v D) (coefficient u' v' D) ≐ coefficient r s D) :
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF
      (addData (exponentData N u v D) (exponentData N u' v' D)) (exponentData N r s D) := by
  let a := coefficient u v D
  let b := coefficient u' v' D
  have h := log_regular N hN
  have ha := constant_regular (Γ := Γ) a
  have hb := constant_regular (Γ := Γ) b
  have distribution := GaussianNameRingLaws.distributive logF constantF constantF N a b h ha hb
  have aSum := GaussianGammaAdjacentCutoff.multiply_cross logF logF (addF constantF constantF) constantF
    N N (addData a b) (qadd a b) h h (add_fast constantF constantF a b ha hb)
    (constant_regular (qadd a b)) (cross_refl logF N h) (constant_sum_cross a b)
  have moved := GaussianGammaEncodingRescaling.multiply_data_congr logF constantF (.eqRefl N) hsum
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) moved
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribution) aSum)

/-- The original sampled exponent at the next ordinate is the sum of
the original base exponent and the same literal harmonic-log step. -/
theorem exponent_succ (N tpos tneg D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF
      (addData (exponentData N tpos tneg D) (exponentData N one zero D)) (exponentData N (succ tpos) tneg D) :=
  exponent_add_of_coefficient N tpos tneg one zero (succ tpos) tneg D hN
    (coefficient_succ tpos tneg D hD)

theorem phase_radius_bound (N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (U nameF (data N u v D)) (num 8) :=
  le_congr (.eqRefl _) (by ipra_ring)
    (GaussianSampleRadius.radius_le nameF (data N u v D) (num 3)
      (ComplexPhaseMagnitude.sample_bound_three zero N u v D (.andI hN hD)))

/-- The first-order phase increment uses the original two phase names
and the actual exponent step, with a squared mesh-denominator rate. -/
theorem phase_succ_rate (N tpos tneg D B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    let z := data N tpos tneg D
    let z' := data N (succ tpos) tneg D
    let v := exponentData N one zero D
    Γ ⊢[PRAAx] independentRate (GaussianNamedDifference.nameF nameF nameF) (multiplyF nameF exponentF)
      (GaussianNamedDifference.data z' z) (multiplyData nameF exponentF z v) (num 8*(B*B)) (D*D) := by
  intro z z' v
  let f := exponentF
  let x := exponentData N tpos tneg D
  let R := ComplexPhase.radius N tpos tneg D
  let R' := ComplexPhase.radius N (succ tpos) tneg D
  let E := nameF
  let S := GaussianExponentialAddition.sumF f f
  let y := GaussianExponentialAddition.sumData R x v
  let W := multiplyF E f
  let d := multiplyData E f z v
  let DD := D*D
  let A := GaussianNamedExponentialShiftDerivative.coefficient f R x B
  have hR := U_positive (Γ := Γ) f x
  have hDD := GaussianRationalHorner.positive_product D D hD hD
  have hx := exponent_input N tpos tneg D hN
  have hx' := exponent_input N (succ tpos) tneg D hN
  have hv := step_source N D B hN hD hB hBD
  have hg := GaussianNamedExponentialLinearRate.unit_input f v B D hv
  have hvR := GaussianExponentialRadiusIndependence.input_widen f one R v hg hR
  have sumInput := GaussianExponentialReference.add_input f f R x v hx hvR
  have added := exponent_succ N tpos tneg D hN hD
  have e : Γ ⊢[PRAAx] crossEquivalent S E y z' :=
    GaussianExponentialRadiusIndependence.independent_radii_proper (addF f f) f (R+R) R'
      (addData x v) (exponentData N (succ tpos) tneg D) sumInput hx' added
  have hS : Γ ⊢[PRAAx] pointCN S y :=
    GaussianRadiusExponentialName.name_regular (addF f f) (R+R) (addData x v) sumInput
  have hz := name_regular N tpos tneg D hN
  have hz' := name_regular N (succ tpos) tneg D hN
  let F := GaussianNamedExponentialShiftDerivative.incrementF f f
  let V := GaussianNamedDifference.nameF E E
  let u := GaussianNamedExponentialShiftDerivative.incrementData R x v
  let u' := GaussianNamedDifference.data z' z
  have moved : Γ ⊢[PRAAx] crossEquivalent V F u' u :=
    cross_symm _ _ _ _ (difference_proper S E E E y z' z z hS hz' hz hz e (cross_refl E z hz))
  have target : Γ ⊢[PRAAx] pointCN W d := multiply_fast E f z v hz hg.andE₁
  have raw := GaussianNamedExponentialShiftDerivative.independent_rate f f R x v B D hR hx hv
  have cap := phase_radius_bound N tpos tneg D hN hD
  have pay : Γ ⊢[PRAAx] le (A*DD) ((num 8*(B*B))*DD) :=
    mul_le_mul_right DD (mul_le_mul_right (B*B) cap)
  have full := GaussianNamedRateRadius.weaken F W u d A DD (num 8*(B*B)) DD hDD hDD pay raw
  exact GaussianNamedRateTransport.transport F W V W u d u' d (num 8*(B*B)) DD hDD full moved (cross_refl W d target)

/-- The linear term uses the original harmonic logarithm and the exact
signed imaginary inverse mesh factor. -/
theorem step_linear_term (N tpos tneg D : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let z := data N tpos tneg D
    let c := coefficient one zero D
    let v := exponentData N one zero D
    let d := multiplyData nameF logF z N
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF exponentF) (multiplyF (multiplyF nameF logF) constantF)
      (multiplyData nameF exponentF z v) (multiplyData (multiplyF nameF logF) constantF d c) := by
  intro z c v d
  exact cross_symm _ _ _ _ (GaussianNameRingLaws.multiply_associative nameF logF constantF z N c
    (name_regular N tpos tneg D hN) (log_regular N hN) (constant_regular c))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateIncrement
