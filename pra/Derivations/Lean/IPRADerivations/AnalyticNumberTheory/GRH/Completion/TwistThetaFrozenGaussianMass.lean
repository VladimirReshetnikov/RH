import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierSquareMass
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCofinalTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSqrtPiSnapshot

/-! Bind the actual Gaussian integral reference to the literal
reciprocal physical scale, using the independently frozen √π value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianEvenMomentWholeLine (doubledF doubledData)
open GaussianFastValueCut (exponent)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierSquareMass (scaledF scaledData whole_mass_at_square)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaHalfSqrtValues (sqrtF sqrt_regular)
open GaussianNameArithmetic (add_at multiply_at addRaw multiplyRaw multiplyModulus recode_congr sum_distance)
open GaussianNameEquivalence (cross_diagonal_at point_at point_at_later)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_triangle_scaled_left scaled_distance_at_earlier_precisions)
open GaussianRationalHorner (positive_product qadd qadd_canonical qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_readback root_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def numerator (h U : PTm n) : PTm n := rootNumerator h*U
def denominator (h V : PTm n) : PTm n := rootDenominator h*V

private theorem initial_observation (p c d : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] distanceBounded (initialReference p c d) (ap2 doubledF p (doubledData zero c d))
      (num 4) (unit p) := by
  let F := GaussianEvenMomentIntegral.nameF
  let x := GaussianEvenMomentIntegral.data zero c d
  let r := exponent two p
  let A := ap2 F r x
  let B := ap2 F p x
  have hU := unit_positive (Γ := Γ) p
  have later : Γ ⊢[PRAAx] le p r := le_add_right _ _
  have near := point_at_later F x p r (GaussianEvenMomentIntegral.name_regular zero c d hc hd) later
  have read : Γ ⊢[PRAAx] ap2 doubledF p (doubledData zero c d) ≐ qadd A A :=
    (add_at F F x x p).eqTrans (GaussianExponentialReference.recode_fixed _ (qadd_canonical A A))
  have twice : Γ ⊢[PRAAx] distanceBounded (ap2 doubledF p (doubledData zero c d))
      (initialReference p c d) (num 4) (unit p) := distance_congr read.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (sum_distance A B A B two two (unit p) hU near near)
  exact distance_symmetric _ _ _ _ hU twice

private theorem ratio_readback (h U V : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] qmul (fraction (denominator h V) (numerator h U))
      (fraction (rootNumerator h) (rootDenominator h)) ≐ fraction V U := by
  let A := rootNumerator h
  let B := rootDenominator h
  have hB := unit_positive (Γ := Γ) (GaussianGammaHalfSqrtPi.rootClock h)
  have hA := le_trans hB (root_range (Γ := Γ) h).andE₁
  have hC := positive_product (Γ := Γ) A B hA hB
  have hD := positive_product (Γ := Γ) A U hA hU
  have product := GaussianEulerDampedTimeRate.fraction_product (denominator h V) (numerator h U) A B hD hB
  have read : Γ ⊢[PRAAx] fraction (denominator h V*A) (numerator h U*B) ≐ fraction ((A*B)*V) ((A*B)*U) := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2)
      with [by unfold denominator A B; ipra_ring, by unfold numerator A B; ipra_ring]
  exact product.eqTrans (read.eqTrans (GaussianCompactRiemannSplit.fraction_cancel (A*B) V U hC hU))

/-- At a frozen √π clock, the original Gaussian integral differs from
the literal physical inverse scale only by explicit dyadic allowances. -/
theorem mass_at_frozen_scale (p h U V x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded (initialReference p (a*a) (b*b)) (fraction V U)
      (L*(unit p+unit h)+num 6*unit h) (unit p*unit h) := by
  intro a b
  let P := unit p
  let H := unit h
  let R := fraction b a
  let c := a*a
  let d := b*b
  let j := exponent (multiplyModulus constantF sqrtF R x) p
  have hP := unit_positive (Γ := Γ) p
  have hH := unit_positive (Γ := Γ) h
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hβα := (root_range (Γ := Γ) h).andE₁
  have ha : Γ ⊢[PRAAx] le one a := positive_product _ _ (le_trans hβ hβα) hU
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hβ hV
  have hc : Γ ⊢[PRAAx] le one c := positive_product _ _ ha ha
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ hb hb
  have ratio : Γ ⊢[PRAAx] le b (L*a) := by
    change Γ ⊢[PRAAx] le (rootDenominator h*V) (L*(rootNumerator h*U))
    ipra_le 𝔞 (rootDenominator h)*sl range+𝔞 L*𝔞 U*sl hβα
  have cap := fraction_bound b a L ha ratio
  have first := initial_observation p c d hc hd
  have second := cross_diagonal_at p (whole_mass_at_square a b x ha hb)
  have early : Γ ⊢[PRAAx] distanceBounded (initialReference p c d)
      (ap2 scaledF p (scaledData a b x)) (num 6) P := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hP first second)
  have read : Γ ⊢[PRAAx] ap2 scaledF p (scaledData a b x) ≐ qmul R (ap2 sqrtF j x) :=
    (multiply_at constantF sqrtF R x p).eqTrans
      ((recode_congr (qmul_congr (constant_at j R) (.eqRefl _))).eqTrans
        (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))
  have sample := distance_mul_left_one (positive_product _ _ (unit_positive j) hH) cap
    (point_at sqrtF x j h (sqrt_regular x))
  have later : Γ ⊢[PRAAx] le p j := le_add_right _ _
  have reduced := scaled_distance_at_earlier_precisions p h j h L later (le_refl _) sample
  have exactRatio : Γ ⊢[PRAAx] qmul R (ap2 sqrtF h x) ≐ fraction V U :=
    (qmul_congr (.eqRefl R) (root_readback h x)).eqTrans (ratio_readback h U V hU)
  have final := distance_congr read.eqSymm exactRatio (.eqRefl _) (mul_comm P H) reduced
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [P, H]; ipra_ring) (mul_comm H P)
    (distance_triangle_scaled_left hP hH early final)

#print axioms mass_at_frozen_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianMass
