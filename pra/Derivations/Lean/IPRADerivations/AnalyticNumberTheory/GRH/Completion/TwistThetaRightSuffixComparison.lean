import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightSuffixDilation
import IPRADerivations.Core.OrderTactics

/-! The original normalized Mellin suffix on the common fine mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightSuffixComparison

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEulerIntegrationByPartsParameterShift (powerProductF powerProductData original_power_parameter_shift)
open GaussianExponentialReference (recode_fixed)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyModulus multiply_at recode_congr)
open GaussianNameEquivalence (cross_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_triangle_same
  distance_two_errors_same norm_from_distance_same distance_triangle_common_factor)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightColumnTail (tail)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightDilatedCommonClock (coefficient power_bound)
open TwistThetaRightDilatedSuffixAlignment (suffix_against_fine_mesh)
open TwistThetaRightPhase (rawPhase gridPhase gridData)
open TwistThetaRightRefinement (suffix)
open TwistThetaRightSuffixDilation (native_suffix_dilated suffixError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A uniform cap for the literal reciprocal Dirichlet observation on the right edge. -/
theorem coefficient_bound (k r w B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (coefficient k r w B) (num 15) one := by
  let K := succ k
  let s := shifted w B
  let x := fraction one K
  let y := powerData s B one K
  let c := GaussianFastValueCut.exponent (multiplyModulus constantF powerF x y) r
  let M := radiusPoint one K
  let v := rawPhase c s B one K
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hU := unit_positive (Γ := Γ) r
  have src : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B one K := .andI hB (.andI (le_refl one) hK)
  have next : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source s B one K := src
  have near := distance_two_errors_same hU (cross_at _ _ _ _ r r (original_power_parameter_shift s B one K next))
  have read := (multiply_at (Γ := Γ) constantF powerF x y r).eqTrans
    ((recode_congr (qmul_congr ((constant_at c x).eqTrans (fraction_is_radius_point one K hK))
      (.eqRefl v))).eqTrans (recode_fixed _ (qmul_canonical M v)))
  have shifted := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) near
  have mesh : Γ ⊢[PRAAx] bounded M one one :=
    bounded_radius_mono _ _ _ _ _ hK (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul K).eqSymm hK) (radius_bounded one K hK)
  have capPower : Γ ⊢[PRAAx] le ((two*K+num 11*one)*one) (num 13*K) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (le_refl (two*K)) (mul_le_mul_left (num 11) hK))
  have power : Γ ⊢[PRAAx] bounded v (num 13) one :=
    bounded_radius_mono _ _ _ _ _ hK (le_refl one) capPower (power_bound c w B one K src hw)
  have prod := bound_congr (.eqRefl _) (one_mul (num 13)) (.eqRefl _) (bounded_product_one mesh power)
  have point : Γ ⊢[PRAAx] bounded (qmul M v) (num 13*unit r) (unit r) :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hU (by ipra_le!) prod
  have pay : Γ ⊢[PRAAx] le ((two+num 13*unit r)*one) (num 15*unit r) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hU))
        (le_refl (num 13*unit r)))
  exact bounded_radius_mono _ _ _ _ _ hU (le_refl one) pay (norm_from_distance_same hU shifted point)

/-- The original unit-phase suffix can be evaluated at the common fine
mesh after extracting its reciprocal Dirichlet coefficient. -/
theorem native_suffix_against_fine_mesh (L N k V j p q z r t w B R E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (bottom : Γ ⊢[PRAAx] le V (E*succ (succ k*L))) (top : Γ ⊢[PRAAx] le (succ k*(L+N)) (T*V))
    (mesh : Γ ⊢[PRAAx] le (two*T*succ k*piBound z) V) :
    let K := succ k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    Γ ⊢[PRAAx] distanceBounded (tail gridPhase L N k V j p z (gridData r w B V))
      (qmul (coefficient k r w B) (suffix one (K*L) (K*N) V j q z t (shifted w B) B))
      (suffixError L N k V*D+(num 15*((N*(K*two))*D+((K*N)*A)*unit r))*V)
      ((V*D)*(V*unit r)) := by
  intro K D A
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have hS := positive_product _ _ hV (unit_positive r)
  have first := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_assoc _ _ _)
    (native_suffix_dilated L N k V j p z r w B hs.andE₁ hV hj hw)
  have second := distance_mul_left_one (positive_product _ _ hS hD)
    (coefficient_bound k r w B hs.andE₁ hw)
    (suffix_against_fine_mesh L N k V j p q z r t w B R E T hs hN hV hT hj bottom top mesh)
  exact distance_triangle_common_factor _ _ _ _ V _ D (V*unit r) hV hD hS first
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (V*unit r) D) second)

#print axioms coefficient_bound
#print axioms native_suffix_against_fine_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightSuffixComparison
