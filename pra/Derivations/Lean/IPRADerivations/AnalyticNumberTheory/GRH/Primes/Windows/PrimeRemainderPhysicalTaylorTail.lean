import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderComputedQuotientTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermScale

/-! A single finite polynomial approximates the canceled centered quotient
at every paid physical cubic-mesh point. The remainder retains the exact
power of the mesh numerator and denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalTaylorTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (evaluate horner hornerF horner_succ qadd qmul qzero canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at qadd_congr qmul_congr)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalTranslation (translated ascending_constant evaluate_congr)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_bounded radius_multiply)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalQuotientPerturbation (quotient)
open PrimeRemainderGermDerivative (coefficientCap numerator_coefficients denominator_coefficients)
open PrimeRemainderPhysicalGermScale (numeratorInput denominatorInput normalizedSample meshThreshold
  scaledValue scaledJetAt scaled_jet_zero_value linear_factor_coefficients linear_factor_center linear_factor_length)
open PrimeRemainderShiftedQuotientJet (shiftDenominator shifted_denominator_lower)
open PrimeRemainderComputedQuotientTail (quotientTable quotient_table_length computed_quotient_tail tailCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unshifted_constant (C d : PTm n) (hl : Γ ⊢[PRAAx] length C ≐ succ d)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C) :
    Γ ⊢[PRAAx] exponentCoefficient C d zero ≐ evaluate C qzero := by
  have atD : Γ ⊢[PRAAx] lt d (length C) := lt_congr (.eqRefl _) hl.eqSymm (le_refl _)
  have raw := (congrAp3 hornerF hl (.eqRefl C) (.eqRefl qzero)).eqTrans (horner_succ C qzero d)
  have e := (qadd_congr (GaussianRationalSyntheticDivision.qmul_zero_right (horner C qzero d)) (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qzero_add (entry C d) (canonical_coefficient_at C d hc atD))
  exact (exponent_inside C d zero (zero_le _)).eqTrans
    ((entry_congr (.eqRefl _) (monus_zero d)).eqTrans (raw.eqTrans e).eqSymm)

private theorem input_cap (Q d B M : PTm n) (lq : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hq : Γ ⊢[PRAAx] coefficientBounds Q M) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficientBounds (denominatorInput Q d B) (M+M) :=
  linear_factor_coefficients Q d (radiusPoint one B) M lq hq
    (bounded_radius_mono_den (le_refl one) hB (radius_bounded one B hB))

/-- The actual Taylor truncation, stored in physical rather than normalized
coordinates. Its list has length K+1 independently of the source lengths. -/
def physicalTruncation (P Q dP dQ B K : PTm n) : PTm n :=
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  let H := quotientTable p q (succ dP+succ dQ) (succ (succ dQ)) K
  let scale := radiusPoint B one
  scaled (dilated H (pred (succ K)) scale) scale

theorem physical_truncation_length (P Q dP dQ B K : PTm n) :
    Γ ⊢[PRAAx] length (physicalTruncation P Q dP dQ B K) ≐ succ K :=
  (scaled_length _ _).eqTrans ((dilated_length _ _ _).eqTrans (congrSucc (pred_succ K)))

def physicalTailCap (M D B g K : PTm n) : PTm n :=
  B*tailCap (coefficientCap (M+M)) (D*D) (two*(D*D)) K (g*B)

/-- One canceled Taylor polynomial approximates the original finite
germ at each physical point g/a³ with an explicit order-(K+1) remainder. -/
theorem physical_sample_tail (P Q dP dQ B a g M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (kp : Γ ⊢[PRAAx] le K (succ dP+succ dQ)) (kq : Γ ⊢[PRAAx] le K (succ (succ dQ)))
    (ht : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3))) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] distanceBounded (scaledValue P Q dP dQ B u) (evaluate (physicalTruncation P Q dP dQ B K) t)
      (physicalTailCap M D B g K) (pw (pw a (num 3)) (succ K)) := by
  intro u t
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  let pD := succ dP+succ dQ
  let qD := succ (succ dQ)
  let H := quotientTable p q pD qD K
  let N := coefficientCap (M+M)
  let D0 := D*D
  let R := shiftDenominator N D0
  let L := pw a (num 3)
  let scale := radiusPoint B one
  have hL := pw_one_le ha (num 3)
  have hTwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hD0 := positive_product D D hD hD
  have hD' := positive_product two D0 hTwo hD0
  have twoEight : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
  have twoR : Γ ⊢[PRAAx] le two R :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul twoEight hD0) (Common.one_le_succ N))
  have hR := le_trans hTwo twoR
  have spend : Γ ⊢[PRAAx] le ((g*B)*R) (one*L) :=
    le_congr (mul_assoc g B R).eqSymm (one_mul L).eqSymm ht
  have small : Γ ⊢[PRAAx] bounded u one R := bounded_radius_mono _ _ _ _ _ hL hR spend (radius_bounded (g*B) L hL)
  have canonicalU : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  have lenX : Γ ⊢[PRAAx] length X ≐ succ (succ dP) := linear_factor_length _ _ _
  have lenY : Γ ⊢[PRAAx] length Y ≐ succ (succ dQ) := linear_factor_length _ _ _
  have lenP : Γ ⊢[PRAAx] length p ≐ succ pD := PrimeRemainderGermPolynomial.numerator_length _ _ _ _
  have lenQ : Γ ⊢[PRAAx] length q ≐ succ qD := PrimeRemainderGermPolynomial.denominator_length _ _
  have hcP : Γ ⊢[PRAAx] canonicalCoefficients p := PrimeRemainderGermPolynomial.numerator_canonical _ _ _ _
  have hcQ : Γ ⊢[PRAAx] canonicalCoefficients q := PrimeRemainderGermPolynomial.denominator_canonical _ _
  have bX : Γ ⊢[PRAAx] coefficientBounds X (M+M) :=
    linear_factor_coefficients P dP GaussianRationalReciprocal.qone M lp hp GaussianRationalReciprocal.qone_bounded
  have bY := input_cap Q dQ B M lq hq hB
  have bP : Γ ⊢[PRAAx] coefficientBounds p N := numerator_coefficients X Y _ _ _ lenX lenY bX bY
  have bQ : Γ ⊢[PRAAx] coefficientBounds q N := denominator_coefficients Y _ _ lenY bY
  have y0 : Γ ⊢[PRAAx] lower (evaluate Y qzero) one D :=
    lower_congr (linear_factor_center Q dQ (radiusPoint one B) lq).eqSymm (.eqRefl _) (.eqRefl _) h₀
  have q0 : Γ ⊢[PRAAx] lower (evaluate q qzero) one D0 :=
    PrimeRemainderGermPolynomial.denominator_floor_at_zero Y (succ dQ) D lenY hD y0
  have floor : Γ ⊢[PRAAx] lower (exponentCoefficient q qD zero) one D0 :=
    lower_congr (unshifted_constant q qD lenQ hcQ).eqSymm (.eqRefl _) (.eqRefl _) q0
  have qAt := shifted_denominator_lower q qD u N D0 lenQ bQ hD0 q0 canonicalU small
  have qAtEval : Γ ⊢[PRAAx] lower (evaluate q u) one (two*D0) :=
    lower_congr ((exponent_inside (translated q qD u) qD zero (zero_le _)).eqTrans (ascending_constant q qD u))
      (.eqRefl _) (.eqRefl _) qAt
  have actual := computed_quotient_tail p q pD qD K u N D0 (two*D0) (g*B) L lenP lenQ bP bQ hcP kp kq
    hD0 hD' floor qAtEval hL (bounded_radius_mono_den hTwo twoR small) (radius_bounded (g*B) L hL)
  have lenH : Γ ⊢[PRAAx] length H ≐ succ (pred (succ K)) := quotient_table_length _ _ _ _ _
  have query : Γ ⊢[PRAAx] qmul scale t ≐ u :=
    (radius_multiply B one g L (le_refl one) hL).eqTrans (radius_congr (mul_comm B g) (one_mul L))
  have read : Γ ⊢[PRAAx] evaluate (physicalTruncation P Q dP dQ B K) t ≐ qmul scale (evaluate H u) :=
    (evaluation_linearity (dilated H (pred (succ K)) scale) scale t).eqTrans
      (qmul_congr (.eqRefl scale) ((dilation_evaluation H (pred (succ K)) scale t lenH).eqTrans
        (evaluate_congr (.eqRefl H) query)))
  exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left_one (pw_one_le hL (succ K)) (radius_bounded B one (le_refl _)) actual)

/-- The same physical Taylor polynomial approximates the actual computed
zeroth-row samples of the named finite jet. -/
theorem physical_jet_sample_tail (P Q dP dQ B a g M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (kp : Γ ⊢[PRAAx] le K (succ dP+succ dQ)) (kq : Γ ⊢[PRAAx] le K (succ (succ dQ)))
    (ht : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3))) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] distanceBounded (scaledJetAt P Q dP dQ B u K zero) (evaluate (physicalTruncation P Q dP dQ B K) t)
      (physicalTailCap M D B g K) (pw (pw a (num 3)) (succ K)) :=
  distance_congr (scaled_jet_zero_value P Q dP dQ B (normalizedSample B a g) K).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (physical_sample_tail P Q dP dQ B a g M D K lp lq hp hq hB ha hD h₀ kp kq ht)


theorem physical_tail_cap_mono (M D B K : PTm n) {g G : PTm n} (h : Γ ⊢[PRAAx] le g G) :
    Γ ⊢[PRAAx] le (physicalTailCap M D B g K) (physicalTailCap M D B G K) := by
  unfold physicalTailCap tailCap
  exact Common.mul_le_mul (le_refl _) (Common.mul_le_mul (le_refl _)
    (Common.mul_le_mul (le_refl _) (pw_le_pw (succ K) (Common.mul_le_mul h (le_refl B)))))

/-- Uniform error for a bounded block of the actual cubic sample nodes.
Only the farthest numerator has to pay the radius threshold. -/
theorem physical_jet_sample_tail_block (P Q dP dQ B a g G M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (kp : Γ ⊢[PRAAx] le K (succ dP+succ dQ)) (kq : Γ ⊢[PRAAx] le K (succ (succ dQ)))
    (hg : Γ ⊢[PRAAx] le g G)
    (ht : Γ ⊢[PRAAx] le (G*meshThreshold M D B) (pw a (num 3))) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] distanceBounded (scaledJetAt P Q dP dQ B u K zero) (evaluate (physicalTruncation P Q dP dQ B K) t)
      (physicalTailCap M D B G K) (pw (pw a (num 3)) (succ K)) := by
  have hg' := le_trans (Common.mul_le_mul hg (le_refl (meshThreshold M D B))) ht
  exact GaussianRationalDistanceOrder.distance_radius_mono_same (pw_one_le (pw_one_le ha (num 3)) (succ K))
    (physical_tail_cap_mono M D B K hg)
    (physical_jet_sample_tail P Q dP dQ B a g M D K lp lq hp hq hB ha hD h₀ kp kq hg')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalTaylorTail
