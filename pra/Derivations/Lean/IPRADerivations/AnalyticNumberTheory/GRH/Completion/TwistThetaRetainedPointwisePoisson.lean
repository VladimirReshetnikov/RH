import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinCellNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPointwisePoisson
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedObservationStability

/-! Recover the stored inducing-character observations from a complex
comparison at one time. Both native prefixes, both Gaussian clocks,
the raw phase clock and the Gauss factor may depend on the time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPointwisePoisson

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalConjugation (point point_mul point_congr point_embed point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric
  distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNormSquareTransport (actual_squared_norm value)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed embed_multiply)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterBody rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaLeftMellinCellNorm (upper_from_axis_distance)
open TwistThetaOrdinaryObservationStability (cutoff clock)
open TwistThetaOrdinaryPointwisePoisson (reserve subst_reserve)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample weighted_distance_of_gauss)
open TwistThetaReciprocalOriginalMajorants (observationError)
open TwistThetaRetainedObservationStability (phaseBits weighted_control)
open TwistThetaRetainedPrimitiveData (data thetaParity)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (M : PTm n) : PTm n := one+num 3*M
ipra_subst radius [one]

/-- One precision denominator pays both the complex Poisson comparison
and the Gauss energy error, independently of the retained cutoffs. -/
def denominator (P T H : PTm n) : PTm n :=
  let A := radius (num 16*P)
  let C := radius P
  (A+(one+A)+num 16*(C*C))*reserve T H

ipra_subst denominator [subst_reserve, one]

theorem denominator_positive (P T H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (denominator P T H) := by
  ipra_pos with [hT, hH] using [denominator, radius, reserve]

/-- The reciprocal character enters conjugated. Conjugate multiplication
removes this orientation exactly before the final real comparison. -/
theorem conjugate_weight (y U V : PTm n) :
    Γ ⊢[PRAAx] embed (weightedNorm (point y) U V) ≐ embed (weightedNorm y U V) := by
  have same := (point_mul (Γ := Γ) y (point y)).eqSymm.eqTrans
    ((point_congr (actual_squared_norm y)).eqTrans (point_embed _))
  have read := (actual_squared_norm (Γ := Γ) (point y)).eqSymm.eqTrans same
  exact (embed_multiply (fraction U V) _).eqTrans
    ((qmul_congr (.eqRefl _) read).eqTrans (embed_multiply (fraction U V) _).eqSymm)

theorem weighted_at (x y G P U V T H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (hx : Γ ⊢[PRAAx] bounded x (radius (num 16*P)) one)
    (hy : Γ ⊢[PRAAx] bounded y (radius P) one) :
    let D := denominator P T H
    (Γ ⊢[PRAAx] distanceBounded x (reflectedSample G (point y) P U V) one D) →
    (Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) one D) →
    (Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm x U V)) (embed (weightedNorm y V (P*U)))
      one (reserve T H)) := by
  intro D close gauss
  let A := radius (num 16*P)
  let C := radius P
  let R := reflectedSample G (point y) P U V
  let E := reserve T H
  have hD := denominator_positive (Γ := Γ) P T H hT hH
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hT, hH] using [E, reserve]
  have reverse := distance_symmetric x R one one (le_refl one) (distance_radius_mono_den (le_refl one) hD close)
  have edge := norm_from_distance_same (le_refl one) reverse hx
  have raw := weighted_distance_of_gauss x (point y) G P U V A (one+A) C one D one D hP hU hV hD hD
    time back hx (point_bound y C one (le_refl _) hy) edge close gauss
  have pay : Γ ⊢[PRAAx] le ((((A+(one+A))*one)*D+(num 16*(C*C)*one)*D)*E) (one*(D*D)) := by
    exact le_congr (by unfold D E denominator A C; ipra_ring) (.eqRefl _) (le_refl _)
  exact distance_congr (.eqRefl _) (conjugate_weight y V (P*U)) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product D D hD hD) hE pay raw)

/-- Return to the original detector, spending one quarter of its error
for each of the two observation changes and the weighted comparison. -/
theorem restore_at (Q o c s s₀ d P U V T H z N S p q F K r u G : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (num 16*(P*U))) :
    let M := num 16*P
    let E := two*reserve T H
    let D := denominator P T H
    let j := thetaParity Q o
    let x := thetaSum characterBody N d U V j p (data Q o s₀) z
    let y := thetaSum characterBody S d V (P*U) j q (data Q o s₀) z
    let X := thetaSum rawCharacterBody F d U V j r (nativeData Q o c s) z
    let Y := thetaSum rawCharacterBody K d V (P*U) j u (nativeData Q o c s) z
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] le (phaseBits M E) s₀) → (Γ ⊢[PRAAx] le (phaseBits P E) s₀) →
    (Γ ⊢[PRAAx] le N F) → (Γ ⊢[PRAAx] le S K) →
    (Γ ⊢[PRAAx] le p r) → (Γ ⊢[PRAAx] le q u) →
    (Γ ⊢[PRAAx] le (phaseClock (succ s₀)) c) →
    (Γ ⊢[PRAAx] distanceBounded X (reflectedSample G (point Y) P U V) one D) →
    (Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) one D) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (observationError T H))) := by
  intro M E D j x y X Y low high hp hq bits₁ bits₂ hF hK hr hu late close gauss
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos with [hP] using [M]
  have hR : Γ ⊢[PRAAx] le one (reserve T H) := by ipra_pos with [hT, hH] using [reserve]
  have left := weighted_control Q o c s s₀ N F d U V M (reserve T H) p r z hQ ho hU hV hM hR
    (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm back) (le_trans time (by ipra_le!))
    low hp bits₁ hF hr late
  have right := weighted_control Q o c s s₀ S K d V (P*U) P (reserve T H) q u z hQ ho hV
    (positive_product P U hP hU) hP hR (mul_le_mul_left P time) back high hq bits₂ hK hu late
  have middle := weighted_at X Y G P U V T H hP hU hV hT hH time back left.andE₁ right.andE₁ close gauss
  have first := distance_triangle_same _ _ _ _ _ _ hR left.andE₂ middle
  have total := distance_triangle_same _ _ _ _ _ _ hR first (distance_symmetric _ _ _ _ hR right.andE₂)
  have hB : Γ ⊢[PRAAx] le one ((T*T)*(two*(H*H))) := by ipra_pos with [hT, hH]
  exact upper_from_axis_distance (weightedNorm x U V) (weightedNorm y V (P*U)) one _ hB
    (distance_radius_mono _ _ _ _ _ _ hR hB (by ipra_le! using [reserve]) total)

#print axioms denominator_positive
#print axioms conjugate_weight
#print axioms weighted_at
#print axioms restore_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPointwisePoisson
