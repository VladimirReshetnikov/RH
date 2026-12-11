import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonClock
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Uniform stability of the original weighted observations under
simultaneous extension of the cutoff and advance of the clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryObservationStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalGaussianEmbedding (embed)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCompactPoissonTruncation (weighted_square_distance)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryPoissonClock (original_theta_clock_distance)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum cutoff_distance)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A complex error of two units at this denominator costs at most
one unit at E after taking the weighted square, for 1/M ≤ U/V ≤ 16. -/
def precision (M E : PTm n) : PTm n :=
  let A := num 3*M
  (num 16*((A+A)*(one+one)))*E

def cutoff (M E : PTm n) : PTm n := (M*M)*precision M E

def clock (M E N : PTm n) : PTm n := binaryLength (num 32*(N*N)*precision M E)

ipra_subst precision [one]
ipra_subst cutoff
ipra_subst clock [GaussianRootSchedule.subst_binaryLength]

private theorem tail_paid (f : PTm 2) (N F d U V M D p j x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (ratio : Γ ⊢[PRAAx] le V (M*U))
    (hj : Γ ⊢[PRAAx] le j one) (extend : Γ ⊢[PRAAx] le N F)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f F x) (cut : Γ ⊢[PRAAx] le ((M*M)*D) N) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f F d U V j p x z)
      (thetaSum f N d U V j p x z) one D := by
  have hB : Γ ⊢[PRAAx] le one (U*U*N) := by ipra_pos with [hN, hU]
  have paid : Γ ⊢[PRAAx] le ((V*V)*D) (one*(U*U*N)) :=
    le_trans (mul_le_mul_right D (sq_le_sq ratio))
      (le_congr (by ipra_ring) (one_mul _).eqSymm (mul_le_mul_left (U*U) cut))
  let L := monus F N
  have shape : Γ ⊢[PRAAx] F ≐ N+L := eq_add_of_le extend
  have long : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x := by
    ipra_transport coef with [shape] using [subst_unitAmplitudes]
  have read : Γ ⊢[PRAAx] thetaSum f F d U V j p x z ≐ thetaSum f (N+L) d U V j p x z := by
    ipra_congr! with [shape]
  refine distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ _ _ _ _ hB hD paid
    (cutoff_distance f N L d U V j p x z hN hU hV hj long)

/-- Each time may use its own extended cutoff F and later clock q.
The initial N and p depend only on the common ratio and accuracy. -/
theorem weighted_stability_of_units (f : PTm 2) (N F d U V M E p q j x z : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (cut : Γ ⊢[PRAAx] le (cutoff M E) N) (paid : Γ ⊢[PRAAx] le (clock M E N) p)
    (hj : Γ ⊢[PRAAx] le j one) (extend : Γ ⊢[PRAAx] le N F)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f F x) (late : Γ ⊢[PRAAx] le p q) :
    let short := thetaSum f N d U V j p x z
    let full := thetaSum f F d U V j q x z
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm short U V)) (embed (weightedNorm full U V)) one E := by
  intro short full
  let D := precision M E
  let A := num 3*M
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hM, hE] using [D, precision]
  have hN : Γ ⊢[PRAAx] le one N := le_trans (positive_product _ _ (positive_product M M hM hM) hD) cut
  have front : Γ ⊢[PRAAx] unitAmplitudes f N x := by
    unfold unitAmplitudes at coef ⊢
    ipra_enter [hi] with [extend]
    exact coef.allOpen.wk.impE (lt_of_lt_of_le hi extend)
  have cap (K r : PTm n) (hK : Γ ⊢[PRAAx] le one K) (bounds : Γ ⊢[PRAAx] unitAmplitudes f K x) :
      Γ ⊢[PRAAx] bounded (thetaSum f K d U V j r x z) A one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (mul_assoc _ _ _).eqSymm (mul_le_mul_left (num 3) ratio))
      (theta_origin_bound f K d U V j r x z hK hU hV hj bounds)
  have cost : Γ ⊢[PRAAx] le (num 32*(N*N)*D) (unit p) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone paid)
  have change := original_theta_clock_distance f N d U V j p q x z hN hV hj time late front
  have first := distance_radius_mono _ _ _ _ one D (unit_positive p) hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm cost) change
  have second := tail_paid f N F d U V M D q j x z hN hU hV hD ratio hj extend coef cut
  have near := distance_triangle_same _ _ _ _ _ _ hD first (distance_symmetric _ _ _ _ hD second)
  have squared := weighted_square_distance short full U V (num 16) A A (one+one) D hV hD time
    (cap N p hN front) (cap F q (le_trans hN extend) coef) near
  exact distance_radius_mono _ _ _ _ _ _ hD hE
    (le_congr (.eqRefl D) (one_mul D).eqSymm (le_refl _)) squared

/-- Each time may use its own appended length L and later clock q.
The initial N and p depend only on the common ratio and accuracy. -/
theorem weighted_stability (N L d U V M E p q z : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (cut : Γ ⊢[PRAAx] le (cutoff M E) N) (paid : Γ ⊢[PRAAx] le (clock M E N) p)
    (late : Γ ⊢[PRAAx] le p q) :
    let short := thetaSum plainBody N d U V one p zero z
    let full := thetaSum plainBody (N+L) d U V one q zero z
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm short U V)) (embed (weightedNorm full U V)) one E :=
  weighted_stability_of_units plainBody N (N+L) d U V M E p q one zero z hU hV hM hE ratio time
    cut paid (le_refl _) (le_add_right _ _) (plain_unit_amplitudes _ _) late

#print axioms weighted_stability_of_units
#print axioms weighted_stability

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryObservationStability
