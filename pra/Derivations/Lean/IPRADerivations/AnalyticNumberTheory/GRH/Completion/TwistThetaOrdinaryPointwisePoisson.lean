import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryObservationStability

/-! Transfer a single odd Fourier comparison to fixed observations.
Both appended lengths and all three Fourier clocks may vary with time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPointwisePoisson

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskDyadicLog (same_fraction_add)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open TwistThetaCompactPoissonTruncation (squared_order_of_distance)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryCompactPoisson (comparisonDenominator comparison_denominator_positive weighted_at)
open TwistThetaOrdinaryGaussClock (multiplier energyClock multiplier_energy)
open TwistThetaOrdinaryObservationStability (cutoff clock weighted_stability)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample)
open TwistThetaReciprocalOriginalMajorants (observationError)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reserve one quarter of the final error each for the two changes
of observation and for the weighted Fourier comparison. -/
def reserve (T H : PTm n) : PTm n := (T*T)*(two*((two*H)*(two*H)))

ipra_subst reserve [two, one]

private theorem chain (x y z A B D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (first : Γ ⊢[PRAAx] rationalLE x (add y (fraction A D)))
    (second : Γ ⊢[PRAAx] rationalLE y (add z (fraction B D))) :
    Γ ⊢[PRAAx] rationalLE x (add z (fraction (B+A) D)) := by
  have both := transitive first (add_monotone _ _ _ _ second (reflexive _))
  refine rationalLE_congr (.eqRefl _) ((add_associative _ _ _).eqTrans ?_) both
  ipra_congr (add (var 0) (var 1) : PTm 2) with [.eqRefl z, same_fraction_add B A D hD]

/-- The original two native finite sums can be compared at a single
time by going arbitrarily far past explicit floors on both sides. -/
theorem restore_at (negative : Bool) (d U V T H z N S p q a b r s g : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (num 16*(succ d*U))) :
    let P := succ d
    let M := num 16*P
    let E := reserve T H
    let D := comparisonDenominator P T (two*H)
    let x := thetaSum plainBody N P U V one p zero z
    let y := thetaSum plainBody S P V (P*U) one q zero z
    let X := thetaSum plainBody (N+a) P U V one r zero z
    let Y := thetaSum plainBody (S+b) P V (P*U) one s zero z
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] le p r) → (Γ ⊢[PRAAx] le q s) → (Γ ⊢[PRAAx] le (energyClock P D) g) →
    (Γ ⊢[PRAAx] distanceBounded X (reflectedSample (multiplier negative P g) Y P U V) one D) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (observationError T H))) := by
  intro P M E D x y X Y low high hp hq hr hs hg close
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos with [hP] using [M]
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hT, hH] using [E, reserve]
  have hH' := positive_product _ _ Common.one_le_two hH
  have hD := comparison_denominator_positive P T (two*H) hP hT hH'
  have hN : Γ ⊢[PRAAx] le one N := le_trans
    (by ipra_pos with [hM, hE] using [cutoff, TwistThetaOrdinaryObservationStability.precision]) low
  have hS : Γ ⊢[PRAAx] le one S := le_trans
    (by ipra_pos with [hP, hE] using [cutoff, TwistThetaOrdinaryObservationStability.precision]) high
  have left := weighted_stability N a P U V M E p r z hU hV hM hE
    (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm back) (le_trans time (by ipra_le!)) low hp hr
  have right := weighted_stability S b P V (P*U) P E q s z hV (positive_product P U hP hU)
    hP hE (mul_le_mul_left P time) back high hq hs
  have gauss := multiplier_energy negative P D g prime odd hD hg
  have core := (weighted_at d P (N+a) (S+b) U V r s z (multiplier negative P g) T (two*H)
    hP (le_trans hN (le_add_right _ _)) (le_trans hS (le_add_right _ _)) hU hV hT hH' time back) close gauss
  have first := squared_order_of_distance x X U V one E hE left
  have last := squared_order_of_distance Y y V (P*U) one E hE (distance_symmetric _ _ _ _ hE right)
  have joined := chain _ _ _ one one E hE first core
  have total := chain _ _ _ (one+one) one E hE joined last
  have budget : Γ ⊢[PRAAx] rationalLE (fraction (one+(one+one)) E) (observationError T H) :=
    fraction_order _ _ _ _ hE (by ipra_pos with [hT, hH]) (by ipra_le! using [E, reserve])
  exact transitive total (add_monotone _ _ _ _ (reflexive _) budget)

#print axioms restore_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPointwisePoisson
