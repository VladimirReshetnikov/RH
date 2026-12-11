import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCompactPoissonTruncation

/-! The compact reciprocal comparison can discard appended coefficients
at the reflected time as well as at the original time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactReflectedTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskDyadicLog (same_fraction_add)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocalLattice (timeIndex)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open TwistThetaCompactGaussianTail (cutoff_on_compact_window)
open TwistThetaCompactPoissonTruncation (weighted_square_distance squared_order_of_distance stored_poisson_rows
  subst_coefficientCutoff)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalOriginalMajorants (observationError poissonRows subst_poissonRows subst_poissonAt)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 800000 in
/-- On the reflected compact time interval [1/T,16], discarding all
columns beyond the ordinary cutoff spends at most 1/(16 T² H²) of
weighted squared-norm error. -/
theorem reflected_order_at_cutoff (N L d U V T H p z : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) T)
    (hH : Γ ⊢[PRAAx] le one H) (precision : Γ ⊢[PRAAx] le H T)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (floor : Γ ⊢[PRAAx] le V (T*U)) (ceiling : Γ ⊢[PRAAx] le U (num 16*V))
    (cutoff : Γ ⊢[PRAAx] le (coefficientCutoff T) N) :
    let full := thetaSum plainBody (N+L) d U V one p zero z
    let short := thetaSum plainBody N d U V one p zero z
    Γ ⊢[PRAAx] rationalLE (weightedNorm full U V)
      (add (weightedNorm short U V) (fraction one ((T*T)*(num 16*(H*H))))) := by
  intro full short
  let D := pw T (num 8)
  let C := (T*T)*(num 16*(H*H))
  let M := num 3*T
  have ht : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le ht (num 8)
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos with [ht, hH] using [C]
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos with [ht] using [coefficientCutoff]) cutoff
  have conductor : Γ ⊢[PRAAx] le T (T*T) := by ipra_le! with [ht]
  have lower : Γ ⊢[PRAAx] le V ((num 16*T)*U) := by
    have widened : Γ ⊢[PRAAx] le (T*U) ((num 16*T)*U) := by ipra_le!
    exact le_trans floor widened
  have near := cutoff_on_compact_window plainBody N L d U V T T p zero z ht hU hV conductor lower cutoff
    (plain_unit_amplitudes (N+L) zero)
  have cap (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
      Γ ⊢[PRAAx] bounded (thetaSum plainBody A d U V one p zero z) M one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (by ipra_ring) (by unfold M; ipra_ring) (mul_le_mul_left (num 3) floor))
      (theta_origin_bound plainBody A d U V one p zero z hA hU hV (le_refl one) (plain_unit_amplitudes A zero))
  have squares := weighted_square_distance full short U V (num 16) M M one D hV hD ceiling
    (cap (N+L) (le_trans hN (le_add_right N L))) (cap N hN) near
  have paid : Γ ⊢[PRAAx] le ((num 16*((M+M)*one))*C) (one*D) := by
    have ht2 := sq_le_sq large
    have cap3 : Γ ⊢[PRAAx] le (num 1536) ((T*T)*T) := by
      have first := le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 1536) (num 48*num 48)) ht2
      exact le_trans first (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (T*T) ht))
    have budget : Γ ⊢[PRAAx] le (num 1536*T*(T*T)*(H*H)) (((T*T)*T)*T*(T*T)*(T*T)) :=
      Common.mul_le_mul (mul_le_mul_right (T*T) (mul_le_mul_right T cap3)) (sq_le_sq precision)
    have power : Γ ⊢[PRAAx] ((T*T)*T)*T*(T*T)*(T*T) ≐ one*D := by unfold D; ipra_pow_eq
    exact le_congr (by unfold M C; ipra_ring) power budget
  exact squared_order_of_distance full short U V one C hC
    (distance_radius_mono _ _ _ _ _ _ hD hC paid squares)

set_option maxHeartbeats 850000 in
private theorem reflected_rows (P V A L N S K d p q z T H : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) T)
    (hH : Γ ⊢[PRAAx] le one H) (precision : Γ ⊢[PRAAx] le H T)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (seam : Γ ⊢[PRAAx] (num 16*P)*A ≐ V)
    (conductor : Γ ⊢[PRAAx] le P (T*T)) (cutoff : Γ ⊢[PRAAx] le (coefficientCutoff T) S)
    (extended : Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N (S+K) d one p q zero zero z T (num 4*H)) :
    Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N S d one p q zero zero z T (two*H) := by
  unfold poissonRows
  ipra_enter [hi] with [large, hH, precision, hP, hA, hV, below, seam, conductor, cutoff, extended]
    using [subst_poissonRows, subst_coefficientCutoff]
  ipra_scope i sh Δ
  let b := timeIndex (sh A) (sh L) i
  let U := sh P*b
  let full := thetaSum plainBody (sh S+sh K) (succ (sh d)) (sh V) U one (sh q) zero (sh z)
  let short := thetaSum plainBody (sh S) (succ (sh d)) (sh V) U one (sh q) zero (sh z)
  let C := (sh T*sh T)*(num 16*(sh H*sh H))
  let F := (sh T*sh T)*(two*((num 4*sh H)*(num 4*sh H)))
  let E := (sh T*sh T)*(two*((two*sh H)*(two*sh H)))
  have ht : Δ ⊢[PRAAx] le one (sh T) := le_trans (by ipra_le!) large
  have first : Δ ⊢[PRAAx] le (sh A) b := le_add_right _ _
  have hU : Δ ⊢[PRAAx] le one U := positive_product _ _ hP (le_trans hA first)
  have room : Δ ⊢[PRAAx] le (b*sh T) (sh V) :=
    le_trans (mul_le_mul_right (sh T) (add_le_add_left (sh A) (Common.monus_le_self (sh L) i))) below
  have floor : Δ ⊢[PRAAx] le U (sh T*sh V) :=
    le_trans (mul_le_mul_right b conductor)
      (le_congr (by change Δ ⊢[PRAAx] sh T*(b*sh T) ≐ (sh T*sh T)*b; ipra_ring)
        (.eqRefl _) (mul_le_mul_left (sh T) room))
  have ceiling : Δ ⊢[PRAAx] le (sh V) (num 16*U) :=
    le_congr seam (by unfold U; ipra_ring) (mul_le_mul_left (num 16*sh P) first)
  have shorter := reflected_order_at_cutoff (sh S) (sh K) (succ (sh d)) (sh V) U (sh T) (sh H) (sh q) (sh z)
    large hH precision hV hU floor ceiling cutoff
  have input : Δ ⊢[PRAAx] poissonRows plainBody plainBody (sh P) (sh V) (sh A) (sh L) (sh N) (sh S+sh K)
      (sh d) one (sh p) (sh q) zero zero (sh z) (sh T) (num 4*sh H) := extended
  ipra_specialize input at i as premise with [hi] using [subst_poissonAt]
  have hTT := positive_product _ _ ht ht
  have hHH := positive_product _ _ hH hH
  have hC : Δ ⊢[PRAAx] le one C := positive_product _ _ hTT (positive_product _ _ (by ipra_pos) hHH)
  have hFour := positive_product (num 4) _ (by ipra_pos) hH
  have hTwo := positive_product two _ Common.one_le_two hH
  have hF : Δ ⊢[PRAAx] le one F :=
    positive_product _ _ hTT (positive_product _ _ Common.one_le_two (positive_product _ _ hFour hFour))
  have hE : Δ ⊢[PRAAx] le one E :=
    positive_product _ _ hTT (positive_product _ _ Common.one_le_two (positive_product _ _ hTwo hTwo))
  have error : Δ ⊢[PRAAx] rationalLE (observationError (sh T) (num 4*sh H)) (fraction one C) :=
    fraction_order one F one C hF hC (by ipra_le! using [C, F])
  have budget := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ shorter error
  have twoErrors : Δ ⊢[PRAAx] add (fraction one C) (fraction one C) ≐ observationError (sh T) (two*sh H) := by
    have scale : Δ ⊢[PRAAx] fraction (one+one) C ≐ fraction (one*two) (E*two) := by
      ipra_congr (fraction (var 0) (var 1) : PTm 2) with [(by ipra_ring), (by unfold C E; ipra_ring)]
    exact (same_fraction_add one one C hC).eqTrans (scale.eqTrans (fraction_rescale one E two hE Common.one_le_two))
  have read : Δ ⊢[PRAAx] add (add (weightedNorm short (sh V) U) (fraction one C)) (fraction one C) ≐
      add (weightedNorm short (sh V) U) (observationError (sh T) (two*sh H)) :=
    (RationalAlgebra.add_associative _ _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl _) twoErrors)
  exact transitive premise (rationalLE_congr (.eqRefl _) read budget)

set_option maxHeartbeats 750000 in
/-- The original compact receiver accepts a comparison at extended
cutoffs on both sides. The stored plain cutoff and the fixed reflected
detector cutoff are both recovered at their original clocks. -/
theorem stored_compact_rows (P V A L N K S J d p q z T H : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) T)
    (hH : Γ ⊢[PRAAx] le one H) (precision : Γ ⊢[PRAAx] le H T)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (seam : Γ ⊢[PRAAx] (num 16*P)*A ≐ V)
    (conductor : Γ ⊢[PRAAx] le P (T*T))
    (lowCut : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (highCut : Γ ⊢[PRAAx] le (coefficientCutoff T) S)
    (extended : Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L (N+K) (S+J) d one p q zero zero z T (num 4*H)) :
    Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A L N S d one p q zero zero z T H := by
  have high := reflected_rows P V A L (N+K) S J d p q z T H large hH precision hP hA hV below seam conductor highCut extended
  exact stored_poisson_rows plainBody P V A L N K S d p q zero z T H large hH precision hA hV below seam conductor lowCut high

#print axioms stored_compact_rows

#print axioms reflected_order_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactReflectedTruncation
