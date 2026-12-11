import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerExponentCompactBounds
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCompactGaussianTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalMajorants

/-! Transfer the compact reciprocal squared-norm estimate from an
arbitrarily extended plain cutoff to the exact stored coefficient count. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactPoissonTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalArithmetic (add multiply multiply_guard)
open RationalConvexClockRescale (fraction_rescale)
open RationalGaussianEmbedding (embed embed_multiply)
open TwistThetaCompactGaussianTail (cutoff_on_compact_window)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalOriginalMajorants (observationError poissonAt poissonRows subst_poissonRows subst_poissonAt)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst coefficientCutoff

/-- Multiplying the squared-norm comparison by U/V costs at most M
times its unweighted radius whenever U/V≤M. -/
theorem weighted_square_distance (z w U V M A B C D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D) (time : Γ ⊢[PRAAx] le U (M*V))
    (hz : Γ ⊢[PRAAx] bounded z A one) (hw : Γ ⊢[PRAAx] bounded w B one)
    (near : Γ ⊢[PRAAx] distanceBounded z w C D) :
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z U V)) (embed (weightedNorm w U V)) (M*((A+B)*C)) D := by
  let weight := embed (fraction U V)
  have weightCap := bound_congr (GaussianEulerDecayOrder.fraction_embedding U V hV).eqSymm (.eqRefl M) (.eqRefl one)
    (GaussianEulerExponentCompactBounds.fraction_bound U V M hV time)
  have read (v : PTm n) :
      Γ ⊢[PRAAx] GaussianRationalHorner.qmul weight (GaussianRationalNormSquareTransport.value v) ≐
        embed (weightedNorm v U V) :=
    (qmul_congr (.eqRefl weight) (GaussianRationalNormSquareTransport.actual_squared_norm v)).eqTrans
      (embed_multiply (fraction U V) (qnormSq v)).eqSymm
  exact distance_congr (read z) (read w) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD weightCap (GaussianRationalNormSquareTransport.distance z w A B C D hD hz hw near))

theorem squared_order_of_distance (z w U V E F : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z U V)) (embed (weightedNorm w U V)) E F) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm z U V) (add (weightedNorm w U V) (fraction E F)) := by
  have read (v : PTm n) : Γ ⊢[PRAAx] fstT (embed (weightedNorm v U V)) ≐ weightedNorm v U V :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (multiply_guard (fraction U V) (qnormSq v)))
  have delta := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hF near
  have bound := RationalValueBounds.upper_of_radius _ _ _ _ delta
  exact RationalConvexEndpointBudget.order_of_upper _ _ _ _ hF
    (RationalValueBounds.upper_congr (read z) (read w) (.eqRefl _) (.eqRefl _) bound)

set_option maxHeartbeats 600000 in
/-- A compact-window comparison at the extended plain cutoff transfers
to the exact stored cutoff. The two estimates each spend half of the
original reciprocal observation error. -/
theorem stored_plain_comparison (N L d U V P T H p z W : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) T) (hH : Γ ⊢[PRAAx] le one H) (precision : Γ ⊢[PRAAx] le H T)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V)
    (conductor : Γ ⊢[PRAAx] le P (T*T)) (start : Γ ⊢[PRAAx] le V ((num 16*P)*U))
    (cut : Γ ⊢[PRAAx] le (coefficientCutoff T) N) :
    let C := (T*T)*(num 4*(H*H))
    let full := thetaSum plainBody (N+L) d U V one p zero z
    let short := thetaSum plainBody N d U V one p zero z
    (Γ ⊢[PRAAx] rationalLE (weightedNorm full U V) (add W (fraction one C))) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm short U V) (add W (observationError T H))) := by
  intro C full short comparison
  let D := pw T (num 8)
  let M := num 48*(T*T)
  have ht : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le ht (num 8)
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos with [ht, hH] using [C]
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos with [ht] using [coefficientCutoff]) cut
  have cutoff := cutoff_on_compact_window plainBody N L d U V P T p zero z ht hU hV conductor start cut
    (plain_unit_amplitudes (N+L) zero)
  have cap (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
      Γ ⊢[PRAAx] bounded (thetaSum plainBody A d U V one p zero z) M one := by
    have scaled : Γ ⊢[PRAAx] le (num 3*V) (M*U) := by
      have read : Γ ⊢[PRAAx] num 3*((num 16*(T*T))*U) ≐ M*U := by unfold M; ipra_ring
      exact le_congr (.eqRefl _) read (mul_le_mul_left (num 3)
        (le_trans start (mul_le_mul_right U (mul_le_mul_left (num 16) conductor))))
    exact bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) scaled)
      (theta_origin_bound plainBody A d U V one p zero z hA hU hV (le_refl one) (plain_unit_amplitudes A zero))
  have close := weighted_square_distance short full U V one M M one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm time) (cap N hN) (cap (N+L) (le_trans hN (le_add_right N L)))
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hD cutoff)
  have near := distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) close
  have paid : Γ ⊢[PRAAx] le (((M+M)*one)*C) (one*D) := by
    have grow : Γ ⊢[PRAAx] le (num 384) (T*T) :=
      le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 384) (num 48*num 48)) (sq_le_sq large)
    have budget : Γ ⊢[PRAAx] le (num 384*(T*T)*(T*T)*(H*H)) ((T*T)*(T*T)*(T*T)*(T*T)) :=
      Common.mul_le_mul (mul_le_mul_right (T*T) (mul_le_mul_right (T*T) grow)) (sq_le_sq precision)
    exact le_congr (by unfold M C; ipra_ring) (by unfold D; ipra_pow_eq) budget
  have shortOrder := squared_order_of_distance short full U V one C hC
    (distance_radius_mono _ _ _ _ _ _ hD hC paid near)
  have fullOrder := transitive shortOrder
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ comparison (reflexive (fraction one C)))
  let E := (T*T)*(two*(H*H))
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [ht, hH] using [E]
  have ratio : Γ ⊢[PRAAx] fraction two C ≐ observationError T H := by
    have read : Γ ⊢[PRAAx] fraction two C ≐ fraction (one*two) (E*two) := by
      ipra_congr (fraction (var 0) (var 1) : PTm 2) with [(one_mul two).eqSymm, (by unfold C E; ipra_ring)]
    exact read.eqTrans (fraction_rescale one E two hE Common.one_le_two)
  have sum := CountedDiskDyadicLog.same_fraction_add one one C hC
  have twoRead : Γ ⊢[PRAAx] fraction (one+one) C ≐ fraction two C := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [(by ipra_ring), .eqRefl C]
  have addRead : Γ ⊢[PRAAx] add (add W (fraction one C)) (fraction one C) ≐
      add W (observationError T H) := by
    refine (RationalAlgebra.add_associative _ _ _).eqTrans ?_
    ipra_congr (add (var 0) (var 1) : PTm 2) with [.eqRefl W, sum.eqTrans (twoRead.eqTrans ratio)]
  exact rationalLE_congr (.eqRefl _) addRead fullOrder

#print axioms stored_plain_comparison

set_option maxHeartbeats 800000 in
/-- A compact comparison for a larger plain coefficient cutoff, with
room in the squared-norm error, gives the exact uniform stored rows. -/
theorem stored_poisson_rows (g : PTm 2) (P V A L N K S d p q y z T H : PTm n)
    (large : Γ ⊢[PRAAx] le (num 48) T) (hH : Γ ⊢[PRAAx] le one H) (precision : Γ ⊢[PRAAx] le H T)
    (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (seam : Γ ⊢[PRAAx] (num 16*P)*A ≐ V)
    (conductor : Γ ⊢[PRAAx] le P (T*T)) (cut : Γ ⊢[PRAAx] le (coefficientCutoff T) N)
    (extended : Γ ⊢[PRAAx] poissonRows plainBody g P V A L (N+K) S d one p q zero y z T (two*H)) :
    Γ ⊢[PRAAx] poissonRows plainBody g P V A L N S d one p q zero y z T H := by
  unfold poissonRows
  ipra_enter [hi] with [large, hH, precision, hA, hV, below, seam, conductor, cut, extended]
    using [subst_poissonRows, subst_coefficientCutoff]
  ipra_scope i sh Δ
  let b := timeIndex (sh A) (sh L) i
  let low := thetaSum plainBody (sh N+sh K) (succ (sh d)) b (sh V) one (sh p) zero (sh z)
  let high := thetaSum g (sh S) (succ (sh d)) (sh V) (sh P*b) one (sh q) (sh y) (sh z)
  let W := weightedNorm high (sh V) (sh P*b)
  have ht : Δ ⊢[PRAAx] le one (sh T) := le_trans (by ipra_le!) large
  have left : Δ ⊢[PRAAx] le (sh A) b := le_add_right _ _
  have hb := le_trans hA left
  have room : Δ ⊢[PRAAx] le (b*sh T) (sh V) :=
    le_trans (mul_le_mul_right (sh T) (add_le_add_left (sh A) (Common.monus_le_self (sh L) i))) below
  have time : Δ ⊢[PRAAx] le b (sh V) :=
    le_trans (le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b ht)) room
  have start : Δ ⊢[PRAAx] le (sh V) ((num 16*sh P)*b) :=
    le_congr seam (.eqRefl _) (mul_le_mul_left (num 16*sh P) left)
  have input : Δ ⊢[PRAAx] poissonRows plainBody g (sh P) (sh V) (sh A) (sh L) (sh N+sh K)
      (sh S) (sh d) one (sh p) (sh q) zero (sh y) (sh z) (sh T) (two*sh H) := extended
  ipra_specialize input at i as premise with [hi] using [subst_poissonAt]
  let C := (sh T*sh T)*(num 4*(sh H*sh H))
  let F := (sh T*sh T)*(two*((two*sh H)*(two*sh H)))
  have hTT := positive_product _ _ ht ht
  have hHH := positive_product _ _ hH hH
  have hScaled := positive_product _ _ Common.one_le_two hH
  have hC : Δ ⊢[PRAAx] le one C :=
    positive_product _ _ hTT (positive_product _ _ (by ipra_pos) hHH)
  have hF : Δ ⊢[PRAAx] le one F :=
    positive_product _ _ hTT (positive_product _ _ Common.one_le_two (positive_product _ _ hScaled hScaled))
  have error : Δ ⊢[PRAAx] rationalLE (observationError (sh T) (two*sh H)) (fraction one C) := by
    change Δ ⊢[PRAAx] rationalLE (fraction one F) (fraction one C)
    exact fraction_order one F one C hF hC (by ipra_le! using [C, F])
  have compare : Δ ⊢[PRAAx] rationalLE (weightedNorm low b (sh V)) (add W (fraction one C)) :=
    transitive premise (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive W) error)
  exact (stored_plain_comparison (sh N) (sh K) (succ (sh d)) b (sh V) (sh P) (sh T) (sh H) (sh p) (sh z) W
    large hH precision hb hV time conductor start cut) compare

#print axioms stored_poisson_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactPoissonTruncation
