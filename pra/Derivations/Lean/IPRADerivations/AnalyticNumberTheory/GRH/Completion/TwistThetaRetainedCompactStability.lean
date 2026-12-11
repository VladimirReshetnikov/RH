import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCompactGaussianTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPointwisePoisson

/-! Restore both the original compact detector cutoff and the original
Gaussian clock. The two changes cost one observation error at the
doubled precision, for either parity and any unit amplitudes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open RationalGaussianEmbedding (embed)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCompactGaussianTail (cutoff_on_compact_window_at_parity)
open TwistThetaCompactPoissonTruncation (weighted_square_distance)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaOrdinaryPoissonClock (original_theta_clock_distance)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (T : PTm n) : PTm n := num 48*(T*T)
def budget (T H : PTm n) : PTm n := (T*T)*(num 16*(H*H))
def cost (W N T H : PTm n) : PTm n :=
  let M := radius T
  W*((M+M)*(num 32*(N*N)))*budget T H

ipra_subst radius
ipra_subst budget
ipra_subst cost

private theorem tail_paid (W T H : PTm n)
    (large : Γ ⊢[PRAAx] le (num 128) T) (small : Γ ⊢[PRAAx] le H (num 64))
    (width : Γ ⊢[PRAAx] le W (num 16)) :
    let M := radius T
    Γ ⊢[PRAAx] le (W*((M+M)*one)*budget T H) (one*pw T (num 8)) := by
  intro M
  have scale := sq_le_sq (sq_le_sq large)
  have all : Γ ⊢[PRAAx] le (W*(H*H)) (num 16*(num 64*num 64)) :=
    Common.mul_le_mul width (sq_le_sq small)
  have factor : Γ ⊢[PRAAx] le (num 1536*(W*(H*H))) ((T*T)*(T*T)) :=
    le_trans (mul_le_mul_left _ all) (le_trans (by ipra_le!) scale)
  exact le_congr (by unfold M radius budget; ipra_ring) (by ipra_pow_eq)
    (mul_le_mul_right ((T*T)*(T*T)) factor)

/-- The coefficient cutoff and the clock payment refer only to N.
There is no dependence on the later suffix length or observation. -/
theorem weighted_change (f : PTm 2) (N L d U V P T H W k p q x z : PTm n)
    (large : Γ ⊢[PRAAx] le (num 128) T) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] le H (num 64)) (hk : Γ ⊢[PRAAx] le k one)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (conductor : Γ ⊢[PRAAx] le P (T*T)) (start : Γ ⊢[PRAAx] le V ((num 16*P)*U))
    (width : Γ ⊢[PRAAx] le W (num 16)) (time : Γ ⊢[PRAAx] le U (W*V))
    (cut : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (paid : Γ ⊢[PRAAx] le (cost W N T H) (unit p))
    (late : Γ ⊢[PRAAx] le p q) (front : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (long : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    let low := thetaSum f N d U V k p x z
    let high := thetaSum f (N+L) d U V k q x z
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm low U V)) (embed (weightedNorm high U V))
      one (reserve T H) := by
  intro low high
  let M := radius T
  let E := budget T H
  let mid := thetaSum f N d U V k q x z
  have ht : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [ht, hH] using [E, budget]
  have hR : Γ ⊢[PRAAx] le one (reserve T H) := by ipra_pos with [ht, hH] using [reserve]
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos with [ht] using [coefficientCutoff]) cut
  have scaled : Γ ⊢[PRAAx] le (num 3*V) (M*U) :=
    le_congr (.eqRefl _) (by unfold M radius; ipra_ring) (mul_le_mul_left (num 3)
      (le_trans start (mul_le_mul_right U (mul_le_mul_left (num 16) conductor))))
  have cap (A r : PTm n) (hA : Γ ⊢[PRAAx] le one A) (coef : Γ ⊢[PRAAx] unitAmplitudes f A x) :
      Γ ⊢[PRAAx] bounded (thetaSum f A d U V k r x z) M one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) scaled)
      (theta_origin_bound f A d U V k r x z hA hU hV hk coef)
  have change := original_theta_clock_distance f N d U V k p q x z hN hV hk
    (le_trans time (mul_le_mul_right V width)) late front
  have first := weighted_square_distance low mid U V W M M (num 32*(N*N)) (unit p)
    hV (unit_positive p) time (cap N p hN front) (cap N q hN front) change
  have clock := distance_radius_mono _ _ _ _ one E (unit_positive p) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) first
  have hD := pw_one_le ht (num 8)
  have tail := cutoff_on_compact_window_at_parity f N L d U V P T k q x z ht hU hV conductor start cut hk long
  have second := weighted_square_distance high mid U V W M M one (pw T (num 8)) hV hD time
    (cap (N+L) q (le_trans hN (le_add_right _ _)) long) (cap N q hN front) tail
  have suffix := distance_radius_mono _ _ _ _ one E hD hE (tail_paid W T H large small width) second
  exact distance_radius_mono _ _ _ _ _ _ hE hR (by ipra_le! using [E, budget, reserve])
    (distance_triangle_same _ _ _ _ _ _ hE clock (distance_symmetric _ _ _ _ hE suffix))

#print axioms weighted_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactStability
