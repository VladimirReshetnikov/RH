import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostSchedule
import IPRADerivations.Foundations.PowerTactics

/-!
# The bit length of the head cutoff, and the room in the head precision

`StageOneOverlapClassSum` fixes from a requested precision `r` and the denominator `b` the name
clock `s = nameClock r b`, the cutoff `X = headCutoff r b` and the precision
`p = headPrecision r b`. The twisted class sum needs a column precision `s'` with
`2^{s'} ≥ C·X·binaryLength X` and `2·s' + const ≤ p` (the twist phase clock is `2s' + const`).
Since `p` contains the bit length of `2^r·X·(X+1)·binaryLength X`, both conditions can be met once
`binaryLength X` is at most `2^s` times a constant of `b`. This module proves that upper bound and
the lower bound of `p` that is used against it.

With `R = 2b`, `A = 17R`, `λ = lowerDen b`, the cutoff is
`X = 2^{H·R}·2^{L·R} + 2^{t₀·b} + 2^{t₁·2b}`, where `H` and `L` are the high and low scales of the
hyperbola threshold at accuracy `8λ·2^r`, and `t_k = s + 1 + 4·strideBudget k b`.

* `high_scale_le`: `H ≤ highConst b + r`; `low_scale_le`: `L ≤ lowConst b + (H·R + r)`
  (`highConst`, `lowConst` are bit lengths of explicit constants of `b`).
* `cutoff_power`: `X ≤ 2^{(H·R + L·R) + (t₀·b + t₁·2b) + 2}`.
* `cutoff_bits`: `binaryLength X ≤ (s + 1)·cutoffSlope b` (`cutoffSlope` an explicit program of
  `b`); with `r ≤ s` (`name_clock_later`).
* `cutoff_two`: `2 ≤ X` for `b ≥ 1`.
* `unit_length_double`: `2^{binaryLength a} ≤ 2a` for `a ≥ 1`.
* `precision_room`: `(s+1) + (s+1) + (binaryLength X + binaryLength X + r) ≤ p` for `b ≥ 1`: the
  two observation clocks of `p` each contain `s + 1`, and its last term is the bit length of
  `4·2^r·λ·coefficientCost X ≥ 2^r·(2X)²`.

Not proved here: nothing is open; each statement is derived from its listed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow)
open GaussianDyadicRowTail (cutoff)
open RawCharacterFractionalLogWeight (stride)
open RawCharacterFractionalLogTail (stage strideBudget)
open StageOneOverlapClassSum (headCutoff headPrecision nameClock)
open MellinCostSchedule (le_binary_length pays lower_den_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants of the hyperbola threshold -/

/-- The bit length of the constant factor of the high scale. -/
def highConst (b : PTm n) : PTm n :=
  binaryLength (num 8*RetainedEulerQuotientSchedule.lowerDen b*
    (two*((stride one b*num 17)*(two*GaussianDyadicPrefixBounds.cap (stride one b*num 17) (stride one b))*
      unit (stride one b))))

/-- The bit length of the constant factor of the low scale. -/
def lowConst (b : PTm n) : PTm n :=
  binaryLength (num 8*RetainedEulerQuotientSchedule.lowerDen b*
    ((stride one b*num 17)*(num 4*((stride one b*num 17)*unit (stride one b)))))

/-- The slope of the bit length of the head cutoff in `s + 1`. -/
def cutoffSlope (b : PTm n) : PTm n :=
  (highConst b+lowConst b+two+(highConst b+one)*stride one b)*stride one b+
    (one+num 4*strideBudget zero b)*stride zero b+(one+num 4*strideBudget one b)*stride one b+two

/-- The high scale of the head threshold. -/
abbrev highScale (r b : PTm n) : PTm n :=
  GaussianDyadicHyperbolaTail.highScaleAt (stride one b) (stride one b*num 17) (stride one b*num 17)
    (RetainedEulerQuotientSchedule.accuracy b (unit r))

/-- The low scale of the head threshold. -/
abbrev lowScale (r b : PTm n) : PTm n :=
  GaussianDyadicHyperbolaTail.lowScaleAt (stride one b) (stride one b*num 17) (stride one b*num 17)
    (RetainedEulerQuotientSchedule.accuracy b (unit r))

theorem high_scale_le (r b : PTm n) : Γ ⊢[PRAAx] le (highScale r b) (highConst b+r) := by
  let Y := two*((stride one b*num 17)*(two*GaussianDyadicPrefixBounds.cap (stride one b*num 17) (stride one b))*
      unit (stride one b))
  have e : Γ ⊢[PRAAx] (num 8*RetainedEulerQuotientSchedule.lowerDen b*Y)*unit r ≐
      RetainedEulerQuotientSchedule.accuracy b (unit r)*Y := by
    unfold RetainedEulerQuotientSchedule.accuracy
    ipra_ring
  exact binary_length_le_of_le_pow _ _ (le_congr e (.eqRefl _) (pays _ r))

theorem low_scale_le (r b : PTm n) :
    Γ ⊢[PRAAx] le (lowScale r b) (lowConst b+(highScale r b*stride one b+r)) := by
  let R := stride one b
  let H := highScale r b
  let Y := (R*num 17)*(num 4*((R*num 17)*unit R))
  have e1 : Γ ⊢[PRAAx] (num 8*RetainedEulerQuotientSchedule.lowerDen b*Y)*(unit (H*R)*unit r) ≐
      RetainedEulerQuotientSchedule.accuracy b (unit r)*(unit (H*R)*Y) := by
    unfold RetainedEulerQuotientSchedule.accuracy
    ipra_ring
  have e : Γ ⊢[PRAAx] (num 8*RetainedEulerQuotientSchedule.lowerDen b*Y)*unit (H*R+r) ≐
      RetainedEulerQuotientSchedule.accuracy b (unit r)*(unit (H*R)*Y) :=
    (congrMul (.eqRefl _) (pw_add two (H*R) r)).eqTrans e1
  exact binary_length_le_of_le_pow _ _ (le_congr e (.eqRefl _) (pays _ (H*R+r)))

/-! ### The cutoff as a power of two -/

private theorem three_le {x y z U : PTm n} (hx : Γ ⊢[PRAAx] le x U) (hy : Γ ⊢[PRAAx] le y U)
    (hz : Γ ⊢[PRAAx] le z U) : Γ ⊢[PRAAx] le (x+(y+z)) (U*num 4) := by
  ipra_le! with [hx, hy, hz]

/-- The head cutoff is at most `2^{(H·R + L·R) + (t₀·b + t₁·2b) + 2}`. -/
theorem cutoff_power (r b : PTm n) :
    Γ ⊢[PRAAx] le (headCutoff r b)
      (unit (((highScale r b*stride one b+lowScale r b*stride one b)+
        (RawCharacterFractionalLogName.tailIndex (nameClock r b) zero b*stride zero b+
          RawCharacterFractionalLogName.tailIndex (nameClock r b) one b*stride one b))+two)) := by
  let s := nameClock r b
  let R := stride one b
  let a := highScale r b*R+lowScale r b*R
  let c₀ := RawCharacterFractionalLogName.tailIndex s zero b*stride zero b
  let c₁ := RawCharacterFractionalLogName.tailIndex s one b*stride one b
  let e := a+(c₀+c₁)
  have thr : Γ ⊢[PRAAx] RetainedVaryingEulerProduct.threshold b (RetainedEulerQuotientSchedule.accuracy b (unit r)) ≐
      unit a := (pw_add two (highScale r b*R) (lowScale r b*R)).eqSymm
  have hx : Γ ⊢[PRAAx] le (RetainedVaryingEulerProduct.threshold b (RetainedEulerQuotientSchedule.accuracy b (unit r)))
      (unit e) := le_congr thr.eqSymm (.eqRefl _) (unit_monotone (le_add_right a (c₀+c₁)))
  have hy : Γ ⊢[PRAAx] le (stage (RawCharacterFractionalLogName.tailIndex s zero b) zero b) (unit e) :=
    unit_monotone (le_trans (le_add_right c₀ c₁) (le_add_left _ a))
  have hz : Γ ⊢[PRAAx] le (stage (RawCharacterFractionalLogName.tailIndex s one b) one b) (unit e) :=
    unit_monotone (le_trans (le_add_left c₁ c₀) (le_add_left _ a))
  have h4 : Γ ⊢[PRAAx] unit (e+two) ≐ unit e*num 4 :=
    (pw_add two e two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
  exact le_congr (.eqRefl _) h4.eqSymm (three_le hx hy hz)

/-- The requested precision is below the name clock. -/
theorem name_clock_later (r b : PTm n) : Γ ⊢[PRAAx] le r (nameClock r b) := by
  have h1 : Γ ⊢[PRAAx] le r (StageOneOverlapLogDerivative.progressionPrecision r b) :=
    le_trans (le_add_right r (binaryLength (StageOneOverlapLogDerivative.comparisonCost b))) (le_add_right _ (num 4))
  exact le_trans h1 (RetainedEulerQuotientSchedule.observation_later _ _ _)

private theorem slope_poly (H L h y r s R b₀ b₁ t₀ t₁ : PTm n)
    (hH : Γ ⊢[PRAAx] le H (h+r)) (hL : Γ ⊢[PRAAx] le L (y+(H*R+r))) (hr : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (((H*R+L*R)+((succ s+num 4*b₀)*t₀+(succ s+num 4*b₁)*t₁))+two)
      (succ s*((h+y+two+(h+one)*R)*R+(one+num 4*b₀)*t₀+(one+num 4*b₁)*t₁+two)) := by
  have hHR : Γ ⊢[PRAAx] le (H*R) ((h+r)*R) := mul_le_mul_right R hH
  have hrR : Γ ⊢[PRAAx] le (r*R) (s*R) := mul_le_mul_right R hr
  have a1 : Γ ⊢[PRAAx] le (H+L) ((h+y+(succ s+succ s))+(h+succ s)*R) := by
    ipra_le! with [hH, hL, hHR, hr, hrR]
  have a2 : Γ ⊢[PRAAx] le ((H+L)*R) (((h+y+(succ s+succ s))+(h+succ s)*R)*R) := mul_le_mul_right R a1
  ipra_le! with [a2]

/-- **The bit length of the head cutoff.** `binaryLength X ≤ (s + 1)·cutoffSlope b`. -/
theorem cutoff_bits (r b : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (headCutoff r b)) (succ (nameClock r b)*cutoffSlope b) := by
  let s := nameClock r b
  let R := stride one b
  have hH := high_scale_le (Γ := Γ) r b
  have hL := low_scale_le (Γ := Γ) r b
  have poly := slope_poly (highScale r b) (lowScale r b) (highConst b) (lowConst b) r s R
    (strideBudget zero b) (strideBudget one b) (stride zero b) (stride one b) hH hL (name_clock_later r b)
  exact le_trans (binary_length_le_of_le_pow _ _ (cutoff_power r b)) poly

/-- The head cutoff is at least `2`. -/
theorem cutoff_two (r b : PTm n) (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] le (unit one) (headCutoff r b) := by
  let s := nameClock r b
  let t := RawCharacterFractionalLogName.tailIndex s one b
  have ht : Γ ⊢[PRAAx] le one t := le_trans (Common.one_le_succ s) (le_add_right _ _)
  have hR : Γ ⊢[PRAAx] le one (stride one b) := positive_product _ _ (Common.one_le_succ one) hb
  have h1 : Γ ⊢[PRAAx] le (unit one) (stage t one b) := unit_monotone (positive_product _ _ ht hR)
  exact le_trans h1 (le_trans (le_add_left _ (stage (RawCharacterFractionalLogName.tailIndex s zero b) zero b))
    (le_add_left _ _))

/-! ### The room in the head precision -/

/-- `2^{binaryLength a} ≤ 2a` for `a ≥ 1`. -/
theorem unit_length_double (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (unit (binaryLength a)) (two*a) := by
  refine .orE (zero_or_succ (binaryLength a)) ?_ ?_
  · let Δ := (binaryLength a ≐ zero) :: Γ
    have U : Δ ⊢[PRAAx] unit (binaryLength a) ≐ one :=
      (congrAp2 powF (Prf.hyp0 : Δ ⊢[PRAAx] binaryLength a ≐ zero) (.eqRefl _)).eqTrans (pw_zero two)
    have ha' : Δ ⊢[PRAAx] le one a := ha.wk
    have h2 : Δ ⊢[PRAAx] le one (two*a) := by ipra_le! with [ha']
    exact le_congr U.eqSymm (.eqRefl _) h2
  · let k := pred (binaryLength a)
    let Δ := (binaryLength a ≐ succ k) :: Γ
    have hB : Δ ⊢[PRAAx] binaryLength a ≐ succ k := Prf.hyp0
    have hk : Δ ⊢[PRAAx] lt k (binaryLength a) := le_congr (.eqRefl _) hB.eqSymm (le_refl (succ k))
    have small : Δ ⊢[PRAAx] lt (pw two k) a :=
      .orE (lt_or_le (pw two k) a) Prf.hyp0 (.botE _ (.impE (binary_length_minimal a k hk.wk) Prf.hyp0))
    have U : Δ ⊢[PRAAx] unit (binaryLength a) ≐ pw two k*two :=
      (congrAp2 powF hB (.eqRefl _)).eqTrans (pw_succ two k)
    have h2 : Δ ⊢[PRAAx] le (pw two k*two) (two*a) := by ipra_le! with [small]
    exact le_congr U.eqSymm (.eqRefl _) h2

private theorem square_room {u X ur l B sc lg : PTm n} (hu : Γ ⊢[PRAAx] le u (two*X))
    (hl : Γ ⊢[PRAAx] le one l) (hB : Γ ⊢[PRAAx] le one B) (hsc : Γ ⊢[PRAAx] le one sc) :
    Γ ⊢[PRAAx] le (u*u*ur) (num 4*ur*l*(X*(succ X*(B*sc)+lg))) := by
  have p1 : Γ ⊢[PRAAx] le (u*u) ((two*X)*(two*X)) := Common.mul_le_mul hu hu
  have p2 : Γ ⊢[PRAAx] le X (succ X*(B*sc)+lg) :=
    le_trans (le_succ_self X) (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (succ X) (positive_product _ _ hB hsc))) (le_add_right _ _))
  have p3 : Γ ⊢[PRAAx] le (X*X) (l*(X*(succ X*(B*sc)+lg))) :=
    le_trans (mul_le_mul_left X p2) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hl))
  have q1 : Γ ⊢[PRAAx] le ((u*u)*ur) (((two*X)*(two*X))*ur) := mul_le_mul_right ur p1
  have q3 : Γ ⊢[PRAAx] le ((num 4*ur)*(X*X)) ((num 4*ur)*(l*(X*(succ X*(B*sc)+lg)))) := mul_le_mul_left _ p3
  have e1 : Γ ⊢[PRAAx] ((two*X)*(two*X))*ur ≐ (num 4*ur)*(X*X) := by ipra_ring
  have e2 : Γ ⊢[PRAAx] (num 4*ur)*(l*(X*(succ X*(B*sc)+lg))) ≐ num 4*ur*l*(X*(succ X*(B*sc)+lg)) := by ipra_ring
  exact le_trans q1 (le_congr e1.eqSymm e2 q3)

/-- **Room in the head precision.** `2(s+1) + 2·binaryLength X + r ≤ p`. -/
theorem precision_room (r b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le ((succ (nameClock r b)+succ (nameClock r b))+
      ((binaryLength (headCutoff r b)+binaryLength (headCutoff r b))+r)) (headPrecision r b) := by
  let s := nameClock r b
  let X := headCutoff r b
  let B := binaryLength X
  let lam := RetainedEulerQuotientSchedule.lowerDen b
  let M := num 4*unit r*lam*RetainedEulerQuotientSchedule.coefficientCost X
  have h2X : Γ ⊢[PRAAx] le (unit one) X := cutoff_two r b hb
  have hX : Γ ⊢[PRAAx] le one X := le_trans (unit_positive one) h2X
  have hB : Γ ⊢[PRAAx] le one B := le_binary_length one X h2X
  have hsc : Γ ⊢[PRAAx] le one (ChangedLevelPrimeFactor.sampleCost : PTm n) :=
    le_trans (positive_product _ _ (pw_one_le (Common.one_le_succ (num 2)) (num 8)) (Common.one_le_succ (num 315)))
      (le_add_left _ _)
  have sq := square_room (ur := unit r) (lg := RetainedVaryingEulerCoefficient.logError X)
    (unit_length_double X hX) (lower_den_positive b) hB hsc
  have eU : Γ ⊢[PRAAx] unit B*unit B*unit r ≐ unit ((B+B)+r) :=
    (congrMul (pw_add two B B).eqSymm (.eqRefl _)).eqTrans (pw_add two (B+B) r).eqSymm
  have hM : Γ ⊢[PRAAx] le ((B+B)+r) (binaryLength M) := le_binary_length _ M (le_congr eU (.eqRefl _) sq)
  have hO : Γ ⊢[PRAAx] le (succ s+succ s)
      (RawCharacterFractionalLogName.observationClock s zero b+RawCharacterFractionalLogName.observationClock s one b) :=
    add_le_add₂ (le_add_right _ _) (le_add_right _ _)
  exact le_trans (add_le_add₂ hO hM) (le_add_left _ (num 7))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleCutoff
