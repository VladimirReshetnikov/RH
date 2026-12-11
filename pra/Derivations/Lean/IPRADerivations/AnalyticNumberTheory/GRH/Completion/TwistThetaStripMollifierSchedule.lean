import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialSlices
import IPRADerivations.Core.RewriteTactics

/-! Read the exact high-time count from an already computed complete right
suffix. This keeps its stored polynomial and final native address fixed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (coefficient)
open GaussianEuclideanDistanceName (fraction)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaLeftMellinFineCells (powerPrecision)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (mobiusBody mobius_unit_amplitudes)
open TwistThetaOrdinaryStripMollifierScore (ordinary_unmarked_mollifier_score)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice subst_originPolynomialSlice)
open TwistThetaStripMollifierLowGrid (lowCount)
open TwistThetaStripMollifierPolynomialCap (mollifierPolynomial time_one_address approximationCost polynomial_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def highLength (H K T R : PTm n) : PTm n := pred (monus H (R*lowCount K T))

/-- The exact full suffix has an initial `R*lowCount` rows below one and a
positive high segment. Its last exclusive address is unchanged. -/
theorem scheduled_cut_counts (H K T R : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (room : Γ ⊢[PRAAx] lt ((T*K)*R) H) :
    let p := R*lowCount K T
    let j := succ (highLength H K T R)
    Γ ⊢[PRAAx] (p+j ≐ H) ⋏ (pred ((T*K)*R)+j ≐ pred (K*R)+H) := by
  intro p j
  have count : Γ ⊢[PRAAx] le p ((T*K)*R) :=
    le_congr (by unfold p lowCount; ipra_ring) (by ipra_ring)
      (mul_le_mul_right (K*R) (Common.monus_le_self T one))
  have short := lt_of_le_of_lt count room
  have before := le_trans (le_succ_self p) short
  have hTail := Common.one_le_monus_of_lt p H short
  have hp : Γ ⊢[PRAAx] p+j ≐ H :=
    (congrAdd (.eqRefl p) (Common.pos_of_one_le hTail).eqSymm).eqTrans (eq_add_of_le before).eqSymm
  have endPoint := (congrAdd (time_one_address K T R hK hT hR).eqSymm (.eqRefl j)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] (pred (K*R)+p)+j ≐ pred (K*R)+(p+j)).eqTrans
      (congrAdd (.eqRefl _) hp))
  exact .andI hp endPoint

/-- The polynomial bounded by the strip norm is the original full suffix
with its computed high segment, evaluated at any common vertex. -/
theorem scheduled_mollifier_polynomial (f : PTm 2) (H N prime K T R j p x z M L r : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (room : Γ ⊢[PRAAx] lt ((T*K)*R) H) :
    Γ ⊢[PRAAx] mollifierPolynomial f (highLength H K T R) N prime K T R j p x z M L r ≐
      originPolynomialSlice f (pred (K*R)) H N prime ((T*K)*R) j p x z M L r := by
  unfold mollifierPolynomial
  ipra_congr (originPolynomialSlice f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl _, (scheduled_cut_counts H K T R hK hT hR room).andE₁,
      .eqRefl N,.eqRefl prime,.eqRefl _, .eqRefl j,.eqRefl p,.eqRefl x,.eqRefl z,.eqRefl M,.eqRefl L,.eqRefl r]
    using [subst_originPolynomialSlice]

/-- The original detector score bounds either stored polynomial suffix on
the same exact mesh from the detector start through the upper endpoint. -/
theorem scheduled_polynomial_bound (f : PTm 2) (H N prime K T R j p x z Hroot w W U B M L r pPower A : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one Hroot)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hPower : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w W B)
    (hStrip : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) U B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (lowClock : Γ ⊢[PRAAx] le r (powerPrecision T Hroot)) (highClock : Γ ⊢[PRAAx] le r pPower)
    (score : Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N prime K T R j p x z Hroot) (fraction two Hroot))
      (fraction A one)) :
    let V := (T*K)*R
    let start := pred (K*R)
    (Γ ⊢[PRAAx] le two V) → (Γ ⊢[PRAAx] lt V H) →
    (Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K T R) L) →
    (Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (start+H) V) L) →
    (Γ ⊢[PRAAx] le (start+H) (U*V)) → (Γ ⊢[PRAAx] le (approximationCost T U) (unit r)) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice f start H N prime V j p x z M L r)
      (centered (shifted w B) B)) (A+num 4) one) := by
  intro V start hV nonempty lowLogs highLogs room budget
  let J := highLength H K T R
  let point := centered (shifted w B) B
  have endPoint := (scheduled_cut_counts H K T R hK hT hR nonempty).andE₂
  have logRead : Γ ⊢[PRAAx] TwistThetaRightMellinPolynomial.logCap (pred V+succ J) V ≐
      TwistThetaRightMellinPolynomial.logCap (start+H) V := by
    ipra_congr (TwistThetaRightMellinPolynomial.logCap (var 0) (var 1) : PTm 2) with [endPoint, .eqRefl V]
      using [TwistThetaRightMellinPolynomial.subst_logCap]
  have norm := polynomial_bound f J N prime K T R j p x z Hroot w W U B M L r pPower A
    hN hK hT hR hj hH amp hV hPower hStrip right disk lowLogs
    (le_congr logRead.eqSymm (.eqRefl _) highLogs) lowClock highClock
    (le_congr endPoint.eqSymm (.eqRefl _) room) budget score
  have read := scheduled_mollifier_polynomial f H N prime K T R j p x z M L r hK hT hR nonempty
  exact bound_congr (evaluate_congr read (.eqRefl point)) (.eqRefl _) (.eqRefl _) norm

/-- Reuse the exact complete suffix length chosen for the ordinary right
product when bounding its stored Möbius polynomial throughout the strip. -/
theorem ordinary_scheduled_mollifier_bound
    (i q a k width s p₀ p z E R Hroot Htime w W U B M L r pPower : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one width) (hsize : Γ ⊢[PRAAx] le two (q*width))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*width) k))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le (num 4) Hroot)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k width) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k width) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k width s p₀ z)) ≐ zero)
    (hPower : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w W B)
    (hStrip : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) U B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (lowClock : Γ ⊢[PRAAx] le r (powerPrecision (pw (q*width) k) Hroot)) (highClock : Γ ⊢[PRAAx] le r pPower) :
    let T := pw (q*width) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let V := (T*K)*R
    let start := pred (K*R)
    let X := (q*width)*(q*width)
    (Γ ⊢[PRAAx] le two V) → (Γ ⊢[PRAAx] lt V Htime) →
    (Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K T R) L) →
    (Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (start+Htime) V) L) →
    (Γ ⊢[PRAAx] le (start+Htime) (U*V)) → (Γ ⊢[PRAAx] le (approximationCost T U) (unit r)) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice mobiusBody start Htime (N+E) i V one p zero z M L r)
      (centered (shifted w B) B)) (X+num 3) one) := by
  intro T N K V start X hV nonempty lowLogs highLogs room budget
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hN : Γ ⊢[PRAAx] le one (N+E) := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hK := mesh_factor_positive T N hT
  have hH₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hH
  have score := ordinary_unmarked_mollifier_score i q a k width s p₀ p z E R Hroot hq hW hsize large hR hH clock₀ clock off
  have norm := scheduled_polynomial_bound mobiusBody Htime (N+E) i K T R one p zero z Hroot w W U B M L r pPower
    (monus X one) hN hK hT hR (le_refl one) hH₁ (mobius_unit_amplitudes (N+E) zero)
    hPower hStrip right disk lowClock highClock score hV nonempty lowLogs highLogs room budget
  have hX : Γ ⊢[PRAAx] le one X := by ipra_pos with [hsize] using [X]
  have read : Γ ⊢[PRAAx] monus X one+num 4 ≐ X+num 3 :=
    (by ipra_ring : Γ ⊢[PRAAx] monus X one+num 4 ≐ (one+monus X one)+num 3).eqTrans
      (congrAdd (eq_add_of_le hX).eqSymm (.eqRefl (num 3)))
  exact bound_congr (.eqRefl _) read (.eqRefl _) norm

#print axioms ordinary_scheduled_mollifier_bound
#print axioms scheduled_polynomial_bound
#print axioms scheduled_mollifier_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierSchedule
