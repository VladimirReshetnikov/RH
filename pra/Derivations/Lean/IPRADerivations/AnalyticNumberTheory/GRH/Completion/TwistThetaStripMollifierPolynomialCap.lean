import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierHighCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierHighPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowGrid
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The detector score bounds the stored mollifier polynomial throughout
its literal strip by splitting the same sampled integral at time one. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierPolynomialCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient)
open GaussianEuclideanDistanceName (fraction)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (evaluate qadd positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice origin_polynomial_slice_split compact_prefix_slice_evaluation)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision)
open TwistThetaMellinAffinePower (centered)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaStripMollifierLowGrid (lowGrid lowCount low_count_endpoint low_grid_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The last low panel and the first high row adjoin without omitting or
counting twice the exact time-one address. -/
theorem time_one_address (K T R : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) : Γ ⊢[PRAAx] pred (K*R)+R*lowCount K T ≐ pred ((T*K)*R) := by
  let V := (T*K)*R
  let start := pred (K*R)
  let count := R*lowCount K T
  have first := Common.pos_of_one_le (positive_product _ _ hK hR)
  have last := Common.pos_of_one_le (positive_product _ _ (positive_product _ _ hT hK) hR)
  have exactTime := (congrAdd first.eqSymm (.eqRefl count)).eqTrans
    ((by dsimp only [count]; ipra_ring : Γ ⊢[PRAAx] K*R+count ≐ (K+lowCount K T)*R).eqTrans
      (congrMul (low_count_endpoint K T hT).andE₁ (.eqRefl R)))
  exact succ_inj ((succ_add start count).eqSymm.eqTrans (exactTime.eqTrans last))

def mollifierPolynomial (f : PTm 2) (J N prime K T R j p x z M L r : PTm n) : PTm n :=
  originPolynomialSlice f (pred (K*R)) (R*lowCount K T+succ J) N prime ((T*K)*R) j p x z M L r

def approximationCost (T U : PTm n) : PTm n :=
  num 80*thetaRadius T+U*((num 7+num 10*U)*two)

/-- The original folded polynomial on the strip is at most the paid low
score, the high-time estimate, and one unit of sampled-power error. -/
theorem polynomial_bound (f : PTm 2) (J N prime K T R j p x z H w W U B M L r q A : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hV : Γ ⊢[PRAAx] le two ((T*K)*R))
    (hW : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w W B)
    (hZ : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) U B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (lowLogs : Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K T R) L)
    (highLogs : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (pred ((T*K)*R)+succ J) ((T*K)*R)) L)
    (lowClock : Γ ⊢[PRAAx] le r (powerPrecision T H)) (highClock : Γ ⊢[PRAAx] le r q)
    (room : Γ ⊢[PRAAx] le (pred ((T*K)*R)+succ J) (U*((T*K)*R)))
    (budget : Γ ⊢[PRAAx] le (approximationCost T U) (unit r))
    (score : Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N prime K T R j p x z H) (fraction two H)) (fraction A one)) :
    Γ ⊢[PRAAx] bounded (evaluate (mollifierPolynomial f J N prime K T R j p x z M L r)
      (centered (shifted w B) B)) (A+num 4) one := by
  let V := (T*K)*R
  let b := pred (K*R)
  let c := R*lowCount K T
  let s := pred V
  let tailCount := succ J
  let point := centered (shifted w B) B
  let result := evaluate (mollifierPolynomial f J N prime K T R j p x z M L r) point
  let C := approximationCost T U
  let D := unit r
  let Q := U*((num 7+num 10*U)*two)
  let down := lowGrid f N prime K T R j p x z H (shifted w B) B
  let up := mollifierGrid f gridPhase s tailCount N (succ prime) V j p x z (gridData q w B V)
  let a := qadd down up
  have hV₁ := le_trans Common.one_le_two hV
  have hD := unit_positive (Γ := Γ) r
  have bLow := low_grid_bound f N prime K T R j p x z H (shifted w B) U B A one
    hN hK hT hR hj amp hH hZ (le_refl one) score
  have bHigh := TwistThetaStripMollifierHighCut.inclusive_high_bound f J N (succ prime) V j p x z q w W B
    hN hV hj amp hW right
  have raw : Γ ⊢[PRAAx] bounded a (A+num 3) one := GaussianRationalPowerDifference.bounded_sum_one bLow bHigh
  have low := TwistThetaLeftMellinPolynomialGrid.grid_prefix_polynomial_distance f (lowCount K T) N prime K T R j p x z H
    (shifted w B) B M L r (low_count_endpoint K T hT).andE₂ hN hK hT hR hj amp hW.andE₁ disk lowLogs lowClock
  have lowSlice := compact_prefix_slice_evaluation f c N prime K T R j p x z M L r point hK hR
  have lo := distance_congr (.eqRefl _) lowSlice.eqSymm (.eqRefl _) (.eqRefl _) low
  have firstHigh : Γ ⊢[PRAAx] le V (succ s) := le_congr (Common.pos_of_one_le hV₁).eqSymm (.eqRefl _) (le_refl _)
  have hi := TwistThetaStripMollifierHighPolynomial.high_polynomial_distance f s tailCount N prime V j p x z q w W B M L r U
    hN hV₁ hj amp hW right disk highLogs highClock firstHigh room
  have length : Γ ⊢[PRAAx] le tailCount (U*V) := le_trans (le_add_left tailCount s) room
  have highPay : Γ ⊢[PRAAx] le ((tailCount*((num 7+num 10*U)*two))*D) (Q*(V*D)) :=
    le_congr (by ipra_ring) (by unfold Q; ipra_ring)
      (mul_le_mul_right (((num 7+num 10*U)*two)*D) length)
  have high := distance_radius_mono _ _ _ _ _ _ (positive_product V D hV₁ hD) hD highPay hi
  have joined := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ D hD lo high
  have boundary := time_one_address K T R hK hT hR
  have cut := origin_polynomial_slice_split (Γ := Γ) f b c tailCount N prime V j p x z M L r point
  have index : Γ ⊢[PRAAx] originPolynomialSlice f (b+c) tailCount N prime V j p x z M L r ≐
      originPolynomialSlice f s tailCount N prime V j p x z M L r := by
    ipra_congr (originPolynomialSlice f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
      with [boundary,.eqRefl tailCount,.eqRefl N,.eqRefl prime,.eqRefl V,.eqRefl j,.eqRefl p,.eqRefl x,.eqRefl z,
        .eqRefl M,.eqRefl L,.eqRefl r]
      using [TwistThetaCommonMellinPolynomialSlices.subst_originPolynomialSlice]
  have evaluateTail : Γ ⊢[PRAAx] evaluate (originPolynomialSlice f (b+c) tailCount N prime V j p x z M L r) point ≐
      evaluate (originPolynomialSlice f s tailCount N prime V j p x z M L r) point := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [index, .eqRefl point]
  have split : Γ ⊢[PRAAx] result ≐ qadd (evaluate (originPolynomialSlice f b c N prime V j p x z M L r) point)
      (evaluate (originPolynomialSlice f s tailCount N prime V j p x z M L r) point) :=
    cut.eqTrans (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) evaluateTail)
  have distance : Γ ⊢[PRAAx] distanceBounded result a C D :=
    distance_symmetric _ _ _ _ hD (distance_congr (.eqRefl a) split.eqSymm (.eqRefl C) (.eqRefl D) joined)
  have scaled : Γ ⊢[PRAAx] bounded a ((A+num 3)*D) D := by ipra_radius_mono raw
  have estimate := norm_from_distance_same hD distance scaled
  have totalPay : Γ ⊢[PRAAx] le ((C+(A+num 3)*D)*one) ((A+num 4)*D) :=
    le_congr (by ipra_ring) (by unfold D; ipra_ring) (add_le_add_right ((A+num 3)*D) budget)
  exact bounded_radius_mono _ _ _ _ _ hD (le_refl one) totalPay estimate

#print axioms polynomial_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierPolynomialCap
