import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerStripBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerWindowTail
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-!
# The scale of the disk as a small power of the width

For a width `W` let `k = ⌊binaryLength W/8⌋` and `N = scale W = 2^k`. The level is `q = M^e ≤ W^A`,
the exponent is `A₀ = levelExponent A = 16·(A + 1)` and `V = N^A₀`.

* `threshold M A = 2^(8·scaleFloor M A)`, with
  `scaleFloor M A = towerThreshold M A₀ 0 + (3·A₀ + 4)`: a term in `M` and `A` only. If it is at most
  `W`, then `scaleFloor M A ≤ k` (`floor_le_log`), so that `towerThreshold M A₀ 0 ≤ N`.
* `width_le`, `power_le`: `W ≤ V` and `W^A ≤ V`.
* `scale_eight`: `N^8 ≤ 2·W`. Together with `width_le` this says that `N` is a fixed power of `W`, up
  to the rounding.
* `derivative_le`, `radius_le`: the derivative bound and the inverse radius of the near-one disk at
  the level `q` are at most `N`. They are polynomials in `log q ≤ A₀·log N`; the inequality is
  contained in `PrimeWindowNonrealNewmanScale.threshold_cofinal`.
* `total_radius_le`: `scheduledRadius q N + principalRadius M J ≤ 22·N²`.
* `disk_cap_le`: `diskCap M e J N ≤ 2·V·N² + 2·N`: the bound of the function of Newman's method on
  the disk is polynomial in `W`.
* `count_le`: `count q + 1 ≤ q`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrimeWindowNearOneDerivativeBound (inverseRadius)
open PrimeWindowNonrealNewmanScale (threshold_cofinal)
open PrimeWindowTowerGuard (floor_le_pred_length guardThreshold)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerScheduleClassSum (towerThreshold)
open PrimeWindowTowerScheduleTerms (le_unit)
open PrimeWindowTowerTailSumDyadic (below_length length_above)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The terms -/

/-- The exponent `A₀` of the scale that bounds the level. -/
def levelExponent (A : PTm n) : PTm n := num 16*succ A

/-- The index of the term of the exponential series that bounds the kernel at the centre. -/
def centerIndex (A : PTm n) : PTm n := num 3*levelExponent A+num 4

/-- The lower bound for the binary logarithm of the scale. -/
def scaleFloor (M A : PTm n) : PTm n := towerThreshold M (levelExponent A) zero+centerIndex A

/-- The threshold for the width. -/
def threshold (M A : PTm n) : PTm n := pw two (num 8*scaleFloor M A)

/-- The binary logarithm of the scale. -/
def scaleLog (W : PTm n) : PTm n := quo (binaryLength W) (num 8)

/-- The scale `N`. -/
def scale (W : PTm n) : PTm n := unit (scaleLog W)

/-- The power `V = N^A₀` of the scale. -/
def bulk (A W : PTm n) : PTm n := pw (scale W) (levelExponent A)

/-! ## The scale and the width -/

section Width

variable (M A W : PTm n) (large : Γ ⊢[PRAAx] le (threshold M A) W)
include large

theorem floor_le_log : Γ ⊢[PRAAx] le (scaleFloor M A) (scaleLog W) :=
  Division.le_quo_of_mul_le (.eqRefl (succ (num 7))) (length_above W _ large)

theorem center_le_log : Γ ⊢[PRAAx] le (centerIndex A) (scaleLog W) :=
  le_trans (le_add_left _ _) (floor_le_log M A W large)

theorem center_le_scale : Γ ⊢[PRAAx] le (centerIndex A) (scale W) :=
  le_trans (center_le_log M A W large) (le_unit _)

theorem threshold_le_scale :
    Γ ⊢[PRAAx] le (towerThreshold M (levelExponent A) zero) (scale W) :=
  le_trans (le_trans (le_add_right _ _) (floor_le_log M A W large)) (le_unit _)

theorem four_le_log : Γ ⊢[PRAAx] le (num 4) (scaleLog W) :=
  le_trans (le_add_left _ _) (center_le_log M A W large)

/-- `16 ≤ N`. -/
theorem sixteen_le_scale : Γ ⊢[PRAAx] le (num 16) (scale W) :=
  le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone (four_le_log M A W large))

/-- `binaryLength W ≤ 16·k`. -/
theorem length_le : Γ ⊢[PRAAx] le (binaryLength W) (num 16*scaleLog W) := by
  have up : Γ ⊢[PRAAx] lt (binaryLength W) (num 8*succ (scaleLog W)) :=
    Division.lt_mul_succ_quo (.eqRefl (succ (num 7)))
  have up' : Γ ⊢[PRAAx] le (succ (binaryLength W)) (num 8*succ (scaleLog W)) := up
  have four := four_le_log M A W large
  ipra_le sl up'+8*sl four+25

/-- `W ≤ N^16`. -/
theorem width_le_sixteen : Γ ⊢[PRAAx] le W (pw (scale W) (num 16)) :=
  le_trans (binary_length_correct W).andE₁
    (le_congr (.eqRefl _)
      ((congrAp2 powF (mul_comm _ _) (.eqRefl two)).eqTrans
        (pw_pow two (scaleLog W) (num 16)).eqSymm)
      (unit_monotone (length_le M A W large)))

omit large in
theorem scale_positive : Γ ⊢[PRAAx] le one (scale W) := unit_positive _

omit large in
theorem bulk_positive : Γ ⊢[PRAAx] le one (bulk A W) := pw_one_le (scale_positive W) _

/-- `W ≤ V`. -/
theorem width_le : Γ ⊢[PRAAx] le W (bulk A W) := by
  refine le_trans (width_le_sixteen M A W large) (pw_le_pw_exp (scale_positive W) ?_)
  unfold levelExponent
  ipra_le 16*𝔞 A

/-- `W^A ≤ V`. -/
theorem power_le : Γ ⊢[PRAAx] le (pw W A) (bulk A W) := by
  refine le_trans (pw_le_pw A (width_le_sixteen M A W large))
    (le_congr (pw_pow (scale W) (num 16) A).eqSymm (.eqRefl _)
      (pw_le_pw_exp (scale_positive W) ?_))
  unfold levelExponent
  ipra_le 16

omit large in
/-- `N² ≤ V`. -/
theorem square_le : Γ ⊢[PRAAx] le (scale W*scale W) (bulk A W) := by
  refine le_congr (Common.pw_two _) (.eqRefl _) (pw_le_pw_exp (scale_positive W) ?_)
  unfold levelExponent
  ipra_le 16*𝔞 A+14

/-- `N^8 ≤ 2·W`. -/
theorem scale_eight :
    Γ ⊢[PRAAx] le (pw (scale W) (num 8)) (two*W) := by
  let b := binaryLength W
  have bits : Γ ⊢[PRAAx] le (num 8*scaleLog W) b :=
    Division.mul_quo_le (.eqRefl (succ (num 7)))
  have four := four_le_log M A W large
  have hb : Γ ⊢[PRAAx] le one b := by ipra_le sl bits+8*sl four+31
  have sb : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_one_le hb
  have low : Γ ⊢[PRAAx] le (pw two (pred b)) W :=
    le_of_lt (below_length W (pred b) (le_congr sb (.eqRefl _) (le_refl _)))
  have top : Γ ⊢[PRAAx] le (pw two b) (two*W) :=
    le_congr ((congrAp2 powF sb (.eqRefl two)).eqTrans
      ((pw_succ two (pred b)).eqTrans (mul_comm _ _))).eqSymm (.eqRefl _) (mul_le_mul_left two low)
  exact le_trans
    (le_congr ((pw_pow two (scaleLog W) (num 8)).eqTrans
      (congrAp2 powF (mul_comm _ _) (.eqRefl two))).eqSymm (.eqRefl _) (unit_monotone bits)) top

/-- `2·(44·N² + 8)² + 4 ≤ W`. -/
theorem width_pays :
    Γ ⊢[PRAAx]
      le (two*((two*(num 22*(scale W*scale W))+num 8)*(two*(num 22*(scale W*scale W))+num 8))+num 4)
        W := by
  let m := scale W*scale W
  have h16 := sixteen_le_scale M A W large
  have hm : Γ ⊢[PRAAx] le (num 256) m :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul h16 h16)
  have eight : Γ ⊢[PRAAx] pw (scale W) (num 8) ≐ (m*m)*(m*m) := by
    have e2 : Γ ⊢[PRAAx] pw (scale W) (num 2) ≐ m := Common.pw_two _
    have e4 : Γ ⊢[PRAAx] pw (scale W) (num 4) ≐ m*m :=
      (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ num 2+num 2) (.eqRefl _)).eqTrans
        ((pw_add _ _ _).eqTrans (congrMul e2 e2))
    exact (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 4+num 4)
      (.eqRefl _)).eqTrans ((pw_add _ _ _).eqTrans (congrMul e4 e4))
  have big : Γ ⊢[PRAAx] le ((m*m)*(m*m)) (two*W) :=
    le_congr eight (.eqRefl _) (scale_eight M A W large)
  apply Common.mul_cancel_le Common.one_le_two
  change Γ ⊢[PRAAx]
    le (two*(two*((two*(num 22*m)+num 8)*(two*(num 22*m)+num 8))+num 4)) (two*W)
  ipra_le sl big+sl hm^4+1024*sl hm^3+385472*sl hm^2+63141120*sl hm+3786735352

end Width

/-! ## The constants of the level -/

/-- **The number of characters.** -/
theorem count_le (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le (succ (count q)) q :=
  le_congr (RetainedCharacterCardinality.augmented_count_eq_totient q hq).eqSymm (.eqRefl _)
    (SieveWeightFacts.phi_le (Common.pos_of_one_le hq))

section Level

variable (M A₀ e J N : PTm n)

/-- The nonreal threshold of the level is at most `N`. -/
theorem nonreal_threshold_le (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (PrimeWindowNonrealNewmanGuard.threshold (pw M e)) N :=
  threshold_cofinal (pw M e) N A₀ level
    (floor_le_pred_length N _
      (le_trans (maximum_right _ _)
        (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large)))

/-- The inverse radius of the near-one disk is at most `N`. -/
theorem radius_le (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (inverseRadius (pw M e)) N := by
  have h := nonreal_threshold_le M A₀ e J N level large
  unfold PrimeWindowNonrealNewmanGuard.threshold at h
  ipra_le sl h+1+3*𝔞 (inverseRadius (pw M e))+
    𝔞 (NonrealEulerCenterPayment.requiredDenominator
      (num 12*PrimeWindowNonrealNewmanGuard.comparisonCap (pw M e))
      (PrimeWindowNonrealNewmanGuard.squareCap (pw M e)*two))

/-- The derivative bound of the level is at most `N`. -/
theorem derivative_le (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)) N := by
  let D := PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)
  let L := num 12*PrimeWindowNonrealNewmanGuard.comparisonCap (pw M e)
  let S := PrimeWindowNearOneTaylorBound.valueCap (pw M e) one
  have h : Γ ⊢[PRAAx]
      le (succ ((num 128*pw L (num 4))*((one+S)*two)+num 4*inverseRadius (pw M e))) N :=
    nonreal_threshold_le M A₀ e J N level large
  have base : Γ ⊢[PRAAx] le L (pw L (num 4)) := le_base_pw (Common.one_le_succ (num 3))
  have small : Γ ⊢[PRAAx] le D L := by
    change Γ ⊢[PRAAx] le D (num 12*(one+num 16*D))
    ipra_le 191*𝔞 D+12
  ipra_le sl h+1+4*𝔞 (inverseRadius (pw M e))+sl small+sl base+
    𝔞 (pw L (num 4))*(255+256*𝔞 S)

/-- `8·M·valueCap M J ≤ N` and `derivativeCap M J·8·M ≤ N`. -/
theorem principal_le (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    (Γ ⊢[PRAAx] le (PrincipalRightUniformDerivative.valueCap M J*poleDenominator M) N) ∧
    (Γ ⊢[PRAAx] le (PrincipalRightUniformDerivative.derivativeCap M J*poleDenominator M) N) := by
  constructor
  · have h : Γ ⊢[PRAAx]
        le (poleDenominator M*succ (PrincipalRightUniformDerivative.valueCap M J)) N :=
      le_trans (le_trans (le_add_left _ (guardThreshold M A₀)) (le_add_right _ _)) large
    ipra_le sl h+𝔞 (poleDenominator M)
  · exact le_trans (le_add_left _ _) large

/-- **The radius of the disk.** -/
theorem total_radius_le (hN : Γ ⊢[PRAAx] le one N) (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) (num 22*(N*N)) := by
  have h₁ := derivative_le M A₀ e J N level large
  have h₂ := radius_le M A₀ e J N level large
  have h₃ := (principal_le M A₀ J N large).1
  unfold scheduledRadius principalRadius
  ipra_le 16*𝔞 N*sl h₁+2*sl h₂+2*sl h₃+6*𝔞 N*sl hN+2*sl hN

/-- **The bound of the function on the disk.** -/
theorem disk_cap_le (V : PTm n) (hq : Γ ⊢[PRAAx] le one (pw M e))
    (hV : Γ ⊢[PRAAx] le (pw M e) V) (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (diskCap M e J N) (V*(two*(N*N))+two*N) := by
  have h₁ := derivative_le M A₀ e J N level large
  have h₂ := (principal_le M A₀ J N large).2
  have c := le_trans (count_le (pw M e) hq) hV
  unfold diskCap
  ipra_le 2*𝔞 N*𝔞 (count (pw M e))*sl h₁+2*sl h₂+2*𝔞 N*𝔞 N*(sl c+1)

end Level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalScale
