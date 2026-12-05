import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedNonrealAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-! The original report height and bit budget pay for the collar at one,
independently of the cutoff clocks used to prove the center margin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisReportPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
open CountedGridResolutionTerm (majorantT precisionExponentT)
open RetainedReportRadiusBudget
open RetainedTaylorDegreeBudget (outerNumerator magnitude radius_numerators)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive strictBinaryLength_positive)
open RetainedEulerCenterReadback (lipschitz squareCap)
open OneSidedReportScaleTerms (reportJT reportLT reportHT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A monomial with an explicit dyadic coefficient. -/
def scale (U c e : PTm n) : PTm n := unit c*pw U e

private theorem scale_congr (U : PTm n) {a b c d : PTm n}
    (hc : Γ ⊢[PRAAx] a ≐ c) (he : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] scale U a b ≐ scale U c d :=
  congrMul (congrAp2 powF hc (.eqRefl _)) (congrAp2 powF he (.eqRefl _))

private theorem scale_mul (U a b c d : PTm n) :
    Γ ⊢[PRAAx] scale U a b*scale U c d ≐ scale U (a+c) (b+d) := by
  unfold scale unit
  exact (by ipra_ring : Γ ⊢[PRAAx]
    pw two a*pw U b*(pw two c*pw U d) ≐ (pw two a*pw two c)*(pw U b*pw U d)).eqTrans
    (congrMul (pw_add two a c).eqSymm (pw_add U b d).eqSymm)

private theorem scale_pow (U c e t : PTm n) :
    Γ ⊢[PRAAx] pw (scale U c e) t ≐ scale U (c*t) (e*t) :=
  (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow two c t) (pw_pow U e t))

private theorem scale_zero_degree (U c : PTm n) : Γ ⊢[PRAAx] scale U c zero ≐ unit c :=
  (congrMul (.eqRefl _) (pw_zero U)).eqTrans (Common.mul_one_right _)

private theorem scale_degree_one (U c : PTm n) : Γ ⊢[PRAAx] scale U c one ≐ unit c*U :=
  congrMul (.eqRefl _) (pw_one U)

private theorem succ_le_double {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (succ a) (two*a) :=
  le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left a h)

private theorem double_scale (U c e : PTm n) :
    Γ ⊢[PRAAx] two*scale U c e ≐ scale U (succ c) e := by
  unfold scale unit
  exact (by ipra_ring : Γ ⊢[PRAAx]
    two*(pw two c*pw U e) ≐ (pw two c*two)*pw U e).eqTrans
      (congrMul (pw_succ two c).eqSymm (.eqRefl _))

/-- The doubled magnitude used in the original report precision. -/
def size (q J : PTm n) := two*majorantT q (J+num 8)

/-- Bound the original anchor and the modulus-weighted anchor by the report magnitude. -/
theorem anchor_bounds (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (anchor J) (size q J) ⋏ le (succ q*anchor J) (two*size q J) := by
  let X := pw (J+num 12) two
  let Y := pw (J+num 16) two
  have hXY : Γ ⊢[PRAAx] le X Y := pw_le_pw _ (le_of_eq_add (d := num 4) (by ipra_ring))
  have hq2 : Γ ⊢[PRAAx] le two (succ q) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left one hq)
  have e10 : Γ ⊢[PRAAx] unit (num 10) ≐ num 1024 := pw_numeral 2 10
  have hu : Γ ⊢[PRAAx] size q J ≐ num 512*succ q*Y := by
    unfold size majorantT
    have hy : Γ ⊢[PRAAx] pw (J+num 8+num 8) two ≐ Y :=
      congrAp2 powF (.eqRefl _) (by ipra_ring)
    exact (congrMul (.eqRefl _) (congrMul (.eqRefl _) hy)).eqTrans (by ipra_ring)
  have ha : Γ ⊢[PRAAx] anchor J ≐ num 1024*X := congrMul e10 (.eqRefl _)
  have first : Γ ⊢[PRAAx] le (num 1024*X) (num 512*succ q*Y) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (mul_le_mul_left (num 512) hq2) hXY)
  have second : Γ ⊢[PRAAx] le (succ q*(num 1024*X)) (two*(num 512*succ q*Y)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (succ q) (mul_le_mul_left (num 1024) hXY))
  exact .andI (le_congr ha.eqSymm hu.eqSymm first)
    (le_congr (congrMul (.eqRefl _) ha.eqSymm) (congrMul (.eqRefl _) hu.eqSymm) second)

private theorem radius_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (outerNumerator J) (scale (size q J) (num 7) one) :=
  le_trans (radius_numerators J).andE₂.andE₁
    (le_congr (.eqRefl _) (scale_degree_one _ _).eqSymm
      (mul_le_mul_left (unit (num 7)) (anchor_bounds q J hq).andE₁))

private theorem magnitude_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (magnitude q J) (scale (size q J) (num 14) two) := by
  let A := anchor J
  let U := size q J
  have hA := anchor_bounds q J hq
  have hsucc : Γ ⊢[PRAAx] le (succ A) (two*A) := succ_le_double (anchor_positive J)
  have b := mul_le_mul_left (unit (num 11)*succ q) (Common.mul_le_mul hsucc hsucc)
  have lhs : Γ ⊢[PRAAx] magnitude q J ≐ (unit (num 11)*succ q)*(succ A*succ A) :=
    congrMul (.eqRefl _) ((pw_succ (succ A) one).eqTrans (congrMul (pw_one _) (.eqRefl _)))
  have rhs : Γ ⊢[PRAAx] (unit (num 11)*succ q)*(two*A*(two*A)) ≐
      (unit (num 13)*(succ q*A))*A := by
    have c : Γ ⊢[PRAAx] unit (num 13) ≐ unit (num 11)*num 4 :=
      (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add_numeral 2 2 (num 11))
    exact (by ipra_ring : Γ ⊢[PRAAx] _ ≐ ((unit (num 11)*num 4)*(succ q*A))*A).eqTrans
      (congrMul (congrMul c.eqSymm (.eqRefl _)) (.eqRefl _))
  have mid := le_congr lhs.eqSymm rhs b
  have result := Common.mul_le_mul (mul_le_mul_left (unit (num 13)) hA.andE₂) hA.andE₁
  have final : Γ ⊢[PRAAx] unit (num 13)*(two*U)*U ≐ scale U (num 14) two := by
    unfold scale
    exact (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (unit (num 13)*two)*(U*U)).eqTrans
      (congrMul (pw_succ two (num 13)).eqSymm
        ((pw_succ U one).eqTrans (congrMul (pw_one _) (.eqRefl _))).eqSymm)
  exact le_trans mid (le_congr (.eqRefl _) final result)

/-- Bound the original Taylor Lipschitz and norm caps by powers of the report magnitude. -/
theorem report_caps (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let U := size q J
    Γ ⊢[PRAAx] le (lipschitz q J) (scale U (num 37) (num 5)) ⋏
      le (squareCap q J) (scale U (num 23) (num 3)) := by
  let U := size q J
  let M := magnitude q J
  let R := outerNumerator J
  let B := M*R
  have hR : Γ ⊢[PRAAx] le one R := (radius_numerators J).andE₁
  have hM : Γ ⊢[PRAAx] le one M := by
    unfold M magnitude
    exact positive_product _ _ (positive_product _ _
      (unit_positive _) (Common.one_le_succ q)) (pw_one_le (Common.one_le_succ _) _)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hM hR
  have m := magnitude_size q J hq
  have r := radius_size q J hq
  have b : Γ ⊢[PRAAx] le B (scale U (num 21) (num 3)) :=
    le_congr (.eqRefl _) ((scale_mul U (num 14) two (num 7) one).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (Common.mul_le_mul m r)
  have rp : Γ ⊢[PRAAx] le (succ R) (scale U (num 8) one) :=
    le_trans (succ_le_double hR) (le_congr (.eqRefl _) (double_scale U (num 7) one)
      (mul_le_mul_left two r))
  have d : Γ ⊢[PRAAx] le (B*R) (scale U (num 28) (num 4)) :=
    le_congr (.eqRefl _) ((scale_mul U (num 21) (num 3) (num 7) one).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (Common.mul_le_mul b r)
  have p : Γ ⊢[PRAAx] le (B*R*succ R) (scale U (num 36) (num 5)) :=
    le_congr (.eqRefl _) ((scale_mul U (num 28) (num 4) (num 8) one).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (Common.mul_le_mul d rp)
  have pos : Γ ⊢[PRAAx] le one (B*R*succ R) :=
    positive_product _ _ (positive_product _ _ hB hR) (Common.one_le_succ _)
  have lp : Γ ⊢[PRAAx] lipschitz q J ≐ succ (B*R*succ R) := by
    unfold lipschitz RetainedTaylorValueLipschitz.cap
    dsimp only [B,R,M]
    ipra_ring
  have l := le_trans (succ_le_double pos) (le_congr (.eqRefl _) (double_scale U (num 36) (num 5))
    (mul_le_mul_left two p))
  have sq : Γ ⊢[PRAAx] le (squareCap q J) (num 4*B) := by
    unfold squareCap RetainedTaylorUniformValueBound.cap
    change Γ ⊢[PRAAx] le (two+B) (num 4*B)
    have bound := add_le_add_right B (mul_le_mul_left two hB)
    have step : Γ ⊢[PRAAx] le (two+B) (num 3*B) :=
      le_congr (by ipra_ring) (by ipra_ring) bound
    exact le_trans step (mul_le_mul_right B (le_of_eq_add (d := one) (by ipra_ring)))
  have sq' : Γ ⊢[PRAAx] le (num 4*B) (scale U (num 23) (num 3)) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx]
      num 4*scale U (num 21) (num 3) ≐ two*(two*scale U (num 21) (num 3))).eqTrans
      ((congrMul (.eqRefl _) (double_scale U (num 21) (num 3))).eqTrans (double_scale U (num 22) (num 3))))
       (mul_le_mul_left (num 4) b)
  exact .andI (le_congr lp.eqSymm (.eqRefl _) l) (le_trans sq sq')

private theorem scaled_unit (U v c e : PTm n) (h : Γ ⊢[PRAAx] le U (unit v)) :
    Γ ⊢[PRAAx] le (scale U c e) (unit (c+v*e)) :=
  le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_pow two v e)).eqTrans (pw_add two c (v*e)).eqSymm)
    (mul_le_mul_left (unit c) (pw_le_pw e h))

private theorem shift_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8*(two*RetainedNonrealAxisCenter.shift q J J))
      (scale (size q J) (num 592) (num 69)) := by
  let U := size q J
  let L := lipschitz q J
  let M := squareCap q J
  let A := num 12*L
  let B := M*two
  let N := NonrealEulerCenterPayment.requiredDenominator A B
  have caps := report_caps q J hq
  have l : Γ ⊢[PRAAx] le A (scale U (num 41) (num 5)) := by
    have twelve : Γ ⊢[PRAAx] le (num 12) (unit (num 4)) :=
      le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (le_of_eq_add (d := num 4) (by ipra_ring))
    have rhs : Γ ⊢[PRAAx] unit (num 4)*scale U (num 37) (num 5) ≐ scale U (num 41) (num 5) :=
      (congrMul (scale_zero_degree U (num 4)).eqSymm (.eqRefl (scale U (num 37) (num 5)))).eqTrans
      ((scale_mul U (num 4) zero (num 37) (num 5)).eqTrans (scale_congr U (by ipra_ring) (by ipra_ring)))
    exact le_congr (.eqRefl _) rhs (Common.mul_le_mul twelve caps.andE₁)
  have m : Γ ⊢[PRAAx] le B (scale U (num 24) (num 3)) :=
    le_congr (mul_comm _ _) (double_scale U (num 23) (num 3)) (mul_le_mul_left two caps.andE₂)
  have lp : Γ ⊢[PRAAx] le (pw A (num 4)) (scale U (num 164) (num 20)) :=
    le_congr (.eqRefl _) ((scale_pow U (num 41) (num 5) (num 4)).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (pw_le_pw _ l)
  have core : Γ ⊢[PRAAx] le (pw A (num 4)*B) (scale U (num 188) (num 23)) :=
    le_congr (.eqRefl _) ((scale_mul U (num 164) (num 20) (num 24) (num 3)).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (Common.mul_le_mul lp m)
  have up : Γ ⊢[PRAAx] le N (scale U (num 195) (num 23)) := by
    have coeff : Γ ⊢[PRAAx] num 128 ≐ scale U (num 7) zero :=
      ((scale_zero_degree U (num 7)).eqTrans (pw_numeral 2 7)).eqSymm
    have lhs : Γ ⊢[PRAAx] num 128*(pw A (num 4)*B) ≐ N := by
      dsimp only [N,NonrealEulerCenterPayment.requiredDenominator]
      ipra_ring
    exact le_congr lhs ((scale_mul U (num 7) zero (num 188) (num 23)).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring)))
      (Common.mul_le_mul (le_congr coeff.eqSymm (.eqRefl _) (le_refl _)) core)
  have hp : Γ ⊢[PRAAx] le one N := by
    have hA := positive_product _ _ (Common.one_le_succ (num 11) : Γ ⊢[PRAAx] le one (num 12))
      (le_add_right one (RetainedTaylorValueLipschitz.cap q J))
    have hB : Γ ⊢[PRAAx] le one B := positive_product _ _
      (le_trans Common.one_le_two (le_add_right two (RetainedTaylorUniformValueBound.cap q J))) Common.one_le_two
    exact positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 127)) (pw_one_le hA _)) hB
  have nc : Γ ⊢[PRAAx] le (succ N) (scale U (num 196) (num 23)) :=
    le_trans (succ_le_double hp) (le_congr (.eqRefl _) (double_scale U (num 195) (num 23))
      (mul_le_mul_left two up))
  have hc : Γ ⊢[PRAAx] le (RetainedNonrealAxisCenter.shift q J J) (scale U (num 588) (num 69)) :=
    le_congr (.eqRefl _) ((scale_pow U (num 196) (num 23) (num 3)).eqTrans
      (scale_congr U (by ipra_ring) (by ipra_ring))) (pw_le_pw (num 3) nc)
  have coeff : Γ ⊢[PRAAx] num 16 ≐ scale U (num 4) zero :=
    ((scale_zero_degree U (num 4)).eqTrans (pw_numeral 2 4)).eqSymm
  exact le_congr (by ipra_ring) ((scale_mul U (num 4) zero (num 588) (num 69)).eqTrans
    (scale_congr U (by ipra_ring) (by ipra_ring)))
    (Common.mul_le_mul (le_congr coeff.eqSymm (.eqRefl _) (le_refl _)) hc)

private theorem pow_unit (a b : PTm n) : Γ ⊢[PRAAx] pw (unit a) b ≐ unit (a*b) := pw_pow two a b

private theorem height_lower (q y : PTm n) : Γ ⊢[PRAAx] le (unit (num 26)) (reportJT q y) := by
  let H := reportHT y
  have ten : Γ ⊢[PRAAx] le (unit (num 3)) (num 10) :=
    le_congr (pw_numeral 2 3).eqSymm (.eqRefl _) (le_of_eq_add (d := two) (by ipra_ring))
  have q20 : Γ ⊢[PRAAx] le (unit (num 4)) (q+num 20) :=
    le_congr (pw_numeral 2 4).eqSymm (.eqRefl _) (le_of_eq_add (d := q+num 4) (by ipra_ring))
  have a : Γ ⊢[PRAAx] le (unit (num 18)) (pw (num 10) (num 6)) :=
    le_congr ((pow_unit (num 3) (num 6)).eqTrans
      (congrAp2 powF (show Γ ⊢[PRAAx] num 3*num 6 ≐ num 18 by ipra_ring) (.eqRefl _)))
      (.eqRefl _) (pw_le_pw _ ten)
  have b : Γ ⊢[PRAAx] le (unit (num 8)) (pw (q+num 20) two) :=
    le_congr ((pow_unit (num 4) two).eqTrans
      (congrAp2 powF (show Γ ⊢[PRAAx] num 4*two ≐ num 8 by ipra_ring) (.eqRefl _)))
      (.eqRefl _) (pw_le_pw _ q20)
  have left : Γ ⊢[PRAAx] unit (num 26) ≐ unit (num 18)*unit (num 8) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two (num 18) (num 8))
  have init : Γ ⊢[PRAAx] le (unit (num 26)) (pw (num 10) (num 6)*pw (q+num 20) two) :=
    le_congr left.eqSymm (.eqRefl _) (Common.mul_le_mul a b)
  have pos : Γ ⊢[PRAAx] le one (pw (y+H+one) (num 3)) := pw_one_le (le_add_left _ _) _
  exact le_trans (le_trans init (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ pos)))
    (le_add_left _ _)

/-- The literal report height gives a doubled magnitude of at least 2^61. -/
theorem size_lower (q y : PTm n) : Γ ⊢[PRAAx] le (unit (num 61)) (size q (reportJT q y)) := by
  let J := reportJT q y
  let W := J+num 8+num 8
  have w : Γ ⊢[PRAAx] le (unit (num 26)) W :=
    le_trans (height_lower q y) (le_trans (le_add_right _ _) (le_add_right _ _))
  have square : Γ ⊢[PRAAx] le (unit (num 52)) (pw W two) :=
    le_congr ((pow_unit (num 26) two).eqTrans
      (congrAp2 powF (show Γ ⊢[PRAAx] num 26*two ≐ num 52 by ipra_ring) (.eqRefl _)))
      (.eqRefl _) (pw_le_pw _ w)
  have coeff : Γ ⊢[PRAAx] le (unit (num 9)) (num 512*succ q) :=
    le_congr ((pw_numeral 2 9).eqTrans (Common.mul_one_right (num 512)).eqSymm).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 512) (Common.one_le_succ q))
  have left : Γ ⊢[PRAAx] unit (num 61) ≐ unit (num 9)*unit (num 52) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two (num 9) (num 52))
  exact le_congr left.eqSymm (by dsimp only [size,majorantT,J,W]; ipra_ring)
    (Common.mul_le_mul coeff square)

/-- In addition to the required precision for the axis radius, every original
report pays up to another 150 bits. -/
theorem precision_pays_with_slack (q y N k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (num 150)) :
    let J := reportJT q y
    let B := two*RetainedNonrealAxisCenter.shift q J J
    Γ ⊢[PRAAx] le (binaryLength (num 8*B)+num 539+k)
      (precisionExponentT q (reportLT N) (J+num 8)) := by
  let J := reportJT q y
  let U := size q J
  let v := binaryLength U
  let B := two*RetainedNonrealAxisCenter.shift q J J
  have lower : Γ ⊢[PRAAx] le (num 61) v := binary_length_ge_of_unit U _ (size_lower q y)
  have upper : Γ ⊢[PRAAx] le (num 8*B) (unit (num 592+v*num 69)) :=
    le_trans (shift_size q J hq) (scaled_unit U v _ _ (binary_length_correct U).andE₁)
  have gap : Γ ⊢[PRAAx] le (num 1131+k) (num 21*v) :=
    le_trans (add_le_add_left (num 1131) hk)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 21) lower))
  have bound : Γ ⊢[PRAAx] le (binaryLength (num 8*B)+num 539+k) (num 90*v) :=
    le_trans (add_le_add_right k (add_le_add_right (num 539) (binary_length_le_of_unit _ _ upper)))
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (v*num 69) gap))
  exact le_trans bound (precision_exponent_lower q J (reportLT N) (strictBinaryLength_positive (two*N)))

/-- The original report clock pays the entire collar at one for every
input cutoff and height. -/
theorem precision_pays (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] precisionPays q J (reportLT N) (two*RetainedNonrealAxisCenter.shift q J J) :=
  le_trans (le_add_right _ zero) (precision_pays_with_slack q y N zero hq (zero_le _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisReportPrecision
