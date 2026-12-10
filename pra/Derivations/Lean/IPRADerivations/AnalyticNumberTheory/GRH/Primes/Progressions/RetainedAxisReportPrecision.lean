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
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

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

private theorem double_scale (U c e : PTm n) :
    Γ ⊢[PRAAx] two*scale U c e ≐ scale U (succ c) e := by
  unfold scale unit
  exact (by ipra_ring : Γ ⊢[PRAAx]
    two*(pw two c*pw U e) ≐ (pw two c*two)*pw U e).eqTrans
      (congrMul (pw_succ two c).eqSymm (.eqRefl _))

private theorem scale_mul_le (c e : PTm n) {U c₁ e₁ c₂ e₂ x y : PTm n}
    (hx : Γ ⊢[PRAAx] le x (scale U c₁ e₁)) (hy : Γ ⊢[PRAAx] le y (scale U c₂ e₂))
    (hc : Γ ⊢[PRAAx] c₁+c₂ ≐ c) (he : Γ ⊢[PRAAx] e₁+e₂ ≐ e) :
    Γ ⊢[PRAAx] le (x*y) (scale U c e) :=
  le_congr (.eqRefl _) ((scale_mul U c₁ e₁ c₂ e₂).eqTrans (scale_congr U hc he)) (Common.mul_le_mul hx hy)

private theorem scale_pow_le (t c' e' : PTm n) {U c e x : PTm n}
    (hx : Γ ⊢[PRAAx] le x (scale U c e)) (hc : Γ ⊢[PRAAx] c*t ≐ c') (he : Γ ⊢[PRAAx] e*t ≐ e') :
    Γ ⊢[PRAAx] le (pw x t) (scale U c' e') :=
  le_congr (.eqRefl _) ((scale_pow U c e t).eqTrans (scale_congr U hc he)) (pw_le_pw t hx)

private theorem scale_succ_le (c' : PTm n) {U c e x : PTm n}
    (hx1 : Γ ⊢[PRAAx] le one x) (hx : Γ ⊢[PRAAx] le x (scale U c e)) (hc : Γ ⊢[PRAAx] succ c ≐ c') :
    Γ ⊢[PRAAx] le (succ x) (scale U c' e) :=
  le_trans (by ipra_le sl hx1) (le_congr (.eqRefl _) ((double_scale U c e).eqTrans (scale_congr U hc (.eqRefl _))) (mul_le_mul_left two hx))

private theorem scale_const_le (c' : PTm n) {U k c e a x : PTm n}
    (ha : Γ ⊢[PRAAx] le a (unit k)) (hx : Γ ⊢[PRAAx] le x (scale U c e)) (hc : Γ ⊢[PRAAx] k+c ≐ c') :
    Γ ⊢[PRAAx] le (a*x) (scale U c' e) :=
  scale_mul_le c' e (le_congr (.eqRefl _) (scale_zero_degree U k).eqSymm ha) hx hc (zero_add e)

/-- The doubled magnitude used in the original report precision. -/
def size (q J : PTm n) := two*majorantT q (J+num 8)

/-- Bound the original anchor and the modulus-weighted anchor by the report magnitude. -/
theorem anchor_bounds (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (anchor J) (size q J) ⋏ le (succ q*anchor J) (two*size q J) := by
  let X := pw (J+num 12) two; let Y := pw (J+num 16) two
  have hXY : Γ ⊢[PRAAx] le X Y := pw_le_pw _ (by ipra_le 4)
  have e10 := natEq (show Γ ⊢[PRAAx] unit (num 10) ≐ num 1024 from pw_numeral 2 10)
  have hy := natEq (show Γ ⊢[PRAAx] pw (J+num 8+num 8) two ≐ Y from congrAp2 powF (.eqRefl two) (by ipra_ring))
  exact .andI
    (by change Γ ⊢[PRAAx] le (unit (num 10)*X) (two*(num 256*succ q*pw (J+num 8+num 8) two))
        ipra_le 512 * (𝔞 q + 1) * sl hXY + 512 * 𝔞 X * sl hq with 512 * (𝔞 q + 1) * hy - 𝔞 X * e10)
    (by change Γ ⊢[PRAAx] le (succ q*(unit (num 10)*X)) (two*(two*(num 256*succ q*pw (J+num 8+num 8) two)))
        ipra_le 1024 * (𝔞 q + 1) * sl hXY with 1024 * (𝔞 q + 1) * hy - (𝔞 q + 1) * 𝔞 X * e10)

private theorem radius_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (outerNumerator J) (scale (size q J) (num 7) one) :=
  le_trans (radius_numerators J).andE₂.andE₁
    (le_congr (.eqRefl _) (scale_degree_one _ _).eqSymm
      (mul_le_mul_left (unit (num 7)) (anchor_bounds q J hq).andE₁))

private theorem magnitude_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (magnitude q J) (scale (size q J) (num 14) two) := by
  let A := anchor J; let U := size q J; have hA := anchor_bounds q J hq
  have hsucc : Γ ⊢[PRAAx] le (succ A) (two*A) := by ipra_le sl (anchor_positive J)
  have hsqA := natEq (Common.pw_two (Γ := Γ) (succ A)); have hsqU := natEq (Common.pw_two (Γ := Γ) U)
  have h14 := natEq (show Γ ⊢[PRAAx] unit (num 14) ≐ unit (num 11)*num 8 from
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans ((pw_add two (num 11) (num 3)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 3))))
  change Γ ⊢[PRAAx] le (unit (num 11)*succ q*pw (succ A) two) (unit (num 14)*pw U two)
  ipra_le 𝔞 (unit (num 11)) * (4 * 𝔞 U * sl hA.andE₂ + 4 * 𝔞 (succ q) * 𝔞 A * sl hA.andE₁ +
    𝔞 (succ q) * (2 * 𝔞 A + 𝔞 (succ A)) * sl hsucc) with 𝔞 (pw U two) * h14 + 8 * 𝔞 (unit (num 11)) * hsqU - 𝔞 (unit (num 11)) * 𝔞 (succ q) * hsqA

/-- Bound the original Taylor Lipschitz and norm caps by powers of the report magnitude. -/
theorem report_caps (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let U := size q J
    Γ ⊢[PRAAx] le (lipschitz q J) (scale U (num 37) (num 5)) ⋏
      le (squareCap q J) (scale U (num 23) (num 3)) := by
  let U := size q J; let M := magnitude q J; let R := outerNumerator J; let B := M*R
  have hR : Γ ⊢[PRAAx] le one R := (radius_numerators J).andE₁
  have hM : Γ ⊢[PRAAx] le one M := positive_product _ _
    (positive_product _ _ (unit_positive _) (Common.one_le_succ q)) (pw_one_le (Common.one_le_succ _) _)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hM hR
  have r := radius_size q J hq
  have b := scale_mul_le (num 21) (num 3) (magnitude_size q J hq) r (by ipra_ring) (by ipra_ring)
  have rp := scale_succ_le (num 8) hR r (by ipra_ring)
  have d := scale_mul_le (num 28) (num 4) b r (by ipra_ring) (by ipra_ring)
  have p := scale_mul_le (num 36) (num 5) d rp (by ipra_ring) (by ipra_ring)
  have lp : Γ ⊢[PRAAx] lipschitz q J ≐ succ (B*R*succ R) := by
    unfold lipschitz RetainedTaylorValueLipschitz.cap; dsimp only [B,R,M]; ipra_ring
  have sq : Γ ⊢[PRAAx] le (squareCap q J) (num 4*B) := by
    unfold squareCap RetainedTaylorUniformValueBound.cap; change Γ ⊢[PRAAx] le (two+B) (num 4*B); ipra_le 2 * sl hB + 𝔞 B
  have sq' := scale_const_le (num 23) (le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_refl _)) b (by ipra_ring)
  exact .andI (le_congr lp.eqSymm (.eqRefl _)
      (scale_succ_le (num 37) (positive_product _ _ (positive_product _ _ hB hR) (Common.one_le_succ _)) p (by ipra_ring)))
    (le_trans sq sq')

private theorem scaled_unit (U v c e : PTm n) (h : Γ ⊢[PRAAx] le U (unit v)) :
    Γ ⊢[PRAAx] le (scale U c e) (unit (c+v*e)) :=
  le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_pow two v e)).eqTrans (pw_add two c (v*e)).eqSymm)
    (mul_le_mul_left (unit c) (pw_le_pw e h))

private theorem shift_size (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8*(two*RetainedNonrealAxisCenter.shift q J J))
      (scale (size q J) (num 592) (num 69)) := by
  let U := size q J; let L := lipschitz q J; let M := squareCap q J
  let A := num 12*L; let B := M*two; let N := NonrealEulerCenterPayment.requiredDenominator A B
  have caps := report_caps q J hq
  have twelve : Γ ⊢[PRAAx] le (num 12) (unit (num 4)) := le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (by ipra_le 4)
  have l := scale_const_le (num 41) twelve caps.andE₁ (by ipra_ring)
  have m := le_congr (mul_comm _ _) (.eqRefl _)
    (scale_const_le (num 24) (le_congr (.eqRefl _) (Common.pw_one two).eqSymm (le_refl _)) caps.andE₂ (by ipra_ring))
  have core := scale_mul_le (num 188) (num 23) (scale_pow_le (num 4) (num 164) (num 20) l (by ipra_ring) (by ipra_ring)) m (by ipra_ring) (by ipra_ring)
  have up : Γ ⊢[PRAAx] le N (scale U (num 195) (num 23)) :=
    le_congr (by dsimp only [N, A, B, L, M, NonrealEulerCenterPayment.requiredDenominator]; ipra_ring) (.eqRefl _)
      (scale_const_le (num 195) (le_congr (.eqRefl _) (pw_numeral 2 7).eqSymm (le_refl _)) core (by ipra_ring))
  have hp : Γ ⊢[PRAAx] le one N :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 127))
      (pw_one_le (positive_product _ _ (Common.one_le_succ (num 11)) (le_add_right one _)) _))
      (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) Common.one_le_two)
  have hc := scale_pow_le (num 3) (num 588) (num 69) (scale_succ_le (num 196) hp up (by ipra_ring)) (by ipra_ring) (by ipra_ring)
  exact le_congr (by dsimp only [N, A, B, L, M, RetainedNonrealAxisCenter.shift,
      NonrealEulerApproximateCenterPayment.shiftDenominator, NonrealEulerCenterPayment.cubeScale]; ipra_ring)
    (.eqRefl _) (scale_const_le (num 592) (le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (le_refl _)) hc (by ipra_ring))

private theorem unit_pow_le (b c : PTm n) {a x : PTm n} (h : Γ ⊢[PRAAx] le (unit a) x) (he : Γ ⊢[PRAAx] a*b ≐ c) :
    Γ ⊢[PRAAx] le (unit c) (pw x b) :=
  le_congr ((pw_pow two a b).eqTrans (congrAp2 powF he (.eqRefl _))) (.eqRefl _) (pw_le_pw b h)

private theorem unit_mul_le (c : PTm n) {a b x y : PTm n}
    (hx : Γ ⊢[PRAAx] le (unit a) x) (hy : Γ ⊢[PRAAx] le (unit b) y) (he : Γ ⊢[PRAAx] a+b ≐ c) :
    Γ ⊢[PRAAx] le (unit c) (x*y) :=
  le_congr ((congrAp2 powF he.eqSymm (.eqRefl _)).eqTrans (pw_add two a b)).eqSymm (.eqRefl _) (Common.mul_le_mul hx hy)

private theorem height_lower (q y : PTm n) : Γ ⊢[PRAAx] le (unit (num 26)) (reportJT q y) := by
  have ten : Γ ⊢[PRAAx] le (unit (num 3)) (num 10) := le_congr (pw_numeral 2 3).eqSymm (.eqRefl _) (by ipra_le 2)
  have q20 : Γ ⊢[PRAAx] le (unit (num 4)) (q+num 20) := le_congr (pw_numeral 2 4).eqSymm (.eqRefl _) (by ipra_le sl (zero_le q) + 4)
  have init := unit_mul_le (num 26) (unit_pow_le (num 6) (num 18) ten (by ipra_ring)) (unit_pow_le two (num 8) q20 (by ipra_ring)) (by ipra_ring)
  have pos : Γ ⊢[PRAAx] le one (pw (y+reportHT y+one) (num 3)) := pw_one_le (le_add_left _ _) _
  exact le_trans (le_trans init (by ipra_le 𝔞 (pw (num 10) (num 6)*pw (q+num 20) two) * sl pos)) (le_add_left _ _)

/-- The literal report height gives a doubled magnitude of at least 2^61. -/
theorem size_lower (q y : PTm n) : Γ ⊢[PRAAx] le (unit (num 61)) (size q (reportJT q y)) := by
  let J := reportJT q y; let W := J+num 8+num 8
  have w : Γ ⊢[PRAAx] le (unit (num 26)) W := le_trans (height_lower q y) (le_trans (le_add_right _ _) (le_add_right _ _))
  have coeff : Γ ⊢[PRAAx] le (unit (num 9)) (num 512*succ q) :=
    le_congr (pw_numeral 2 9).eqSymm (.eqRefl _) (by ipra_le 512 * sl (Common.one_le_succ q))
  exact le_congr (.eqRefl _) (by dsimp only [size,majorantT,J,W]; ipra_ring)
    (unit_mul_le (num 61) coeff (unit_pow_le two (num 52) w (by ipra_ring)) (by ipra_ring))

/-- In addition to the required precision for the axis radius, every original
report pays up to another 150 bits. -/
theorem precision_pays_with_slack (q y N k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (num 150)) :
    let J := reportJT q y
    let B := two*RetainedNonrealAxisCenter.shift q J J
    Γ ⊢[PRAAx] le (binaryLength (num 8*B)+num 539+k)
      (precisionExponentT q (reportLT N) (J+num 8)) := by
  intro J B
  let U := size q J; let v := binaryLength U
  have lower : Γ ⊢[PRAAx] le (num 61) v := binary_length_ge_of_unit U _ (size_lower q y)
  have upper : Γ ⊢[PRAAx] le (num 8*B) (unit (num 592+v*num 69)) :=
    le_trans (shift_size q J hq) (scaled_unit U v _ _ (binary_length_correct U).andE₁)
  have bound : Γ ⊢[PRAAx] le (binaryLength (num 8*B)+num 539+k) (num 90*v) := by
    ipra_le sl (binary_length_le_of_unit _ _ upper) + sl hk + 21 * sl lower
  exact le_trans bound (precision_exponent_lower q J (reportLT N) (strictBinaryLength_positive (two*N)))

/-- The original report clock pays the entire collar at one for every
input cutoff and height. -/
theorem precision_pays (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] precisionPays q J (reportLT N) (two*RetainedNonrealAxisCenter.shift q J J) :=
  le_trans (le_add_right _ zero) (precision_pays_with_slack q y N zero hq (zero_le _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisReportPrecision
