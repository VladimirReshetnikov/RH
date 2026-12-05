import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalReportCostBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerDirectShift

/-! The canonical report's height and lower modulus bound control every
parameter of the compact principal estimate, including a doubled chart. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalCanonicalCostBound

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedAxisReportPrecision (size size_lower)
open PrincipalReportCostBound (Fits base product sum raise digit dyadic power)
open QuarticTaylorCoefficientProgram (anchor)
open PrincipalNonzeroOrdinateUpper (compactCap box ambient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedReportRadiusBudget (binary_length_le_of_unit binary_length_ge_of_unit precision_exponent_lower)
open CountedGridResolutionTerm (majorantT precisionExponentT)
open OneSidedReportScaleTerms (reportJT reportLT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonBase (q J : PTm n) := num 32*size q J

private structure Input (Γ : List (Fm PTm n)) (q J H V : PTm n) : Prop where
  positive : Γ ⊢[PRAAx] le one V
  modulus : Γ ⊢[PRAAx] le q V
  ambient : Γ ⊢[PRAAx] le (PrincipalNonzeroOrdinateUpper.ambient H) V
  coefficient : Γ ⊢[PRAAx] le (monus (anchor J) one+anchor J) V
  box : Γ ⊢[PRAAx] le (PrincipalNonzeroOrdinateUpper.box H) V
  anchor : Γ ⊢[PRAAx] le (LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientProgram.anchor J) V

private theorem inputs (q J J' H : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hJ : Γ ⊢[PRAAx] le J' (two*(J+num 12))) (hH : Γ ⊢[PRAAx] le H (two*(J+num 12))) :
    Input Γ q J' H (commonBase q J) := by
  let W := (J+num 8)+num 8
  let Y := pw W two
  let U := size q J
  let V := commonBase q J
  have q2 : Γ ⊢[PRAAx] le two (succ q) := by ipra_le sl hq
  have lower : Γ ⊢[PRAAx] le (num 1024*Y) U :=
    le_congr (by ipra_ring) (by dsimp only [U,size,majorantT,W,Y]; ipra_ring)
      (mul_le_mul_right Y (mul_le_mul_left (num 512) q2))
  have hu : Γ ⊢[PRAAx] le U V := by dsimp only [V,commonBase,U]; ipra_le 31*sl (zero_le (size q J))
  have wpos : Γ ⊢[PRAAx] le one W := by dsimp only [W]; ipra_le sl (zero_le J) + 15*sl (zero_le one)
  have wy : Γ ⊢[PRAAx] le W Y := le_congr (pw_one W) (.eqRefl _) (pw_le_pw_exp wpos Common.one_le_two)
  have wU : Γ ⊢[PRAAx] le W U :=
    le_trans wy (le_trans (le_congr (one_mul Y) (.eqRefl _) (mul_le_mul_right Y (Common.one_le_succ (num 1023)))) lower)
  have hV := le_trans wpos (le_trans wU hu)
  have qV : Γ ⊢[PRAAx] le q V := by
    have a := RetainedAxisReportPrecision.anchor_bounds (Γ := Γ) q J hq
    have qA : Γ ⊢[PRAAx] le q (q*anchor J) := le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q (QuarticTaylorBudgets.anchor_positive J))
    have aU := le_trans qA (le_trans (mul_le_mul_right (anchor J) (le_succ_self q)) a.andE₂)
    exact le_trans aU (by dsimp only [U,V,commonBase]; ipra_le 30*sl (zero_le (size q J)))
  have chart : Γ ⊢[PRAAx] le (J'+num 12) (num 3*W) := by dsimp only [W]; ipra_le sl hJ + sl (zero_le J) + 12*sl (zero_le one)
  have sq := (pw_mul_bases (Γ := Γ) (num 3) W two).eqTrans (congrMul (pw_numeral 3 2) (.eqRefl _))
  have hA : Γ ⊢[PRAAx] le (anchor J') (num 9*U) := by
    have l := mul_le_mul_left (pw two (num 10)) (le_congr (.eqRefl _) sq (pw_le_pw two chart))
    have e := congrMul (pw_numeral (Γ := Γ) 2 10) (.eqRefl (num 9*Y))
    exact le_trans (le_congr (.eqRefl _) (e.eqTrans (by ipra_ring)) l) (mul_le_mul_left (num 9) lower)
  have inputC : Γ ⊢[PRAAx] le (monus (anchor J') one+anchor J') V := by
    change Γ ⊢[PRAAx] le _ (num 32*U)
    ipra_le sl (Common.monus_le_self (anchor J') one) + 2*sl hA + 14*sl (zero_le U)
  have inputB : Γ ⊢[PRAAx] le (box H) (num 22*W) := by
    dsimp only [box,W]
    ipra_le sl hH + 20*sl (zero_le J) + 324*sl (zero_le one)
  have inputR : Γ ⊢[PRAAx] le (ambient H) (num 22*W) := by
    dsimp only [ambient,box,W]
    ipra_le 11*sl hH + 48*sl (zero_le one)
  have charge : Γ ⊢[PRAAx] le (num 22*W) V :=
    le_trans (mul_le_mul_left (num 22) wy) (le_trans
      (mul_le_mul_right Y (le_of_eq_add (d := num 1002) (by ipra_ring))) (le_trans lower hu))
  exact ⟨hV,qV,le_trans inputR charge,inputC,le_trans inputB charge,
    le_trans (le_add_left (anchor J') (monus (anchor J') one)) inputC⟩

theorem compact_bound (q J J' H : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hJ : Γ ⊢[PRAAx] le J' (two*(J+num 12))) (hH : Γ ⊢[PRAAx] le H (two*(J+num 12))) :
    Fits Γ (commonBase q J) (compactCap q J' H) 66 4 := by
  have f := inputs q J J' H hq hJ hH
  exact PrincipalReportCostBound.compact _ _ _ _ f.positive f.modulus f.ambient f.coefficient f.box f.anchor

/-- At every original report scale, the counted binary exponent pays
539 spare bits even after a dyadic coefficient of 525 bits and degree
67 in 32 times the report magnitude. -/
theorem original_budget (q y N x : PTm n)
    (h : Fits Γ (commonBase q (reportJT q y)) x 525 67) :
    Γ ⊢[PRAAx] le (binaryLength x+num 539) (precisionExponentT q (reportLT N) (reportJT q y+num 8)) := by
  let J := reportJT q y
  let U := size q J
  let v := binaryLength U
  let V := commonBase q J
  have rv := (binary_length_correct (Γ := Γ) U).andE₁
  have scaled : Γ ⊢[PRAAx] le V (unit (num 5+v)) :=
    le_congr (.eqRefl _) ((congrMul (pw_numeral 2 5).eqSymm (.eqRefl _)).eqTrans (pw_add two _ _).eqSymm)
      (mul_le_mul_left (num 32) rv)
  have e : Γ ⊢[PRAAx] unit (num 525)*pw (unit (num 5+v)) (num 67) ≐ unit (num 860+num 67*v) :=
    ((congrMul (.eqRefl _) (pw_pow two _ _)).eqTrans (pw_add two _ _).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have pay := binary_length_le_of_unit _ _ (le_trans h (le_congr (.eqRefl _) e
    (mul_le_mul_left (unit (num 525)) (pw_le_pw (num 67) scaled))))
  have floor : Γ ⊢[PRAAx] le (num 61) v := binary_length_ge_of_unit _ _ (size_lower q y)
  have total : Γ ⊢[PRAAx] le ((num 860+num 67*v)+num 539) (num 90*v) := by
    ipra_le 23*sl floor + 4*sl (zero_le one)
  exact le_trans (add_le_add_right (num 539) pay) (le_trans total
    (precision_exponent_lower q J (reportLT N) (QuarticTaylorBudgets.strictBinaryLength_positive _)))

/-- The rate coming from the genuine real-character axis lower
2/(8q) and the uniform horizontal Lipschitz constant. -/
def retainedRate (q J : PTm n) := num 16*q*RetainedEulerCenterReadback.lipschitz q J

def shiftFor (q J' H R L : PTm n) :=
  NonrealEulerDirectShift.denominator (num 12) L (two*PrincipalNonzeroCorrectionLower.compactCap q J' (two*H) R)

private theorem direct {V L M : PTm n} {c d e f : ℕ} (hV : Γ ⊢[PRAAx] le one V)
    (hl : Fits Γ V L c e) (hm : Fits Γ V M d f) :
    Fits Γ V (NonrealEulerDirectShift.denominator (num 12) L M) ((7+(4+c)*4)+(d+1)+1) (e*4+f) := by
  have k := digit (Γ := Γ) V
  have raw := product (product (k 128 7 (by decide)) (power 4 (product (k 12 4 (by decide)) hl)))
    (product hm (k 2 1 (by decide)))
  have adj := sum hV raw (k 1 0 (by decide))
  have step : Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 12*L) (M*two)+one ≐
        NonrealEulerDirectShift.denominator (num 12) L M := by unfold NonrealEulerDirectShift.denominator; ipra_ring
  simpa only [Nat.zero_add,Nat.add_zero,Nat.max_zero] using le_congr step (.eqRefl _) adj

private theorem principal_square {q J J' H R : PTm n} {a e : ℕ}
    (hq : Γ ⊢[PRAAx] le one q) (hJ : Γ ⊢[PRAAx] le J' (two*(J+num 12)))
    (hH : Γ ⊢[PRAAx] le (two*H) (two*(J+num 12)))
    (hr : Fits Γ (commonBase q J) R a e) :
    Fits Γ (commonBase q J) (two*PrincipalNonzeroCorrectionLower.compactCap q J' (two*H) R)
      (1+(67+a)) (4+e) := by
  let V := commonBase q J
  have input := inputs q J J' (two*H) hq hJ hH
  have k := digit (Γ := Γ) V 2 1 (by decide)
  have up := PrincipalReportCostBound.compact _ _ _ _ input.positive input.modulus
    input.ambient input.coefficient input.box input.anchor
  have result := product k (product (sum input.positive k up) hr)
  change Fits Γ V (two*((two+PrincipalNonzeroOrdinateUpper.compactCap q J' (two*H))*R)) _ _
  rw [show max 1 66+1 = 67 by decide, show max 0 4 = 4 by decide] at result
  have e₂ : Γ ⊢[PRAAx] num 2 ≐ two := by ipra_ring
  exact le_congr (congrMul e₂ (congrMul (congrAdd e₂ (.eqRefl _)) (.eqRefl R))) (.eqRefl _)
    (by simpa only [Nat.zero_add] using result)

/-- Simultaneous magnitude bounds on the transition rate and the
retained principal-square margin in the original chart. -/
theorem retained_bounds (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let H := J+num 8
    let E := shiftFor q (two*H) H (retainedRate q J) (RetainedEulerCenterReadback.lipschitz q J)
    Fits Γ (commonBase q J) (retainedRate q J) 41 6 ∧ Fits Γ (commonBase q J) E 300 30 := by
  intro H E
  let V := commonBase q J
  let U := size q J
  let L := RetainedEulerCenterReadback.lipschitz q J
  have cover : Γ ⊢[PRAAx] le (two*H) (two*(J+num 12)) := le_of_eq_add (d := num 8) (by dsimp only [H]; ipra_ring)
  have i := inputs q J (two*H) (two*H) hq cover cover
  have grow : Γ ⊢[PRAAx] le U V := by dsimp only [V,U,commonBase]; ipra_le 31*sl (zero_le (size q J))
  have lip : Fits Γ V L 37 5 :=
    le_trans (RetainedAxisReportPrecision.report_caps q J hq).andE₁
      (mul_le_mul_left (unit (num 37)) (pw_le_pw (num 5) grow))
  have r := product (product (digit V 16 4 (by decide)) (base i.modulus)) lip
  have m := principal_square (J' := two*H) (H := H) hq cover cover r
  have w := direct i.positive lip m
  exact ⟨r,raise i.positive (by decide) (by decide) w⟩

/-- Every actual report pays for the compact principal-square retained
margin at the uniform band that meets the real-character axis disk. -/
theorem retained_precision (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let H := J+num 8
    let E := shiftFor q (two*H) H (retainedRate q J) (RetainedEulerCenterReadback.lipschitz q J)
    Γ ⊢[PRAAx] RetainedReportRadiusBudget.precisionPays q J (reportLT N) (two*E) := by
  intro J H E
  have bound := (retained_bounds q J hq).2
  have hV : Γ ⊢[PRAAx] le one (commonBase q J) :=
    (inputs q J zero zero hq (zero_le _) (zero_le _)).positive
  exact original_budget q y N _ (raise hV (by decide) (by decide)
    (product (digit _ 8 3 (by decide)) (product (digit _ 2 1 (by decide)) bound)))

/-- A uniform degree bound for the prescribed-cofinal principal margin
on every auxiliary chart met by the original contour. -/
theorem principal_shift_bound (q J H R L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let F := PrincipalRightUniformDerivative.valueCap q J
    (Γ ⊢[PRAAx] le H (J+num 12)) →
    (Γ ⊢[PRAAx] le R (num 16*q*(one+F))) →
    (Γ ⊢[PRAAx] le L (R*(num 4+(one+(one+F))))) →
    Fits Γ (commonBase q J) (shiftFor q (two*H) H R L) 415 63 := by
  intro F hH hr hl
  have cover := mul_le_mul_left two hH
  let V := commonBase q J
  let E := shiftFor q (two*H) H R L
  have mid : Γ ⊢[PRAAx] le J (two*(J+num 12)) := by ipra_le sl (zero_le J) + 24*sl (zero_le one)
  have i := inputs q J J (two*H) hq mid cover
  have k := digit (Γ := Γ) V
  have f := PrincipalReportCostBound.variation q J V i.positive i.modulus i.anchor
  have r := le_trans hr (product (product (k 16 4 (by decide)) (base i.modulus)) (sum i.positive (k 1 0 (by decide)) f))
  have ell := le_trans hl (product r (sum i.positive (k 4 2 (by decide)) (sum i.positive (k 1 0 (by decide))
    (sum i.positive (k 1 0 (by decide)) f))))
  have m := principal_square (J' := two*H) (H := H) hq cover cover r
  have w := direct i.positive ell m
  exact raise i.positive (by decide) (by decide) w

theorem variation_bound (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Fits Γ (commonBase q J) (PrincipalRightUniformDerivative.valueCap q J) 31 6 := by
  have mid : Γ ⊢[PRAAx] le J (two*(J+num 12)) := by ipra_le sl (zero_le J) + 24*sl (zero_le one)
  have i := inputs q J J zero hq mid (zero_le _)
  exact PrincipalReportCostBound.variation q J _ i.positive i.modulus i.anchor

/-- The literal principal prescribed-stage comparison and compact
inverse fit simultaneously on every original report. Both bounds allow
the actual rate and variation used by the principal collar. -/
theorem principal_prescribed (q y N H R L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let F := PrincipalRightUniformDerivative.valueCap q J
    (Γ ⊢[PRAAx] le H (J+num 12)) →
    (Γ ⊢[PRAAx] le R (num 16*q*(one+F))) →
    (Γ ⊢[PRAAx] le L (R*(num 4+(one+(one+F))))) →
    (Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*shiftFor q (two*H) H R L)
      (unit (PrincipalTaylorPrescribedBudget.prescribedStage q J (reportLT N)))) := by
  intro J F hH hr hl
  let V := commonBase q J
  let X := PrincipalPrescribedCofinalComparison.cost q J*shiftFor q (two*H) H R L
  have mid : Γ ⊢[PRAAx] le J (two*(J+num 12)) := by ipra_le sl (zero_le J) + 24*sl (zero_le one)
  have i := inputs q J J zero hq mid (zero_le _)
  have w := principal_shift_bound q J H R L hq hH hr hl
  have cost := PrincipalReportCostBound.prescribed q J V i.positive i.modulus i.anchor i.coefficient
  have pay := original_budget q y N X (raise i.positive (by decide) (by decide) (product cost w))
  have bits := le_trans (le_add_right (binaryLength X) (num 539)) pay
  have stage := PrincipalTaylorPrescribedBudget.prescribed_stage_eq (Γ := Γ) q J (reportLT N)
  have last := le_congr (.eqRefl _) stage.eqSymm (le_trans bits (le_add_right _ (num 4)))
  exact le_trans (binary_length_correct X).andE₁ (GaussianExponentialReference.unit_monotone last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalCanonicalCostBound
