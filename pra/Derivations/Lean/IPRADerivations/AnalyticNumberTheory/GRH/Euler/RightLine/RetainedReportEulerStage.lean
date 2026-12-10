import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! The original report split already pays the right Euler comparison clock. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerStage

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportJT reportHT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open QuarticTaylorBudgets (strictBinaryLength)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedRightContourValueTransfer (valueClock weightNumerator)
open RetainedRightReturnedEulerQuotient (comparisonStage)
open RetainedRightScheduledEulerQuotient (observationPrecision)
open RetainedTaylorDegreeBudget (magnitude outerNumerator radius_numerators)
open RetainedTaylorUniformDerivativeBound (derivativeCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem exponent_product {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  GaussianRootScheduleOrder.unit_mul_bound hx hy

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unit a ≐ unit b := congrAp2 powF h (.eqRefl two)

private theorem exponent_of_bound {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  GaussianRootScheduleOrder.binary_length_le_of_le_pow x b h

private theorem strict_of_bound {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (strictBinaryLength x) (b+two) := by
  have he := natEq (show Γ ⊢[PRAAx] unit (b+two) ≐ num 4*unit b from
    ((pw_add two b two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))).eqTrans (mul_comm _ _))
  exact exponent_of_bound (le_trans (add_le_add_left two (le_trans (Common.monus_le_self x one) h))
    (by ipra_le 2 * sl (unit_positive b) + 𝔞 (unit b) with he))

private theorem anchor_pays_band (J : PTm n) : Γ ⊢[PRAAx] le (J+num 8) (anchor J) := by
  have hsq := natEq (Common.pw_two (Γ := Γ) (J+num 12))
  change Γ ⊢[PRAAx] le (J+num 8) (unit (num 10)*pw (J+num 12) two)
  ipra_le 𝔞 (pw (J+num 12) two) * sl (unit_positive (num 10)) + 𝔞 J * 𝔞 J + 23 * 𝔞 J + 136 with hsq

private theorem value_clock_bound (v y h H B : PTm n)
    (hv : Γ ⊢[PRAAx] le v B) (hyh : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hH : Γ ⊢[PRAAx] le H (unit B)) :
    Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (num 5*B+num 8) := by
  let w := weightNumerator y h; let X := two*H*w; let P := pw (unit B) (num 3)
  have a : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) P := pw_le_pw (num 3) hyh
  have b : Γ ⊢[PRAAx] le (pw y (num 3)) P := pw_le_pw (num 3) (le_trans (le_add_right y h) hyh)
  have cube : Γ ⊢[PRAAx] P ≐ unit (num 3*B) := (pw_pow two B (num 3)).eqTrans (unit_congr (mul_comm B (num 3)))
  have hc := natEq (show Γ ⊢[PRAAx] unit (num 3*B+one) ≐ P*two from
    (pw_add two (num 3*B) one).eqTrans (congrMul cube.eqSymm (Common.pw_one two)))
  have cubes : Γ ⊢[PRAAx] le (pw (y+h) (num 3)+pw y (num 3)) (unit (num 3*B+one)) := by
    ipra_le sl a + sl b with hc
  have bound : Γ ⊢[PRAAx] le X (unit (num 4*B+num 4)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring))
      (exponent_product (exponent_product (le_congr (Common.pw_one two) (.eqRefl _) (le_refl (unit one))) hH)
        (exponent_product (le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))) cubes))
  have bits := strict_of_bound bound
  change Γ ⊢[PRAAx] le (succ (succ (v+strictBinaryLength X))) (num 5*B+num 8)
  ipra_le sl hv + sl bits

private theorem derivative_exponents (q J B : PTm n)
    (hq : Γ ⊢[PRAAx] le (succ q) (unit B)) (ha : Γ ⊢[PRAAx] le (anchor J) (unit B)) :
    Γ ⊢[PRAAx] le (derivativeCap q J) (unit (num 5*B+num 27)) ⋏
      le (binaryLength (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J+
        magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J)) (num 6*B+num 35) := by
  let V := outerNumerator J; let C := magnitude q J; let A := anchor J
  have he1 := natEq (show Γ ⊢[PRAAx] unit (B+one) ≐ unit B*two from
    (pw_add two B one).eqTrans (congrMul (.eqRefl _) (Common.pw_one two)))
  have a : Γ ⊢[PRAAx] le (succ A) (unit (B+one)) := by ipra_le sl ha + sl (unit_positive B) with he1
  have sq : Γ ⊢[PRAAx] le (pw (succ A) two) (unit ((B+one)*two)) :=
    le_congr (.eqRefl _) (pw_pow two (B+one) two) (pw_le_pw two a)
  have m : Γ ⊢[PRAAx] le C (unit (num 3*B+num 13)) := le_congr (.eqRefl _) (unit_congr (by ipra_ring))
    (exponent_product (exponent_product (le_refl (unit (num 11))) hq) sq)
  have v : Γ ⊢[PRAAx] le V (unit (B+num 7)) := le_trans (radius_numerators J).andE₂.andE₁
    (le_congr (.eqRefl _) (unit_congr (add_comm (num 7) B)) (exponent_product (le_refl (unit (num 7))) ha))
  have d : Γ ⊢[PRAAx] le (derivativeCap q J) (unit (num 5*B+num 27)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring)) (exponent_product (exponent_product m v) v)
  let X := C*V*V*V; let b := num 6*B+num 34
  have six : Γ ⊢[PRAAx] le X (unit b) :=
    le_congr (.eqRefl _) (unit_congr (by dsimp only [b]; ipra_ring)) (exponent_product d v)
  have he2 := natEq (show Γ ⊢[PRAAx] unit (num 6*B+num 35) ≐ unit b*two from
    ((unit_congr (by dsimp only [b]; ipra_ring : Γ ⊢[PRAAx] num 6*B+num 35 ≐ b+one)).eqTrans
      (pw_add two b one)).eqTrans (congrMul (.eqRefl _) (Common.pw_one two)))
  exact .andI d (exponent_of_bound (by change Γ ⊢[PRAAx] le (X+X) (unit (num 6*B+num 35)); ipra_le 2 * sl six with he2))

private theorem comparison_cost_bits (C B : PTm n) (cd : Γ ⊢[PRAAx] le C (unit (num 5*B+num 27))) :
    let X := num 29+num 448*C
    let Y := RetainedTaylorSplitQuotientError.comparisonCost (num 32) (num 16) C
    Γ ⊢[PRAAx] le (binaryLength X) (num 5*B+num 36) ⋏ le (binaryLength Y) (num 5*B+num 37) := by
  intro X Y
  let D := unit (num 5*B+num 27); have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have x : Γ ⊢[PRAAx] le X (num 512*D) := by dsimp only [X]; ipra_le 448 * sl cd + 29 * sl hD + 35 * 𝔞 D
  have y' : Γ ⊢[PRAAx] le Y (num 1024*D) := by
    dsimp only [Y, RetainedTaylorSplitQuotientError.comparisonCost]; ipra_le 512 * sl cd + 32 * sl hD + 480 * 𝔞 D
  have toPow (j a : PTm n) (eq : Γ ⊢[PRAAx] a ≐ unit j) : Γ ⊢[PRAAx] a*D ≐ unit (num 5*B+num 27+j) :=
    (congrMul eq (.eqRefl D)).eqTrans ((pw_add two j (num 5*B+num 27)).eqSymm.eqTrans (unit_congr (by ipra_ring)))
  exact .andI
    (exponent_of_bound (le_congr (.eqRefl _) ((toPow (num 9) (num 512) (pw_numeral 2 9).eqSymm).eqTrans (unit_congr (by ipra_ring))) x))
    (exponent_of_bound (le_congr (.eqRefl _) ((toPow (num 10) (num 1024) (pw_numeral 2 10).eqSymm).eqTrans (unit_congr (by ipra_ring))) y'))

private theorem report_split_pays_clock (r q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (vb : Γ ⊢[PRAAx] le r (num 5*majorantBits q J+num 8)) :
    Γ ⊢[PRAAx] le (comparisonStage r q J) (succ (reportSplitStage q J L)) := by
  let B := majorantBits q J; let s := observationPrecision (succ r) q J; let C := derivativeCap q J
  let V := outerNumerator J; let W := magnitude q J*V*V*V; let X := RetainedRightScheduledEulerQuotient.comparisonCost q J
  let Y := RetainedTaylorSplitQuotientError.comparisonCost (num 32) (num 16) C
  have caps := majorant_caps q J hq
  have ds := derivative_exponents q J B caps.andE₂.andE₂ caps.andE₂.andE₁
  have cb := comparison_cost_bits C B ds.andE₁
  have fit : Γ ⊢[PRAAx] le (comparisonStage r q J) (num 36*B+num 735) := by
    change Γ ⊢[PRAAx] le ((succ s+binaryLength (W+W)+succ s+num 2)+num 543+(succ r+binaryLength Y+num 5)) (num 36*B+num 735)
    have sb : Γ ⊢[PRAAx] le s (num 10*B+num 51) := by
      change Γ ⊢[PRAAx] le (succ r+num 6+binaryLength X) (num 10*B+num 51)
      dsimp only [B, X, RetainedRightScheduledEulerQuotient.comparisonCost, C] at *
      ipra_le sl vb + sl cb.andE₁
    ipra_le 2 * sl sb + sl ds.andE₂ + sl vb + sl cb.andE₂
  have bits := LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
    (le_trans (le_congr (pw_numeral 2 10).eqSymm (.eqRefl _)
      (show Γ ⊢[PRAAx] le (num 1024) (num 128*L) from by ipra_le 128 * sl hL)) (binary_length_correct (num 128*L)).andE₁)
  have hps : Γ ⊢[PRAAx] prescribedStage q J L ≐ B*(num 13+num 11*binaryLength (num 128*L))+num 4 := prescribed_stage_eq q J L
  have eps := natEq hps
  have lower : Γ ⊢[PRAAx] le (num 123*B+num 4) (prescribedStage q J L) := by ipra_le 11 * 𝔞 B * sl bits with eps
  have margin : Γ ⊢[PRAAx] le (num 36*B+num 735) (num 123*B+num 4) := by ipra_le 41 * sl caps.andE₁ + 46 * 𝔞 B + 7
  exact le_trans fit (le_congr (.eqRefl _) (Common.pos_of_one_le (by ipra_le sl lower + 123 * 𝔞 B + 3)) (le_trans margin lower))

/-- The observation level used by the actual right window is linear in
the bit length of the report majorant. -/
theorem euler_observation_bound (v q J y h H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q J))
    (hy : Γ ⊢[PRAAx] le (y+h) (J+num 8)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let B := majorantBits q J
    Γ ⊢[PRAAx] le (observationPrecision (succ (valueClock v y h H)) q J) (num 10*B+num 51) := by
  intro B
  let r := valueClock v y h H; let C := derivativeCap q J; let X := RetainedRightScheduledEulerQuotient.comparisonCost q J
  have caps := majorant_caps q J hq; have band := le_trans (anchor_pays_band (Γ := Γ) J) caps.andE₂.andE₁
  have late := value_clock_bound v y h H B hv (le_trans hy band) (le_trans hH band)
  have xb := (comparison_cost_bits C B (derivative_exponents q J B caps.andE₂.andE₂ caps.andE₂.andE₁).andE₁).andE₁
  change Γ ⊢[PRAAx] le (succ r+num 6+binaryLength X) (num 10*B+num 51)
  dsimp only [r, X, RetainedRightScheduledEulerQuotient.comparisonCost, C] at *
  ipra_le sl late + sl xb + 2

/-- The prescribed split pays both right-edge Euler clocks through the
bit length of the original report majorant. -/
theorem report_split_pays_euler (v q J L y h H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q J))
    (hy : Γ ⊢[PRAAx] le (y+h) (J+num 8)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let r := valueClock v y h H
    let k := succ (reportSplitStage q J L)
    Γ ⊢[PRAAx] le (comparisonStage r q J) k ⋏ le (comparisonStage (succ (succ r)) q J) k := by
  intro r k
  have band := le_trans (anchor_pays_band (Γ := Γ) J) (majorant_caps q J hq).andE₂.andE₁
  have late := value_clock_bound v y h H (majorantBits q J) hv (le_trans hy band) (le_trans hH band)
  exact .andI (report_split_pays_clock r q J L hq hL (by ipra_le sl late + 2))
    (report_split_pays_clock (succ (succ r)) q J L hq hL late)

/-- On the actual report, the smoothing endpoint lies below the chosen
height. Its prescribed split pays the two-cutoff Euler clock. -/
theorem original_report_pays_euler (v n₀ q y H : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    let r := valueClock v y h H
    let k := succ (reportSplitStage q J (reportLT n₀))
    Γ ⊢[PRAAx] le (comparisonStage r q J) k ⋏ le (comparisonStage (succ (succ r)) q J) k := by
  intro h J r k
  let A := y+h+one; let C := pw (num 10) (num 6)*pw (q+num 20) two
  have hC : Γ ⊢[PRAAx] le one C := GaussianRationalHorner.positive_product _ _
    (BlockChain.one_le_pw' (Common.one_le_succ (num 9)) (num 6))
    (BlockChain.one_le_pw' (le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)) two)
  have ytop : Γ ⊢[PRAAx] le (y+h) (J+num 8) := le_trans (le_add_right (y+h) one)
    (le_trans (le_base_pw (Common.one_le_succ (num 2))) (by
      change Γ ⊢[PRAAx] le (pw A (num 3)) ((h+num 10+C*pw A (num 3))+num 8); ipra_le 𝔞 (pw A (num 3)) * sl hC + 𝔞 h + 18))
  exact report_split_pays_euler v q J (reportLT n₀) y h H hq (report_length_paid n₀ hn₀) hv ytop hH

/-- The real finite-difference denominator depends on the report majorant
rather than on the physical contour mesh. -/
def principalDifferenceDenominator (q J : PTm n) : PTm n :=
  unit (num 10*majorantBits q J)

/-- The original source resolution pays the finite-difference roundoff,
while the separate real step pays the derivative error. Each radius uses
half the requested dyadic allowance. -/
theorem principal_difference_step_paid (v q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le v (majorantBits q J)) :
    let T := principalDifferenceDenominator q J
    let Q := unit (succ v)
    let D := num 16*resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le ((num 8*(derivativeCap q J*outerNumerator J))*Q) T ⋏
      le ((num 288*anchor J*T)*Q) D := by
  intro T Q D
  let B := majorantBits q J; let A := anchor J; let C := derivativeCap q J
  let V := outerNumerator J; let H := precisionExponentT q L (J+num 8)
  have caps := majorant_caps q J hq; have hB : Γ ⊢[PRAAx] le (num 18) B := caps.andE₁
  have hA : Γ ⊢[PRAAx] le A (unit B) := caps.andE₂.andE₁
  have cd := (derivative_exponents q J B caps.andE₂.andE₂ hA).andE₁
  have vb : Γ ⊢[PRAAx] le V (unit (B+num 7)) := le_trans (radius_numerators J).andE₂.andE₁
    (le_congr (.eqRefl _) (unit_congr (add_comm (num 7) B)) (exponent_product (le_refl (unit (num 7))) hA))
  have qBound : Γ ⊢[PRAAx] le Q (unit (B+one)) := pw_le_pw_exp Common.one_le_two (by ipra_le sl hv)
  have early : Γ ⊢[PRAAx] le ((num 8*(C*V))*Q) (unit (num 7*B+num 38)) := le_congr (.eqRefl _) (unit_congr (by ipra_ring))
    (exponent_product (exponent_product (le_congr (pw_numeral 2 3) (.eqRefl _) (le_refl _)) (exponent_product cd vb)) qBound)
  have coeff : Γ ⊢[PRAAx] le (num 288) (unit (num 9)) := le_congr (.eqRefl _) (pw_numeral 2 9).eqSymm (by ipra_le 224)
  have late : Γ ⊢[PRAAx] le ((num 288*A*T)*Q) (unit (num 12*B+num 10)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring))
      (exponent_product (exponent_product (exponent_product coeff hA) (le_refl (unit (num 10*B)))) qBound)
  have hH : Γ ⊢[PRAAx] le (num 12*B+num 10) H := by
    change Γ ⊢[PRAAx] le (num 12*B+num 10) (B*(num 13+num 11*binaryLength (num 128*L)))
    ipra_le sl hB + 11 * 𝔞 B * 𝔞 (binaryLength (num 128*L)) + 8
  exact .andI (le_trans early (pw_le_pw_exp Common.one_le_two (by ipra_le 3 * sl hB + 16)))
    (le_trans late (le_trans (pw_le_pw_exp Common.one_le_two (le_trans hH (le_succ_self H))) (by
      change Γ ⊢[PRAAx] le (unit (succ H)) (num 16*unit (succ H)); ipra_le 15 * 𝔞 (unit (succ H)))))

/-- The combined derivative and roundoff radius is at most the
requested dyadic tolerance on the unchanged original report. -/
theorem principal_difference_radius_paid (v q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le v (majorantBits q J)) :
    let T := principalDifferenceDenominator q J
    let D := num 16*resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le (((num 8*(derivativeCap q J*outerNumerator J))*D+
      num 288*anchor J*(T*T))*unit v) (T*D) := by
  intro T D
  have h := principal_difference_step_paid v q J L hq hv
  have ed := natEq (show Γ ⊢[PRAAx] unit (succ v) ≐ unit v*two from pw_succ two v)
  exact Common.mul_cancel_le Common.one_le_two (by
    dsimp only [T, D] at *
    ipra_le 16 * 𝔞 (resolutionT q L (J+num 8)) * sl h.andE₁ + 𝔞 (principalDifferenceDenominator q J) * sl h.andE₂ with
      (128 * 𝔞 (derivativeCap q J) * 𝔞 (outerNumerator J) * 𝔞 (resolutionT q L (J+num 8)) +
        288 * 𝔞 (anchor J) * 𝔞 (principalDifferenceDenominator q J) * 𝔞 (principalDifferenceDenominator q J)) * ed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerStage
