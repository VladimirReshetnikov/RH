import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-! The original report split already pays the right Euler comparison clock. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerStage

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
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

private theorem exponent_product {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unit a ≐ unit b := congrAp2 powF h (.eqRefl two)

private theorem exponent_of_bound {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

private theorem strict_of_bound {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (strictBinaryLength x) (b+two) := by
  have e : Γ ⊢[PRAAx] unit (b+two) ≐ num 4*unit b :=
    ((pw_add two b two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))).eqTrans (mul_comm _ _)
  have hu := unit_positive (Γ := Γ) b
  have twice : Γ ⊢[PRAAx] le two (two*unit b) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left two hu)
  exact exponent_of_bound (le_congr (.eqRefl _) e.eqSymm
    (le_trans (add_le_add₂ twice (le_trans (Common.monus_le_self x one) h))
      (le_of_eq_add (d := unit b) (by ipra_ring))))

private theorem anchor_pays_band (J : PTm n) : Γ ⊢[PRAAx] le (J+num 8) (anchor J) := by
  let A := J+num 12
  have a₁ : Γ ⊢[PRAAx] le one A := le_trans (Common.one_le_succ (num 11)) (le_add_left _ _)
  have sq : Γ ⊢[PRAAx] le A (pw A two) :=
    le_congr (one_mul A) (Common.pw_two A).eqSymm (mul_le_mul_right A a₁)
  have h : Γ ⊢[PRAAx] le (pw A two) (pw two (num 10)*pw A two) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw A two) (unit_positive (num 10)))
  exact le_trans (le_of_eq_add (d := num 4) (by dsimp only [A]; ipra_ring)) (le_trans sq h)

private theorem value_clock_bound (v y h H B : PTm n)
    (hv : Γ ⊢[PRAAx] le v B) (hyh : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hH : Γ ⊢[PRAAx] le H (unit B)) :
    Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (num 5*B+num 8) := by
  let w := weightNumerator y h
  let X := two*H*w
  let P := pw (unit B) (num 3)
  have a : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) P := pw_le_pw (num 3) hyh
  have b : Γ ⊢[PRAAx] le (pw y (num 3)) P :=
    pw_le_pw (num 3) (le_trans (le_add_right y h) hyh)
  have eu : Γ ⊢[PRAAx] two ≐ unit one := (Common.pw_one two).eqSymm
  have cube : Γ ⊢[PRAAx] P ≐ unit (num 3*B) :=
    (pw_pow two B (num 3)).eqTrans (unit_congr (mul_comm B (num 3)))
  have cubes : Γ ⊢[PRAAx] le (pw (y+h) (num 3)+pw y (num 3)) (unit (num 3*B+one)) := by
    have eq := ((pw_add two (num 3*B) one).eqTrans (congrMul cube.eqSymm eu.eqSymm)).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] P*two ≐ P+P)
    exact le_congr (.eqRefl _) eq.eqSymm (add_le_add₂ a b)
  have e3 : Γ ⊢[PRAAx] le (num 3) (unit two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have bound : Γ ⊢[PRAAx] le X (unit (num 4*B+num 4)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring))
      (exponent_product (exponent_product (le_congr eu.eqSymm (.eqRefl _) (le_refl (unit one))) hH)
        (exponent_product e3 cubes))
  have bits := strict_of_bound bound
  change Γ ⊢[PRAAx] le (succ (succ (v+strictBinaryLength X))) (num 5*B+num 8)
  ipra_le sl hv + sl bits

private theorem derivative_exponents (q J B : PTm n)
    (hq : Γ ⊢[PRAAx] le (succ q) (unit B)) (ha : Γ ⊢[PRAAx] le (anchor J) (unit B)) :
    Γ ⊢[PRAAx] le (derivativeCap q J) (unit (num 5*B+num 27)) ⋏
      le (binaryLength (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J+
        magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J)) (num 6*B+num 35) := by
  let V := outerNumerator J
  let C := magnitude q J
  let A := anchor J
  have a : Γ ⊢[PRAAx] le (succ A) (unit (B+one)) := by
    have h := add_le_add_right one ha
    have f := add_le_add_left (unit B) (unit_positive (Γ := Γ) B)
    exact le_congr (succ_eq_add_one A).eqSymm
      (((pw_add two B one).eqTrans (congrMul (.eqRefl _) (Common.pw_one two))).eqTrans (by dsimp only [unit]; ipra_ring)).eqSymm
      (le_trans h f)
  have sq : Γ ⊢[PRAAx] le (pw (succ A) two) (unit ((B+one)*two)) :=
    le_congr (.eqRefl _) (pw_pow two (B+one) two) (pw_le_pw two a)
  have m : Γ ⊢[PRAAx] le C (unit (num 3*B+num 13)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring))
      (exponent_product (exponent_product (le_refl (unit (num 11))) hq) sq)
  have v : Γ ⊢[PRAAx] le V (unit (B+num 7)) :=
    le_trans (radius_numerators J).andE₂.andE₁
      (le_congr (.eqRefl _) (unit_congr (add_comm (num 7) B))
        (exponent_product (le_refl (unit (num 7))) ha))
  have d : Γ ⊢[PRAAx] le (derivativeCap q J) (unit (num 5*B+num 27)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring)) (exponent_product (exponent_product m v) v)
  let X := C*V*V*V
  have six : Γ ⊢[PRAAx] le X (unit (num 6*B+num 34)) :=
    le_congr (.eqRefl _) (unit_congr (by ipra_ring)) (exponent_product d v)
  let b := num 6*B+num 34
  have eq : Γ ⊢[PRAAx] unit (num 6*B+num 35) ≐ unit b+unit b :=
    ((unit_congr (by dsimp only [b]; ipra_ring : Γ ⊢[PRAAx] num 6*B+num 35 ≐ b+one)).eqTrans
      ((pw_add two b one).eqTrans (congrMul (.eqRefl _) (Common.pw_one two)))).eqTrans
      (by dsimp only [unit]; ipra_ring)
  have paid : Γ ⊢[PRAAx] le (X+X) (unit (num 6*B+num 35)) :=
    le_congr (.eqRefl _) eq.eqSymm (add_le_add₂ six six)
  exact .andI d (exponent_of_bound paid)

private theorem comparison_cost_bits (C B : PTm n) (cd : Γ ⊢[PRAAx] le C (unit (num 5*B+num 27))) :
    let X := num 29+num 448*C
    let Y := RetainedTaylorSplitQuotientError.comparisonCost (num 32) (num 16) C
    Γ ⊢[PRAAx] le (binaryLength X) (num 5*B+num 36) ⋏ le (binaryLength Y) (num 5*B+num 37) := by
  intro X Y
  let D := unit (num 5*B+num 27)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have x : Γ ⊢[PRAAx] le X (num 512*D) := by
    have a := mul_le_mul_left (num 448) cd
    have b := mul_le_mul_left (num 29) hD
    have z : Γ ⊢[PRAAx] le X (num 477*D) :=
      le_congr (.eqRefl X) (by ipra_ring)
        (add_le_add₂ (le_congr (Common.mul_one_right _) (.eqRefl _) b) a)
    exact le_trans z (le_of_eq_add (d := num 35*D) (by ipra_ring))
  have y' : Γ ⊢[PRAAx] le Y (num 1024*D) := by
    have a := mul_le_mul_left (num 512) cd
    have b := mul_le_mul_left (num 32) hD
    have z : Γ ⊢[PRAAx] le Y (num 544*D) :=
      le_congr (by unfold Y RetainedTaylorSplitQuotientError.comparisonCost; ipra_ring)
        (by ipra_ring) (add_le_add₂ (le_congr (Common.mul_one_right _) (.eqRefl _) b) a)
    exact le_trans z (le_of_eq_add (d := num 480*D) (by ipra_ring))
  have toPow (j a : PTm n) (eq : Γ ⊢[PRAAx] a ≐ unit j) :
      Γ ⊢[PRAAx] a*D ≐ unit (num 5*B+num 27+j) :=
    (congrMul eq (.eqRefl D)).eqTrans ((pw_add two j (num 5*B+num 27)).eqSymm.eqTrans
      (unit_congr (by ipra_ring)))
  have xb : Γ ⊢[PRAAx] le (binaryLength X) (num 5*B+num 36) :=
    exponent_of_bound (le_congr (.eqRefl _) ((toPow (num 9) (num 512) (pw_numeral 2 9).eqSymm).eqTrans
      (unit_congr (by ipra_ring))) x)
  have yb : Γ ⊢[PRAAx] le (binaryLength Y) (num 5*B+num 37) :=
    exponent_of_bound (le_congr (.eqRefl _) ((toPow (num 10) (num 1024) (pw_numeral 2 10).eqSymm).eqTrans
      (unit_congr (by ipra_ring))) y')
  exact .andI xb yb

private theorem report_split_pays_clock (r q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (vb : Γ ⊢[PRAAx] le r (num 5*majorantBits q J+num 8)) :
    Γ ⊢[PRAAx] le (comparisonStage r q J) (succ (reportSplitStage q J L)) := by
  let B := majorantBits q J
  let s := observationPrecision (succ r) q J
  let C := derivativeCap q J
  let V := outerNumerator J
  let W := magnitude q J*V*V*V
  let X := RetainedRightScheduledEulerQuotient.comparisonCost q J
  let Y := RetainedTaylorSplitQuotientError.comparisonCost (num 32) (num 16) C
  have caps := majorant_caps q J hq
  have ds := derivative_exponents q J B caps.andE₂.andE₂ caps.andE₂.andE₁
  have cb := comparison_cost_bits C B ds.andE₁
  have xb : Γ ⊢[PRAAx] le (binaryLength X) (num 5*B+num 36) := cb.andE₁
  have yb : Γ ⊢[PRAAx] le (binaryLength Y) (num 5*B+num 37) := cb.andE₂
  have fit : Γ ⊢[PRAAx] le (comparisonStage r q J) (num 36*B+num 735) := by
    change Γ ⊢[PRAAx] le
      ((succ s+binaryLength (W+W)+succ s+num 2)+num 543+(succ r+binaryLength Y+num 5))
      (num 36*B+num 735)
    have sb : Γ ⊢[PRAAx] le s (num 10*B+num 51) := by
      change Γ ⊢[PRAAx] le (succ r+num 6+binaryLength X) (num 10*B+num 51)
      ipra_le sl vb + sl xb
    have wb : Γ ⊢[PRAAx] le (binaryLength (W+W)) (num 6*B+num 35) := ds.andE₂
    ipra_le 2*sl sb + sl wb + sl vb + sl yb
  have h128 : Γ ⊢[PRAAx] le (unit (num 10)) (num 128*L) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] num 128*num 8 ≐ num 1024).eqTrans (pw_numeral 2 10).eqSymm)
      (.eqRefl _) (mul_le_mul_left (num 128) hL)
  have bits : Γ ⊢[PRAAx] le (num 10) (binaryLength (num 128*L)) :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans h128 (binary_length_correct _).andE₁)
  have lower : Γ ⊢[PRAAx] le (num 123*B+num 4) (prescribedStage q J L) :=
    le_congr (by ipra_ring) (prescribed_stage_eq q J L).eqSymm
      (add_le_add_right (num 4) (mul_le_mul_left B (add_le_add_left (num 13) (mul_le_mul_left (num 11) bits))))
  have margin : Γ ⊢[PRAAx] le (num 36*B+num 735) (num 123*B+num 4) := by
    have hB : Γ ⊢[PRAAx] le (num 18) B := caps.andE₁
    ipra_le 41*sl hB + 46*sl (zero_le B) + sl (zero_le (num 7))
  have positive := le_trans (Common.one_le_succ (num 3)) (le_trans (le_add_left (num 4) _) lower)
  exact le_trans fit (le_congr (.eqRefl _) (Common.pos_of_one_le positive)
    (le_trans margin lower))

/-- The observation level used by the actual right window is linear in
the bit length of the report majorant. -/
theorem euler_observation_bound (v q J y h H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q J))
    (hy : Γ ⊢[PRAAx] le (y+h) (J+num 8)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let B := majorantBits q J
    Γ ⊢[PRAAx] le (observationPrecision (succ (valueClock v y h H)) q J) (num 10*B+num 51) := by
  intro B
  let r := valueClock v y h H
  let C := derivativeCap q J
  let X := RetainedRightScheduledEulerQuotient.comparisonCost q J
  have caps := majorant_caps q J hq
  have band := le_trans (anchor_pays_band (Γ := Γ) J) caps.andE₂.andE₁
  have late := value_clock_bound v y h H B hv (le_trans hy band) (le_trans hH band)
  have rb : Γ ⊢[PRAAx] le r (num 5*B+num 8) :=
    le_trans (le_succ_self r) (le_trans (le_succ_self (succ r)) late)
  have ds := derivative_exponents q J B caps.andE₂.andE₂ caps.andE₂.andE₁
  have xb : Γ ⊢[PRAAx] le (binaryLength X) (num 5*B+num 36) :=
    (comparison_cost_bits C B ds.andE₁).andE₁
  change Γ ⊢[PRAAx] le (succ r+num 6+binaryLength X) (num 10*B+num 51)
  ipra_le sl rb + sl xb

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
  let B := majorantBits q J
  have band := le_trans (anchor_pays_band (Γ := Γ) J) (majorant_caps q J hq).andE₂.andE₁
  have late := value_clock_bound v y h H B hv (le_trans hy band) (le_trans hH band)
  have early : Γ ⊢[PRAAx] le r (num 5*B+num 8) :=
    le_trans (le_succ_self r) (le_trans (le_succ_self (succ r)) late)
  exact .andI (report_split_pays_clock r q J L hq hL early)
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
  let A := y+h+one
  let C := pw (num 10) (num 6)*pw (q+num 20) two
  have hC : Γ ⊢[PRAAx] le one C :=
    GaussianRationalHorner.positive_product _ _
      (BlockChain.one_le_pw' (Common.one_le_succ (num 9)) (num 6))
      (BlockChain.one_le_pw' (le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)) two)
  have floor : Γ ⊢[PRAAx] le A J :=
    le_trans (le_base_pw (Common.one_le_succ (num 2)))
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw A (num 3)) hC))
        (le_add_left _ _))
  have ytop := le_trans (le_add_right (y+h) one) (le_trans floor (le_add_right J (num 8)))
  exact report_split_pays_euler v q J (reportLT n₀) y h H hq (report_length_paid n₀ hn₀) hv ytop hH

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerStage
