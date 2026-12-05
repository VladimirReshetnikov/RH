import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformSplitTransfer

/-! Finite cutoff and clock choices for the original principal Euler window. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalFiniteEulerSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock phase_clock_le_source)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator innerNumerator)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff cutoff_pays_report)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorCommonCutoff (cutoffCostAt)
open PrincipalTaylorQuarterCoefficientBound (commonCoefficientCap)
open PrincipalTaylorUniformCoefficientBound (sourceCoefficientCap)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedPrimePowerEulerName (shell clock)
open RetainedReportEulerStage
  (principalDifferenceDenominator principal_difference_radius_paid principal_difference_step_paid)
open RetainedTaylorDegreeBudget (magnitude blockSize radius_numerators)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourValueTransfer (weightNumerator)
open RetainedTaylorSplitQuotientError (comparisonCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (q J : PTm n) : PTm n := num 12*majorantBits q J

def sampleClock (q J L : PTm n) : PTm n :=
  sourceWeightClock q J L (principalDifferenceDenominator q J)+clock (observation q J)

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl two)

private theorem exponent_le {X b : PTm n} (h : Γ ⊢[PRAAx] le X (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength X) b :=
  (lt_or_le b (binaryLength X)).orE
    (.botE _ ((binary_length_minimal X b Prf.hyp0).impE h.wk)) Prf.hyp0

private theorem length_exponent_floor (L : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] le two (binaryLength (num 128*L)) := by
  let W := num 128*L
  have large : Γ ⊢[PRAAx] le (num 1024) W :=
    le_congr (by ipra_ring) (.eqRefl W) (mul_le_mul_left (num 128) hL)
  refine .orE (lt_or_le (binaryLength W) two) ?_ Prf.hyp0
  have limited : lt (binaryLength W) two :: Γ ⊢[PRAAx] le (unit (binaryLength W)) two :=
    le_congr (.eqRefl _) (Common.pw_one two)
      (pw_le_pw_exp Common.one_le_two (Common.le_of_lt_succ Prf.hyp0))
  have noRoom : lt (binaryLength W) two :: Γ ⊢[PRAAx] lt two (num 1024) :=
    le_of_eq_add (d := num 1021) (by ipra_ring)
  exact le_lt_absurd _ (le_trans large.wk (le_trans (binary_length_correct W).andE₁.wk limited)) noRoom

/-- The fixed real difference step, the Euler cutoff and both evaluator
clocks satisfy the hypotheses of the original mixed window comparison. -/
theorem mixed_euler_schedule (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let s := observation q J
    let T := principalDifferenceDenominator q J
    let X := dyadic (shell s)
    let Y := unit (shell s)
    let p := sampleClock q J L
    Γ ⊢[PRAAx] le one T ⋏ le one X ⋏ le X (cutoff q J L) ⋏ le (binaryLength X) T ⋏
      le (sourceWeightClock q J L T) p ⋏ le (clock s) p ⋏ le one Y ⋏ (Y*Y ≐ X) := by
  intro s T X Y p
  let B := majorantBits q J
  let E := precisionExponentT q L (J+num 8)
  let d := num 24*B+num 10
  have hB : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have x : Γ ⊢[PRAAx] X ≐ unit d := unit_congr (by dsimp only [s,observation,shell,d]; ipra_ring)
  have room : Γ ⊢[PRAAx] le d E := by
    change Γ ⊢[PRAAx] le (num 24*B+num 10) (B*(num 13+num 11*binaryLength (num 128*L)))
    have band := mul_le_mul_left B (length_exponent_floor L hL)
    ipra_le 11*sl band + sl hB + 10*sl (zero_le B) + sl (zero_le (num 8))
  have rise : Γ ⊢[PRAAx] le X (resolutionT q L (J+num 8)) :=
    le_congr x.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two (le_trans room (le_succ_self E)))
  have cutoffBound : Γ ⊢[PRAAx] le X (cutoff q J L) :=
    le_trans rise (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _
      (Common.one_le_succ (num 15)))) (cutoff_pays_report q J L hq))
  have lenX : Γ ⊢[PRAAx] le (binaryLength X) d := exponent_le (le_congr x.eqSymm (.eqRefl _) (le_refl _))
  have size : Γ ⊢[PRAAx] le d (num 32*B) := by
    dsimp only [d]
    ipra_le sl hB + 7*sl (zero_le B) + sl (zero_le (num 8))
  have Bpower : Γ ⊢[PRAAx] le B (unit B) := le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have prod : Γ ⊢[PRAAx] le (num 32*B) (unit (B+num 5)) :=
    le_congr (.eqRefl _) ((pw_add two B (num 5)).eqTrans
      (congrMul (.eqRefl _) (pw_numeral 2 5))).eqSymm
      (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ Bpower))
  have fit : Γ ⊢[PRAAx] le (B+num 5) (num 10*B) := by
    ipra_le sl hB + 8*sl (zero_le B) + sl (zero_le (num 13))
  have lenT : Γ ⊢[PRAAx] le (binaryLength X) T :=
    le_trans lenX (le_trans size (le_trans prod (pw_le_pw_exp Common.one_le_two fit)))
  have square : Γ ⊢[PRAAx] Y*Y ≐ X :=
    ((Common.pw_two Y).eqSymm.eqTrans (pw_pow two (shell s) two)).eqTrans (unit_congr (mul_comm _ _))
  exact .andI (unit_positive _) (.andI (unit_positive _) (.andI cutoffBound (.andI lenT
    (.andI (le_add_right _ _) (.andI (le_add_left _ _) (.andI (unit_positive _) square))))))

private theorem phase_below_report_height (q y : PTm n) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (phaseBudget y h) (reportJT q y) := by
  intro h
  let J := reportJT q y
  let C := pw (y+h+one) (num 3)
  let Q := pw (q+num 20) two
  let M : PTm n := pw (num 10) (num 6)
  have cq : Γ ⊢[PRAAx] le one Q := pw_one_le (le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)) two
  have m : Γ ⊢[PRAAx] le two M := le_congr (.eqRefl _) (pw_numeral 10 6).eqSymm
    (le_of_eq_add (d := num 999998) (by ipra_ring))
  have c : Γ ⊢[PRAAx] le (phaseBudget y h) (two*C) := by
    have t : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) C := pw_le_pw _ (le_add_right _ _)
    have b : Γ ⊢[PRAAx] le (pw y (num 3)) C :=
      pw_le_pw (num 3) (le_trans (le_add_right y h) (le_add_right (y+h) one))
    exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ t b)
  have below : Γ ⊢[PRAAx] le (two*C) J :=
    le_trans (mul_le_mul_right C (le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul m cq)))
      (le_add_left _ _)
  exact le_trans c below

private theorem report_height_phase_paid (q y H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (H*phaseBudget y h) (unit (majorantBits q J)) := by
  intro h J
  let V := J+num 12
  have floor : Γ ⊢[PRAAx] le (phaseBudget y h) J := phase_below_report_height q y
  have hV : Γ ⊢[PRAAx] le H V := le_trans hH (le_of_eq_add (d := num 4) (by dsimp only [V]; ipra_ring))
  have jV : Γ ⊢[PRAAx] le J V := le_add_right _ _
  have Hphase : Γ ⊢[PRAAx] le (H*phaseBudget y h) (pw V two) :=
    le_congr (.eqRefl _) (Common.pw_two V).eqSymm (Common.mul_le_mul hV (le_trans floor jV))
  have anchorBound : Γ ⊢[PRAAx] le (pw V two) (anchor J) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw V two) (unit_positive (num 10)))
  exact le_trans Hphase (le_trans anchorBound (majorant_caps q J hq).andE₂.andE₁)

/-- The total weight multiplier on the actual report window is at most
the report majorant scale. The cubic floor in the height pays for both
cubics in the right quadrature weight. -/
theorem report_window_weight_paid (q y H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le ((two*H)*weightNumerator y h) ((num 6*h)*unit (majorantBits q J)) := by
  intro h J
  have limit := report_height_phase_paid q y H hq hH
  have scale : Γ ⊢[PRAAx] le (num 6) (num 6*h) :=
    le_congr (Common.mul_one_right (num 6)) (.eqRefl _) (mul_le_mul_left (num 6) hh)
  exact le_congr (by dsimp only [weightNumerator]; ipra_ring) (.eqRefl _)
    (Common.mul_le_mul scale limit)

/-- The principal observation includes the requested precision and the
bit length of the phase cost at the upper marked height. -/
theorem report_phase_observation_paid (v q y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (v+binaryLength (num 24*succ J*phaseBudget y h)) (observation q J) := by
  intro h J
  let B := majorantBits q J
  let E := num 24*succ J*phaseBudget y h
  have band : Γ ⊢[PRAAx] le (succ J) (J+num 8) :=
    le_of_eq_add (d := num 7) (by ipra_ring)
  have phase : Γ ⊢[PRAAx] le (succ J*phaseBudget y h) (unit B) :=
    report_height_phase_paid q y (succ J) hq band
  have factor : Γ ⊢[PRAAx] le (num 24) (num 32) :=
    le_of_eq_add (d := num 8) (by ipra_ring)
  have times : Γ ⊢[PRAAx] le E (num 32*unit B) :=
    le_congr (by dsimp only [E]; ipra_ring) (.eqRefl _) (Common.mul_le_mul factor phase)
  have power : Γ ⊢[PRAAx] unit (B+num 5) ≐ num 32*unit B :=
    ((pw_add two B (num 5)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 5))).eqTrans (mul_comm _ _)
  have length := exponent_le (le_congr (.eqRefl E) power.eqSymm times)
  have hB : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have reserve : Γ ⊢[PRAAx] le (B+(B+num 5)) (observation q J) := by
    change Γ ⊢[PRAAx] le (B+(B+num 5)) (num 12*B)
    ipra_le sl hB + 9*sl (zero_le B) + sl (zero_le (num 13))
  exact le_trans (add_le_add₂ hv length) reserve

/-- The chosen finite Euler cutoff covers the support of the original
two-cutoff smoothing term. -/
theorem report_ramp_covered (q y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (y+h) (dyadic (shell (observation q J))) := by
  intro h J
  let B := majorantBits q J
  let V := J+num 12
  have base : Γ ⊢[PRAAx] le (y+h) (phaseBudget y h) :=
    le_trans (le_base_pw (Common.one_le_succ (num 2))) (le_add_right _ _)
  have anchorBound : Γ ⊢[PRAAx] le (pw V two) (anchor J) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw V two) (unit_positive (num 10)))
  have toAnchor : Γ ⊢[PRAAx] le J (anchor J) :=
    le_trans (show Γ ⊢[PRAAx] le J V from le_add_right _ _)
      (le_trans (le_base_pw Common.one_le_two) anchorBound)
  have cap : Γ ⊢[PRAAx] le (y+h) (unit B) :=
    le_trans base (le_trans (phase_below_report_height q y)
      (le_trans toAnchor (majorant_caps q J hq).andE₂.andE₁))
  have exponent : Γ ⊢[PRAAx] le B (two*shell (observation q J)) := by
    change Γ ⊢[PRAAx] le B (two*(num 12*B+num 5))
    ipra_le 23*sl (zero_le B)+10
  exact le_trans cap (pw_le_pw_exp Common.one_le_two exponent)

private theorem literal_coefficient_cap (q J : PTm n) :
    Γ ⊢[PRAAx] le (sourceCoefficientCap q J) (magnitude q J) := by
  let A := anchor J
  let C := cutoffCostAt 3 q A
  have tail : Γ ⊢[PRAAx] le (monus A one+A+one) (A+A+one) :=
    add_le_add_right one (add_le_add_right A (Common.monus_le_self A one))
  have cap : Γ ⊢[PRAAx] le (sourceCoefficientCap q J) (num 5+(C+(A+A+one))) :=
    add_le_add_left (num 5) (add_le_add_left C tail)
  have cutoff : Γ ⊢[PRAAx] C ≐ num 144*q*A*A+num 8*q*A+num 36*A*A+num 4*A := by
    change Γ ⊢[PRAAx] (A+A)*(two*(q*two)*(num 18*A)+two*(q*two))+
      ((num 4*succ (two*succ (num 3)))*A*A+num 4*A) ≐ _
    ipra_ring
  have mag : Γ ⊢[PRAAx] magnitude q J ≐ num 2048*succ q*(succ A*succ A) :=
    congrMul (congrMul (pw_numeral 2 11) (.eqRefl _)) (Common.pw_two (succ A))
  refine le_trans cap (le_congr (congrAdd (.eqRefl _) (congrAdd cutoff (.eqRefl _))).eqSymm mag.eqSymm ?_)
  ipra_le 1904*sl (zero_le (q*A*A)) + 4088*sl (zero_le (q*A)) + 2048*sl (zero_le q) +
    2012*sl (zero_le (A*A)) + 4090*sl (zero_le A) + sl (zero_le (num 2042))

private theorem literal_disk_caps (q J : PTm n) :
    let V := RetainedTaylorDegreeBudget.outerNumerator J
    let C := RetainedTaylorUniformDerivativeBound.derivativeCap q J
    Γ ⊢[PRAAx] le (outerNumerator J) V ⋏ le (num 8) V ⋏
      le (derivativeCap q J) C ⋏ le one C := by
  intro V C
  let A := anchor J
  let W := num 8*A
  have hA : Γ ⊢[PRAAx] le one A := anchor_positive J
  have h8 : Γ ⊢[PRAAx] le (num 8) W :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) hA)
  have h3 : Γ ⊢[PRAAx] le (num 3) W :=
    le_trans (le_of_eq_add (d := num 5) (by ipra_ring)) h8
  have Wsplit : Γ ⊢[PRAAx] W ≐ num 3+innerNumerator J := eq_add_of_le h3
  have small : Γ ⊢[PRAAx] le (outerNumerator J) W :=
    le_congr (.eqRefl _) Wsplit.eqSymm (le_of_eq_add (d := two) (by unfold outerNumerator; ipra_ring))
  have block : Γ ⊢[PRAAx] blockSize J ≐ num 128*A :=
    congrMul (pw_numeral 2 7) (.eqRefl A)
  have grow : Γ ⊢[PRAAx] le (succ W) (num 128*A) := by
    dsimp only [W]
    ipra_le sl hA + 119*sl (zero_le A)
  have big : Γ ⊢[PRAAx] le W V :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (block.eqSymm.eqTrans (radius_numerators J).andE₂.andE₂) grow)
  have v := le_trans small big
  have c : Γ ⊢[PRAAx] le (derivativeCap q J) C :=
    Common.mul_le_mul (Common.mul_le_mul (literal_coefficient_cap q J) v) v
  have hV : Γ ⊢[PRAAx] le one V := (radius_numerators J).andE₁
  have hM : Γ ⊢[PRAAx] le one (magnitude q J) :=
    positive_product _ _ (positive_product _ _ (unit_positive (num 11)) (Common.one_le_succ q))
      (pw_one_le (Common.one_le_succ A) two)
  exact .andI v (.andI (le_trans h8 big) (.andI c
    (positive_product _ _ (positive_product _ _ hM hV) hV)))

/-- The derivative and real-step roundoff in the literal Euler row use
the original report resolution and the fixed real step. -/
theorem literal_source_difference_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let B := majorantBits q J
    let T := principalDifferenceDenominator q J
    let D := num 16*resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le (((num 8*(derivativeCap q J*outerNumerator J))*D+
      num 288*anchor J*(T*T))*unit B) (T*D) := by
  intro B T D
  have bounds := literal_disk_caps (Γ := Γ) q J
  have lit := mul_le_mul_left (num 8) (Common.mul_le_mul bounds.andE₂.andE₂.andE₁ bounds.andE₁)
  have source := mul_le_mul_right (unit B)
    (add_le_add_right (num 288*anchor J*(T*T)) (mul_le_mul_right D lit))
  exact le_trans source (principal_difference_radius_paid B q J L hq (le_refl B))

private theorem literal_split_cost_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let B := majorantBits q J
    Γ ⊢[PRAAx] le (unit B*splitTransferCost q J) (unit (succ (reportSplitStage q J L))) := by
  intro B
  let V := RetainedTaylorDegreeBudget.outerNumerator J
  let C := RetainedTaylorUniformDerivativeBound.derivativeCap q J
  let C' := derivativeCap q J
  let R := num 8*(C*V)
  let E := precisionExponentT q L (J+num 8)
  let T := principalDifferenceDenominator q J
  have bounds := literal_disk_caps (Γ := Γ) q J
  have oneV : Γ ⊢[PRAAx] le one V := (radius_numerators J).andE₁
  have constant : Γ ⊢[PRAAx] le (num 8) R :=
    le_congr (Common.mul_one_right (num 8)) (.eqRefl _)
      (mul_le_mul_left (num 8) (positive_product _ _ bounds.andE₂.andE₂.andE₂ oneV))
  have derivative : Γ ⊢[PRAAx] le (num 64*C') R :=
    le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (num 8) (Common.mul_le_mul bounds.andE₂.andE₂.andE₁ bounds.andE₂.andE₁))
  have sum : Γ ⊢[PRAAx] le (splitTransferCost q J) (two*R) :=
    le_congr (by dsimp only [splitTransferCost,comparisonCost,C']; ipra_ring) (by ipra_ring)
      (add_le_add₂ constant derivative)
  have power : Γ ⊢[PRAAx] unit (succ B) ≐ two*unit B :=
    (pw_succ two B).eqTrans (mul_comm _ _)
  have room : Γ ⊢[PRAAx] le (R*unit (succ B)) T :=
    (principal_difference_step_paid B q J L hq (le_refl B)).andE₁
  have paid : Γ ⊢[PRAAx] le (unit B*splitTransferCost q J) T :=
    le_trans (mul_le_mul_left (unit B) sum)
      (le_congr ((congrMul (.eqRefl R) power).eqTrans (by ipra_ring)) (.eqRefl T) room)
  have k : Γ ⊢[PRAAx] prescribedStage q J L ≐ E+num 4 := prescribed_stage_eq q J L
  have kPos : Γ ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_congr (.eqRefl _) k.eqSymm
      (le_trans (Common.one_le_succ (num 3)) (le_add_left (num 4) E))
  have depth : Γ ⊢[PRAAx] le (num 10*B) E := by
    change Γ ⊢[PRAAx] le (num 10*B) (B*(num 13+num 11*binaryLength (num 128*L)))
    ipra_le 3*sl (zero_le B) + 11*sl (zero_le (B*binaryLength (num 128*L)))
  have later : Γ ⊢[PRAAx] le T (unit (succ (reportSplitStage q J L))) :=
    pw_le_pw_exp Common.one_le_two
      (le_congr (.eqRefl _) (k.eqSymm.eqTrans (Common.pos_of_one_le kPos))
        (le_trans depth (le_add_right E (num 4))))
  exact le_trans paid later

/-- The fixed principal split stage pays the returned-root transfer
on the original report, including the full right-window weight. -/
theorem report_split_transfer_paid (q y H L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le ((two*H)*((num 3*phaseBudget y h)*splitTransferCost q J))
      (num 6*h*unit (succ (reportSplitStage q J L))) := by
  intro h J
  have weight : Γ ⊢[PRAAx] le ((two*H)*weightNumerator y h) (num 6*h*unit (majorantBits q J)) :=
    report_window_weight_paid q y H hq hh hH
  have paid := literal_split_cost_paid q J L hq
  have combine := le_trans (mul_le_mul_right (splitTransferCost q J) weight)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 6*h) paid))
  exact le_congr (by dsimp only [weightNumerator]; ipra_ring) (.eqRefl _) combine

/-- Power-of-two bounds for the original observation, resolution, and
clocks. The cutoff is the exact positive length used by the literal rows. -/
theorem mixed_euler_error_scales (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let B := majorantBits q J
    let s := observation q J
    let X := succ (pred (dyadic (shell s)))
    let Y := unit (shell s)
    let D := num 16*resolutionT q L (J+num 8)
    let U := unit (sourcePhaseClock q J L)
    let P := unit (sampleClock q J L)
    Γ ⊢[PRAAx] le (unit (num 120*B)) U ⋏ le U P ⋏ le (unit (num 120*B)) D ⋏
      le (binaryLength X) (unit (two*B)) ⋏ le X (unit (num 26*B)) ⋏
      le (succ X) (unit (num 27*B)) ⋏ le (unit (num 24*B)) X ⋏ le (unit (num 12*B)) Y := by
  intro B s X Y D U P
  let E := precisionExponentT q L (J+num 8)
  let l := binaryLength (num 128*L)
  let X' := dyadic (shell s)
  have hB : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have hL' : Γ ⊢[PRAAx] le (num 1024) (num 128*L) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 128) hL)
  have hbits : Γ ⊢[PRAAx] le (num 10) l :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
      (le_trans (le_congr (pw_numeral 2 10).eqSymm (.eqRefl _) hL') (binary_length_correct _).andE₁)
  have exponent : Γ ⊢[PRAAx] le (num 120*B) E := by
    change Γ ⊢[PRAAx] le (num 120*B) (B*(num 13+num 11*l))
    ipra_le 11*sl (mul_le_mul_left B hbits) + 3*sl (zero_le B)
  have k : Γ ⊢[PRAAx] prescribedStage q J L ≐ E+num 4 := prescribed_stage_eq q J L
  have phase : Γ ⊢[PRAAx] le (num 120*B) (sourcePhaseClock q J L) :=
    le_trans (le_trans exponent (le_congr (.eqRefl _) k.eqSymm (le_add_right E (num 4))))
      (le_trans (le_add_right _ _) (le_add_right _ _))
  have d : Γ ⊢[PRAAx] le (unit (num 120*B)) D :=
    le_trans (unit_monotone (le_trans exponent (le_succ_self E)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ (num 15))))
  have u : Γ ⊢[PRAAx] le U P :=
    unit_monotone (le_trans (phase_clock_le_source q J L (principalDifferenceDenominator q J) (unit_positive _)) (le_add_right _ _))
  have xPos : Γ ⊢[PRAAx] le one X' := unit_positive (two*shell s)
  have x : Γ ⊢[PRAAx] X ≐ unit (num 24*B+num 10) :=
    (Common.pos_of_one_le xPos).eqSymm.eqTrans
      (unit_congr (by dsimp only [s,observation,shell]; ipra_ring))
  have bits : Γ ⊢[PRAAx] le (binaryLength X) (num 24*B+num 10) :=
    exponent_le (le_congr x.eqSymm (.eqRefl _) (le_refl _))
  have lit : Γ ⊢[PRAAx] le (num 24*B+num 10) (num 32*B) := by
    ipra_le sl hB + 7*sl (zero_le B) + sl (zero_le (num 8))
  have h5 : Γ ⊢[PRAAx] le (num 5) B :=
    le_trans (le_of_eq_add (d := num 13) (by ipra_ring)) hB
  have coeff : Γ ⊢[PRAAx] le (num 32) (unit B) :=
    le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone h5)
  have small : Γ ⊢[PRAAx] le B (unit B) :=
    le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have b : Γ ⊢[PRAAx] le (num 32*B) (unit (two*B)) :=
    le_congr (.eqRefl _) ((pw_add two B B).eqSymm.eqTrans (unit_congr (by ipra_ring)))
      (Common.mul_le_mul coeff small)
  have xUpper : Γ ⊢[PRAAx] le X (unit (num 26*B)) :=
    le_congr x.eqSymm (.eqRefl _) (unit_monotone (by
      ipra_le sl hB + sl (zero_le B) + sl (zero_le (num 8))))
  have xLater : Γ ⊢[PRAAx] le (succ X) (unit (num 27*B)) := by
    let z := num 26*B
    have double : Γ ⊢[PRAAx] unit (succ z) ≐ unit z+unit z :=
      (pw_succ two z).eqTrans (by unfold unit; ipra_ring)
    have lift : Γ ⊢[PRAAx] le (succ X) (unit (succ z)) :=
      le_congr (succ_eq_add_one X).eqSymm double.eqSymm (add_le_add₂ xUpper (unit_positive _))
    exact le_trans lift (unit_monotone (by dsimp only [z]; ipra_le sl hB + sl (zero_le (num 17))))
  have xLower : Γ ⊢[PRAAx] le (unit (num 24*B)) X :=
    le_congr (.eqRefl _) x.eqSymm (unit_monotone (le_add_right _ _))
  have yLower : Γ ⊢[PRAAx] le (unit (num 12*B)) Y := unit_monotone (le_add_right _ _)
  exact .andI (unit_monotone phase) (.andI u (.andI d (.andI (le_trans bits (le_trans lit b))
    (.andI xUpper (.andI xLater (.andI xLower yLower))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalFiniteEulerSchedule
