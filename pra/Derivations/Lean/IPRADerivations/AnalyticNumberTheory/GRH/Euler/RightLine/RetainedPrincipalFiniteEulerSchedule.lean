import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformSplitTransfer
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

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
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock phase_clock_le_source)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff cutoff_pays_report)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorCommonCutoff (cutoffCostAt)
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
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def observation (q J : PTm n) : PTm n := num 12*majorantBits q J

def sampleClock (q J L : PTm n) : PTm n :=
  sourceWeightClock q J L (principalDifferenceDenominator q J)+clock (observation q J)

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl two)

private theorem exponent_le {X b : PTm n} (h : Γ ⊢[PRAAx] le X (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength X) b :=
  GaussianRootScheduleOrder.binary_length_le_of_le_pow X b h

private theorem length_exponent_floor (L : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] le two (binaryLength (num 128*L)) := by
  let W := num 128*L
  refine .orE (lt_or_le (binaryLength W) two) ?_ Prf.hyp0
  have limited : lt (binaryLength W) two :: Γ ⊢[PRAAx] le (unit (binaryLength W)) two :=
    le_congr (.eqRefl _) (Common.pw_one two) (pw_le_pw_exp Common.one_le_two (Common.le_of_lt_succ Prf.hyp0))
  have lo : lt (binaryLength W) two :: Γ ⊢[PRAAx] le (num 1024) W := by ipra_le! with [hL.wk] using [W]
  exact le_lt_absurd _ (le_trans lo (le_trans (binary_length_correct W).andE₁.wk limited)) (by ipra_le!)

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
  let B := majorantBits q J; let E := precisionExponentT q L (J+num 8); let d := num 24*B+num 10
  have hB : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have x : Γ ⊢[PRAAx] X ≐ unit d := unit_congr (by dsimp only [s,observation,shell,d]; ipra_ring)
  have room : Γ ⊢[PRAAx] le d E := by
    have minl : Γ ⊢[PRAAx] le (num 35) (num 13+num 11*binaryLength (num 128*L)) := by
      ipra_le! with [length_exponent_floor L hL]
    have hmul := mul_le_mul_left B minl
    dsimp only [d, E, precisionExponentT, B, majorantBits] at hmul hB ⊢
    ipra_le! with [hmul, hB]
  have rise : Γ ⊢[PRAAx] le X (resolutionT q L (J+num 8)) :=
    le_congr x.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two (le_trans room (le_succ_self E)))
  have cutoffBound : Γ ⊢[PRAAx] le X (cutoff q J L) := by ipra_le! with [rise, cutoff_pays_report q J L hq]
  have Bpower : Γ ⊢[PRAAx] le B (unit B) := le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have prod : Γ ⊢[PRAAx] le (num 32*B) (unit (B+num 5)) :=
    le_congr (.eqRefl _) ((pw_add two B (num 5)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 5))).eqSymm
      (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ Bpower))
  have lenT : Γ ⊢[PRAAx] le (binaryLength X) T :=
    le_trans (exponent_le (le_congr x.eqSymm (.eqRefl _) (le_refl _)))
      (le_trans (by ipra_le! with [hB] using [d])
        (le_trans prod (pw_le_pw_exp Common.one_le_two (by ipra_le! with [hB]))))
  have square : Γ ⊢[PRAAx] Y*Y ≐ X :=
    ((Common.pw_two Y).eqSymm.eqTrans (pw_pow two (shell s) two)).eqTrans (unit_congr (mul_comm _ _))
  exact .andI (unit_positive _) (.andI (unit_positive _) (.andI cutoffBound (.andI lenT
    (.andI (le_add_right _ _) (.andI (le_add_left _ _) (.andI (unit_positive _) square))))))

private theorem phase_below_report_height (q y : PTm n) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (phaseBudget y h) (reportJT q y) := by
  intro h
  let J := reportJT q y; let C := pw (y+h+one) (num 3)
  let Q := pw (q+num 20) two; let M : PTm n := pw (num 10) (num 6)
  have cq : Γ ⊢[PRAAx] le one Q := by ipra_pos using [Q]
  have e10 : Γ ⊢[PRAAx] M ≐ num 1000000 := pw_numeral 10 6; have h10 := natEq e10
  have m : Γ ⊢[PRAAx] le two M := by ipra_le 999998 with -h10
  have t : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) C := pw_le_pw _ (by ipra_le!)
  have b : Γ ⊢[PRAAx] le (pw y (num 3)) C := pw_le_pw (num 3) (by ipra_le!)
  dsimp only [phaseBudget, J, reportJT]
  ipra_le! with [t, b, m, cq] using [C, Q, M, h]

private theorem report_height_phase_paid (q y H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (H*phaseBudget y h) (unit (majorantBits q J)) := by
  intro h J
  let V := J+num 12
  have hV : Γ ⊢[PRAAx] le H V := by ipra_le! with [hH] using [V]
  have Hphase : Γ ⊢[PRAAx] le (H*phaseBudget y h) (pw V two) :=
    le_congr (.eqRefl _) (Common.pw_two V).eqSymm
      (Common.mul_le_mul hV (le_trans (phase_below_report_height q y) (le_add_right _ _)))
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
  ipra_le! with [report_height_phase_paid q y H hq hH, hh] using [weightNumerator]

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
  have times : Γ ⊢[PRAAx] le (num 24*succ J*phaseBudget y h) (num 32*unit B) := by
    ipra_le! with [report_height_phase_paid q y (succ J) hq (by ipra_le!)]
  have power : Γ ⊢[PRAAx] unit (B+num 5) ≐ num 32*unit B :=
    ((pw_add two B (num 5)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 5))).eqTrans (mul_comm _ _)
  have length := exponent_le (le_congr (.eqRefl _) power.eqSymm times)
  ipra_le! with [hv, length, (majorant_caps q J hq).andE₁] using [observation, B]

/-- The chosen finite Euler cutoff covers the support of the original
two-cutoff smoothing term. -/
theorem report_ramp_covered (q y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (y+h) (dyadic (shell (observation q J))) := by
  intro h J
  let B := majorantBits q J; let V := J+num 12
  have anchorBound : Γ ⊢[PRAAx] le (pw V two) (anchor J) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw V two) (unit_positive (num 10)))
  have cap : Γ ⊢[PRAAx] le (y+h) (unit B) :=
    le_trans (le_trans (le_base_pw (Common.one_le_succ (num 2))) (le_add_right _ _))
      (le_trans (phase_below_report_height q y)
        (le_trans (le_trans (show Γ ⊢[PRAAx] le J V from le_add_right _ _)
          (le_trans (le_base_pw Common.one_le_two) anchorBound)) (majorant_caps q J hq).andE₂.andE₁))
  exact le_trans cap (pw_le_pw_exp Common.one_le_two (by change Γ ⊢[PRAAx] le B (two*(num 12*B+num 5)); ipra_le 23*𝔞 B+10))

private theorem literal_coefficient_cap (q J : PTm n) :
    Γ ⊢[PRAAx] le (sourceCoefficientCap q J) (magnitude q J) := by
  let A := anchor J; let C := cutoffCostAt 3 q A
  have cap : Γ ⊢[PRAAx] le (sourceCoefficientCap q J) (num 5+(C+(A+A+one))) :=
    add_le_add_left (num 5) (add_le_add_left C (add_le_add_right one (add_le_add_right A (Common.monus_le_self A one))))
  have cutoff : Γ ⊢[PRAAx] C ≐ num 144*q*A*A+num 8*q*A+num 36*A*A+num 4*A := by
    change Γ ⊢[PRAAx] (A+A)*(two*(q*two)*(num 18*A)+two*(q*two))+((num 4*succ (two*succ (num 3)))*A*A+num 4*A) ≐ _
    ipra_ring
  have mag : Γ ⊢[PRAAx] magnitude q J ≐ num 2048*succ q*(succ A*succ A) :=
    congrMul (congrMul (pw_numeral 2 11) (.eqRefl _)) (Common.pw_two (succ A))
  refine le_trans cap (le_congr (congrAdd (.eqRefl _) (congrAdd cutoff (.eqRefl _))).eqSymm mag.eqSymm ?_)
  ipra_le 1904*𝔞 (q*A*A) + 4088*𝔞 (q*A) + 2048*𝔞 q + 2012*𝔞 (A*A) + 4090*𝔞 A + 2042

private theorem literal_disk_caps (q J : PTm n) :
    let V := RetainedTaylorDegreeBudget.outerNumerator J
    let C := RetainedTaylorUniformDerivativeBound.derivativeCap q J
    Γ ⊢[PRAAx] le (outerNumerator J) V ⋏ le (num 8) V ⋏
      le (derivativeCap q J) C ⋏ le one C := by
  intro V C
  let A := anchor J; let W := num 8*A
  have hA : Γ ⊢[PRAAx] le one A := anchor_positive J
  have h8 : Γ ⊢[PRAAx] le (num 8) W := by ipra_le! with [hA] using [W]
  have h3 : Γ ⊢[PRAAx] le (num 3) W := by ipra_le! with [h8]
  have Wsplit : Γ ⊢[PRAAx] W ≐ num 3+PrincipalRightUniformDerivative.innerNumerator J := eq_add_of_le h3
  have small : Γ ⊢[PRAAx] le (outerNumerator J) W := by ipra_le! with [Wsplit] using [outerNumerator]
  have block : Γ ⊢[PRAAx] blockSize J ≐ num 128*A := congrMul (pw_numeral 2 7) (.eqRefl A)
  ipra_rcases radius_numerators J as ⟨hV, _, hBlock⟩
  have big : Γ ⊢[PRAAx] le W V := Common.le_of_lt_succ
    (le_congr (.eqRefl _) (block.eqSymm.eqTrans hBlock) (by ipra_le! with [hA] using [W]))
  have v := le_trans small big
  have hM : Γ ⊢[PRAAx] le one (magnitude q J) := by ipra_pos [unit_positive (num 11)] using [magnitude]
  exact .andI v (.andI (le_trans h8 big)
    (.andI (Common.mul_le_mul (Common.mul_le_mul (literal_coefficient_cap q J) v) v) (by ipra_pos [hM, hV])))

/-- The derivative and real-step roundoff in the literal Euler row use
the original report resolution and the fixed real step. -/
theorem literal_source_difference_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let B := majorantBits q J
    let T := principalDifferenceDenominator q J
    let D := num 16*resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le (((num 8*(derivativeCap q J*outerNumerator J))*D+
      num 288*anchor J*(T*T))*unit B) (T*D) := by
  intro B T D
  ipra_rcases literal_disk_caps (Γ := Γ) q J as ⟨v, _, dc, _⟩
  exact le_trans (by ipra_le! with [dc, v]) (principal_difference_radius_paid B q J L hq (le_refl B))

private theorem literal_split_cost_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let B := majorantBits q J
    Γ ⊢[PRAAx] le (unit B*splitTransferCost q J) (unit (succ (reportSplitStage q J L))) := by
  intro B
  let V := RetainedTaylorDegreeBudget.outerNumerator J
  let C := RetainedTaylorUniformDerivativeBound.derivativeCap q J
  let C' := derivativeCap q J; let R := num 8*(C*V)
  let E := precisionExponentT q L (J+num 8); let T := principalDifferenceDenominator q J
  ipra_rcases literal_disk_caps (Γ := Γ) q J as ⟨_, v8, dc, hC⟩
  have hCV : Γ ⊢[PRAAx] le one (C*V) := by ipra_pos [hC, (radius_numerators J).andE₁]
  have sum : Γ ⊢[PRAAx] le (splitTransferCost q J) (two*R) := by
    ipra_le! with [hCV, dc, v8] using [splitTransferCost, comparisonCost, R, C']
  have power : Γ ⊢[PRAAx] unit (succ B) ≐ two*unit B := (pw_succ two B).eqTrans (mul_comm _ _)
  have paid : Γ ⊢[PRAAx] le (unit B*splitTransferCost q J) T := by
    have room := le_congr (congrMul (.eqRefl R) power) (.eqRefl T)
      (principal_difference_step_paid B q J L hq (le_refl B)).andE₁
    ipra_le! with [mul_le_mul_left (unit B) sum, room] using [T]
  have k : Γ ⊢[PRAAx] prescribedStage q J L ≐ E+num 4 := prescribed_stage_eq q J L
  have kPos : Γ ⊢[PRAAx] le one (prescribedStage q J L) := by ipra_le! with [k]
  have depth : Γ ⊢[PRAAx] le (num 10*B) E := by
    dsimp only [E, precisionExponentT, B, majorantBits]
    ipra_le! with [mul_le_mul_left B (le_add_right (num 13) (num 11*binaryLength (num 128*L)))]
  exact le_trans paid (pw_le_pw_exp Common.one_le_two
    (le_congr (.eqRefl _) (k.eqSymm.eqTrans (Common.pos_of_one_le kPos)) (le_trans depth (le_add_right E (num 4)))))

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
  have weight := report_window_weight_paid q y H hq hh hH
  ipra_le! with [literal_split_cost_paid q J L hq, weight] using [weightNumerator]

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
  let E := precisionExponentT q L (J+num 8); let l := binaryLength (num 128*L)
  have hB : Γ ⊢[PRAAx] le (num 18) B := (majorant_caps q J hq).andE₁
  have hbits : Γ ⊢[PRAAx] le (num 10) l := LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
    (le_trans (le_congr (pw_numeral 2 10).eqSymm (.eqRefl _) (by ipra_le 128 * sl hL)) (binary_length_correct _).andE₁)
  have exponent : Γ ⊢[PRAAx] le (num 120*B) E := by
    dsimp only [E, precisionExponentT, B, majorantBits, l]
    ipra_le! with [hbits]
  have k : Γ ⊢[PRAAx] prescribedStage q J L ≐ E+num 4 := prescribed_stage_eq q J L
  have phase : Γ ⊢[PRAAx] le (num 120*B) (sourcePhaseClock q J L) :=
    le_trans (le_trans exponent (le_congr (.eqRefl _) k.eqSymm (le_add_right E (num 4))))
      (le_trans (le_add_right _ _) (le_add_right _ _))
  have d : Γ ⊢[PRAAx] le (unit (num 120*B)) D := by
    have hm := unit_monotone (le_trans exponent (le_succ_self E))
    dsimp only [D, resolutionT, unit, E] at hm ⊢
    ipra_le! with [hm]
  have u : Γ ⊢[PRAAx] le U P := unit_monotone
    (le_trans (phase_clock_le_source q J L (principalDifferenceDenominator q J) (unit_positive _)) (le_add_right _ _))
  have x : Γ ⊢[PRAAx] X ≐ unit (num 24*B+num 10) :=
    (Common.pos_of_one_le (unit_positive (two*shell s))).eqSymm.eqTrans
      (unit_congr (by dsimp only [s,observation,shell]; ipra_ring))
  have coeff : Γ ⊢[PRAAx] le (num 32) (unit B) :=
    le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone (by ipra_le! with [hB]))
  have b : Γ ⊢[PRAAx] le (num 32*B) (unit (two*B)) :=
    le_congr (.eqRefl _) ((pw_add two B B).eqSymm.eqTrans (unit_congr (by ipra_ring)))
      (Common.mul_le_mul coeff (le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)))
  have xUpper : Γ ⊢[PRAAx] le X (unit (num 26*B)) :=
    le_congr x.eqSymm (.eqRefl _) (unit_monotone (by ipra_le! with [hB]))
  have xLater : Γ ⊢[PRAAx] le (succ X) (unit (num 27*B)) := by
    let z := num 26*B
    have double : Γ ⊢[PRAAx] unit (succ z) ≐ unit z+unit z := (pw_succ two z).eqTrans (by unfold unit; ipra_ring)
    have lift : Γ ⊢[PRAAx] le (succ X) (unit (succ z)) := by ipra_le! with [xUpper, unit_positive z, double]
    exact le_trans lift (unit_monotone (by ipra_le! with [hB] using [z]))
  exact .andI (unit_monotone phase) (.andI u (.andI d (.andI
    (le_trans (exponent_le (le_congr x.eqSymm (.eqRefl _) (le_refl _))) (le_trans (by ipra_le! with [hB]) b))
    (.andI xUpper (.andI xLater (.andI (le_congr (.eqRefl _) x.eqSymm (unit_monotone (le_add_right _ _)))
      (unit_monotone (le_add_right _ _))))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalFiniteEulerSchedule
