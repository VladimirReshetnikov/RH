import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralPrefix

/-! Finite cutoff and clock choices for the original principal Euler window. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalFiniteEulerSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalRightLiteralPrefix (sourceWeightClock)
open PrincipalRightUnitPrefix (cutoff cutoff_pays_report)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedPrimePowerEulerName (shell clock)
open RetainedReportEulerStage (principalDifferenceDenominator)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourValueTransfer (weightNumerator)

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalFiniteEulerSchedule
