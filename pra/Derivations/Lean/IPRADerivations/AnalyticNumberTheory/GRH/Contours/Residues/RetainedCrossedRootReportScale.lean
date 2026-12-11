import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootPayoff
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Object arithmetic for the original report width and the two dyadic endpoint bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootReportScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalMetric (bounded)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootWeightCap (weightedScale weightedScaleAt commonRounding commonDenominator)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedPrincipalCrossedRootPayoff (principal_crossed_root_payoff_at_original_clock crossed_root_payoff_at_amplitude_of_counts)
open RetainedPrincipalCrossedRootCharge (weightedCounts principal_weighted_count_paid)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportLT)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_enclosure (y : PTm n) :
    Γ ⊢[PRAAx] le (isqrt y) (reportHT y) ⋏ le (reportHT y) (isqrt y+one) ⋏ le y (reportHT y*reportHT y) := by
  let s := isqrt y
  let h := reportHT y
  refine .andI (le_add_right _ _) (.andI (add_le_add_left s (GaussianRationalMonicReconstruction.monus_le_left _ _)) ?_)
  refine .orE (lt_or_eq_of_le (isqrt_le y)) ?_ ?_
  · have less : (lt (s*s) y :: Γ) ⊢[PRAAx] lt (s*s) y := Prf.hyp0
    have eq := (congrAdd (.eqRefl s) ((congrMonus (.eqRefl one) (eqb_of_ne (Common.ne_of_lt less))).eqTrans (monus_zero _)))
    exact le_congr (.eqRefl _) (congrMul eq.eqSymm eq.eqSymm) (le_of_lt (lt_isqrt_succ_sq y))
  · have same : ((s*s ≐ y) :: Γ) ⊢[PRAAx] s*s ≐ y := Prf.hyp0
    have eq : ((s*s ≐ y) :: Γ) ⊢[PRAAx] h ≐ s :=
      (congrAdd (.eqRefl s) ((congrMonus (.eqRefl one) (eqb_of_eq same)).eqTrans (le_refl one))).eqTrans (add_zero s)
    exact le_congr same (.eqRefl _) (le_congr (.eqRefl _) (congrMul eq.eqSymm eq.eqSymm) (le_refl (s*s)))

/-- The original report width has room for every one-step phase increment below its own height bin. -/
theorem report_smoothing_guards (y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    let B := reportHT (y+h)
    Γ ⊢[PRAAx] le one h ⋏ le y (h*h) ⋏ le (num 8*h) y ⋏ le (y+h) (B*B) := by
  intro h B
  let s := isqrt y
  have hs : Γ ⊢[PRAAx] le (num 10) s := Isqrt.le_of_sq_le (by ipra_le! with [hy])
  have small : Γ ⊢[PRAAx] le (num 8*(s+one)) (s*s) := by ipra_le! with [hs, mul_le_mul_left s hs]
  ipra_rcases root_enclosure (Γ := Γ) y as ⟨b1, b2, b3⟩
  exact .andI (by ipra_le! with [hs, b1]) (.andI b3 (.andI (le_trans (mul_le_mul_left (num 8) b2)
    (le_trans small (isqrt_le y))) (root_enclosure (y+h)).andE₂.andE₂))

/-- The actual analytic report clock pays the two cutoffs in the precise way used by the crossed-root estimate. -/
theorem report_dyadic_guards (n₀ y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) :
    let T := reportLT n₀
    let h := reportHT y
    Γ ⊢[PRAAx] le one T ⋏ le y (unit T) ⋏ le (y+h) (unit (two*T)) := by
  intro T h
  let x := two*n₀
  have hT : Γ ⊢[PRAAx] le one T := strictBinaryLength_positive x
  have cap : Γ ⊢[PRAAx] le y (unit T) := le_trans
    (by ipra_le! with [hyn, Common.le_add_monus (two*n₀) one] : Γ ⊢[PRAAx] le y (two+monus (two*n₀) one))
    (binary_length_correct _).andE₁
  have hwidth : Γ ⊢[PRAAx] le h y := by ipra_le! with [(report_smoothing_guards y hy).andE₂.andE₂.andE₁]
  have next : Γ ⊢[PRAAx] le (y+h) (unit (succ T)) := by ipra_le! with [cap, hwidth, pw_succ two T] using [unit]
  exact .andI hT (.andI cap (le_trans next (pw_le_pw_exp (by ipra_pos) (by ipra_le! with [hT]))))

/-- The prescribed width and analytic clock suffice for the actual crossed-root fold at either report cutoff. -/
theorem principal_payoff_at_report_scales (p n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let B := reportHT (y+h)
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScale p h B)*weightedChargeMass chargeBody J h q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) := by
  intro h T B R s i r hit strict cut
  ipra_rcases report_smoothing_guards y hy as ⟨w1, w2, w3, w4⟩
  ipra_rcases report_dyadic_guards n₀ y hy hyn as ⟨c1, c2, c3⟩
  exact principal_crossed_root_payoff_at_original_clock p y h q J L h S X U T B hq hL hS hX hU
    (by ipra_le! with [hy]) w1 c1 w1 (le_refl h) w2 w3 c2 c3 w4 strict cut

/-- The exact ceiling width is at most eleven tenths of the square root, in a cleared form. -/
theorem report_width_squared (y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 10) h ⋏ le (num 100*(h*h)) (num 121*y) := by
  intro h
  let s := isqrt y
  have hs : Γ ⊢[PRAAx] le (num 10) s := Isqrt.le_of_sq_le (by ipra_le! with [hy])
  have larger : Γ ⊢[PRAAx] le (num 100*((s+one)*(s+one))) (num 121*(s*s)) := by ipra_le! with [hs, mul_le_mul_left s hs]
  ipra_rcases root_enclosure (Γ := Γ) y as ⟨b1, b2, _⟩
  exact .andI (le_trans hs b1)
    (le_trans (mul_le_mul_left (num 100) (sq_le_sq b2)) (le_trans larger (mul_le_mul_left (num 121) (isqrt_le y))))

/-- The smoothing width pays the actual crossed-root amplitude for
any returned packet with a paid weighted count. -/
theorem payoff_at_report_width_of_counts (p n₀ y q J S X U R : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    (Γ ⊢[PRAAx] le (chargeDenominator*(weightedCounts J h S X U R true+weightedCounts J h S X U R false))
      (num 28*weightedChargeMass chargeBody J h q)) →
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScaleAt (num 8) p h h)*weightedChargeMass chargeBody J h q+
        chargeDenominator*(length R*commonRounding p y h J h))
      (chargeDenominator*commonDenominator p h J)) := by
  intro h T count s i r hit strict cut
  ipra_rcases report_smoothing_guards y hy as ⟨w1, w2, w3, _⟩
  ipra_rcases report_dyadic_guards n₀ y hy hyn as ⟨c1, c2, c3⟩
  have peak : Γ ⊢[PRAAx] le (num 27*(h+one)) (num 4*num 8*h) := by ipra_le! with [(report_width_squared y hy).andE₁]
  have upper : Γ ⊢[PRAAx] le (y+h) ((h+one)*(h+one)) := by ipra_le! with [w2]
  exact crossed_root_payoff_at_amplitude_of_counts (num 8) p y h q J h S X U T h (h+one) R
    (le_refl _) peak hS hX hU (by ipra_le! with [hy]) w1 c1 w1 (le_refl h) w2 w3 c2 c3 w2 upper count strict cut

/-- The actual root amplitude can use the original smoothing width, with the sharper large-bin endpoint sum paying the later square root. -/
theorem principal_payoff_at_report_width (p n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScaleAt (num 8) p h h)*weightedChargeMass chargeBody J h q+
        chargeDenominator*(length R*commonRounding p y h J h))
      (chargeDenominator*commonDenominator p h J)) := by
  intro h T R s i r hit strict cut
  exact payoff_at_report_width_of_counts p n₀ y q J S X U R hy hyn hS hX hU
    (principal_weighted_count_paid q J L h S X U hq hL hS hX hU strict) strict cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootReportScale
