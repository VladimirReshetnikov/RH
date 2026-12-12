import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalCenterCofinality
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedCenterCofinality

/-! Compute the real mesh payment and a cofinal family of original
principal report stages with the pole-corrected value floor at s = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrimeRemainderChartCenter (centeredTable constant_at_one pole_point_eq_vertex scheduled_degree_positive)
open PrimeRemainderPrincipalCenterCofinality (derivativeAtOne derivative_readback meshError pairStage)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator scheduled_derivative_bounded)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (later_at_query queryStage)
open QuarticTaylorBudgets (termCountFor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshExponent (s q J : PTm n) : PTm n := succ s+binaryLength (meshError q J+meshError q J)

def valuePrecision (s q J : PTm n) : PTm n := meshExponent s q J+s+num 3

def derivativeStage (s q J : PTm n) : PTm n :=
  pairStage q J (valuePrecision s q J) (unit (meshExponent s q J))

/-- At the chosen dyadic mesh both original divided differences and
the inverse-step rescaling of their value errors are fully paid. -/
theorem derivatives_at_stages (s q J k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (derivativeStage s q J) k)
    (hl : Γ ⊢[PRAAx] le (derivativeStage s q J) l) :
    Γ ⊢[PRAAx] distanceBounded (derivativeAtOne q J k) (derivativeAtOne q J l) one (unit s) := by
  let M := meshError q J
  let E := meshExponent s q J
  let D := unit E
  let v := valuePrecision s q J
  let U := unit v
  have hmesh : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) D :=
    le_congr (.eqRefl _) (pw_add two (succ s) (binaryLength (M+M))).eqSymm
      (le_congr (mul_comm _ _) (.eqRefl _)
        (mul_le_mul_left (unit (succ s)) (binary_length_correct (M+M)).andE₁))
  have twice : Γ ⊢[PRAAx] unit (succ s) ≐ unit s*two := pw_succ two s
  have exponent : Γ ⊢[PRAAx] D*unit s*num 8 ≐ U :=
    (congrMul (pw_add two E s).eqSymm (pw_numeral 2 3).eqSymm).eqTrans
      (pw_add two (E+s) (num 3)).eqSymm
  have hwork : Γ ⊢[PRAAx] num 4*D*unit (succ s) ≐ U :=
    (congrMul (.eqRefl _) twice).eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
      num 4*D*(unit s*two) ≐ D*unit s*num 8).eqTrans exponent)
  have paid : Γ ⊢[PRAAx] le ((num 4*D*D+(M+M)*U)*unit s) (U*D) := by
    ipra_le! with [hwork, hmesh, twice] using [M, D, U]
  exact PrimeRemainderPrincipalCenterCofinality.derivatives_at_precision s v q J k l D hq (by ipra_pos) hk hl paid

def reportLength (r : PTm n) : PTm n := unit (r+num 3)

def reportStage (q J r : PTm n) : PTm n := succ (reportSplitStage q J (reportLength r))

theorem report_length_large (r : PTm n) : Γ ⊢[PRAAx] le (num 8) (reportLength r) :=
  le_congr (pw_numeral 2 3) (.eqRefl _) (unit_monotone (le_add_left (num 3) r))

/-- Cofinality uses the original formula for the report stage, so the
pole floor for that report applies to the very table being compared. -/
theorem report_stage_late (q J r : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le r (reportStage q J r) := by
  let L := reportLength r
  let X := num 128*L
  let b := binaryLength X
  let A := majorantBits q J
  have hb : Γ ⊢[PRAAx] le r b := by
    apply (lt_or_le b r).orE ?_ Prf.hyp0
    have h₁ : lt b r :: Γ ⊢[PRAAx] le (succ (unit r)) (unit (succ r)) :=
      le_congr (.eqRefl _) (pw_succ two r).eqSymm
        (by ipra_le! with [(by ipra_pos : lt b r :: Γ ⊢[PRAAx] le one (unit r))] using [unit])
    have h₂ : lt b r :: Γ ⊢[PRAAx] le (unit (succ r)) X :=
      le_trans (unit_monotone (by ipra_le! : lt b r :: Γ ⊢[PRAAx] le (succ r) (r+num 3)))
        (by ipra_le! using [X, L, reportLength])
    have h₃ : lt b r :: Γ ⊢[PRAAx] le X (unit r) :=
      le_trans (binary_length_correct X).andE₁ (unit_monotone (le_of_lt Prf.hyp0))
    exact not_succ_le_self (unit r) _ (le_trans h₁ (le_trans h₂ h₃))
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos [(majorant_caps q J hq).andE₁] using [A]
  have grow : Γ ⊢[PRAAx] le b (A*(num 13+num 11*b)+num 4) := by ipra_le! with [hA] using [A, b]
  have hstage : Γ ⊢[PRAAx] le one (prescribedStage q J L) := by ipra_pos using [prescribedStage]
  exact le_congr (.eqRefl _) ((prescribed_stage_eq q J L).eqSymm.eqTrans
    (Common.pos_of_one_le hstage)) (le_trans hb grow)

def centerValue (q J k : PTm n) : PTm n := evaluate (source q J k) (polePoint J)

def logDerivativeAtOne (q J k : PTm n) : PTm n :=
  quotient (derivativeAtOne q J k) (centerValue q J k)

theorem logarithmic_derivative_readback (q J k : PTm n) :
    Γ ⊢[PRAAx] logDerivativeAtOne q J k ≐ PrimeRemainderChartCenter.logDerivativeAtOne
      (source q J k) (pred (termCountFor q J k)) J := by
  let d := pred (termCountFor q J k)
  let C := source q J k
  let A := centeredTable C d J
  have eq : Γ ⊢[PRAAx] logDerivativeAtOne q J k ≐ quotient (coefficient A d one) (coefficient A d zero) := by
    unfold logDerivativeAtOne
    have num : Γ ⊢[PRAAx] derivativeAtOne q J k ≐ coefficient A d one := .eqRefl _
    have den : Γ ⊢[PRAAx] centerValue q J k ≐ coefficient A d zero := (constant_at_one C d J).eqSymm
    ipra_congr (quotient (var 0) (var 1) : PTm 2) with [num,den]
  exact eq.eqTrans (PrimeRemainderChartCenter.log_derivative_coefficients C d J (scheduled_degree_positive q J k))

def quotientCost (q J : PTm n) : PTm n :=
  let B := num 8*q
  B+derivativeCap q J*(B*B*two)

def quotientClock (s q J : PTm n) : PTm n :=
  let v := s+binaryLength (quotientCost q J)
  derivativeStage v q J+queryStage q J v one zero zero

/-- The original principal report observations have a computed
cofinal clock for their regularized logarithmic derivative. -/
theorem logarithmic_derivatives_at_precision (s q J r t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] le (quotientClock s q J) r)
    (ht : Γ ⊢[PRAAx] le (quotientClock s q J) t) :
    Γ ⊢[PRAAx] distanceBounded (logDerivativeAtOne q J (reportStage q J r))
      (logDerivativeAtOne q J (reportStage q J t)) one (unit s) := by
  let B := num 8*q
  let M := derivativeCap q J
  let C := quotientCost q J
  let v := s+binaryLength C
  let k := reportStage q J r
  let l := reportStage q J t
  let W := quotientClock s q J
  have hk : Γ ⊢[PRAAx] le W k := le_trans hr (report_stage_late q J r hq)
  have hl : Γ ⊢[PRAAx] le W l := le_trans ht (report_stage_late q J t hq)
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos [hq] using [B]
  have floor (u : PTm n) : Γ ⊢[PRAAx] lower (centerValue q J (reportStage q J u)) one B :=
    lower_weaken _ one B (num 3) B hB hB (by ipra_le!)
      (stored_pole_lower q J (reportLength u) hq (report_length_large u))
  have hz := (center_admitted (Γ := Γ) J).andE₂
  have hU : Γ ⊢[PRAAx] le one (unit v) := by ipra_pos
  have same (u : PTm n) : Γ ⊢[PRAAx] principalValue q J u (polePoint J) ≐ centerValue q J u :=
    evaluate_congr (scheduled_table_at q J u) (.eqRefl _)
  have query (u : PTm n) (hu : Γ ⊢[PRAAx] le W u) :=
    later_at_query q J v one one zero zero one u hq (le_refl _) (le_refl _)
      (by ipra_le!) hz (le_trans (le_add_left _ _) hu)
  have dv : Γ ⊢[PRAAx] distanceBounded (centerValue q J k) (centerValue q J l) two (unit v) :=
    distance_congr (same k) (same l) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU (query k hk) (distance_symmetric _ _ _ _ hU (query l hl)))
  have du := derivatives_at_stages v q J k l hq (le_trans (le_add_right _ _) hk) (le_trans (le_add_right _ _) hl)
  have hnear : Γ ⊢[PRAAx] bounded (polePoint J) (innerNumerator J) (num 8) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
        (by ipra_le!) (by ipra_le!) (zero_le _) (zero_le _))
  have hm : Γ ⊢[PRAAx] bounded (derivativeAtOne q J l) M one :=
    bound_congr (derivative_readback q J l).eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_derivative_bounded q J l (polePoint J) hq hnear)
  have ratios := quotient_distance (derivativeAtOne q J k) (derivativeAtOne q J l)
    (centerValue q J k) (centerValue q J l) one two B B M (unit v) hB hB hU (floor r) (floor t) hm du dv
  have payment : Γ ⊢[PRAAx] le (C*unit s) (one*unit v) :=
    le_congr (mul_comm _ _) ((pw_add two s (binaryLength C)).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_left (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ C (unit v) one (unit s) hU (by ipra_pos) payment
    (distance_congr (.eqRefl _) (.eqRefl _) (congrAdd (one_mul B) (.eqRefl _)) (.eqRefl _) ratios)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalLogDerivative
