import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorRetained
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageCloseness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalValue

/-! Apply the same two-ended real secant argument to the regularized
principal column. StageCloseness compares the actual Taylor tables,
including at the pole, without charging the denominator of the query. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorPrincipal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open FarRightPrincipalClosed (principalRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone dyadic_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric
  distance_triangle_same distance_radius_mono_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRootSchedule (binaryLength binary_length_correct)
open KappaLinkRootSums (principalCost principal_log_derivative_at_one)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large report_stage_late)
open PrimeRemainderPrincipalRealLogDerivative (logDerivative collarScale report_floor)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderRetainedRealChart (vertex)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator
  scheduled_derivative_bounded scheduled_adjacent_derivative_error scheduled_derivative_error_at_step)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open RetainedWideVertexAgreement (query_eq_vertex)
open RHContourAnchorSecant (reverse reverse_bound reverse_step reverse_inverse)
open SplitLogDerivModel (logValue)
open StageClosenessLater (stageCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra (q J : PTm n) := binaryLength (two*stageCost q J)
def cost (q J : PTm n) := RHContourAnchorSecant.error
  (derivativeCap q J*outerNumerator J) (derivativeCap q J) (num 8*q)+principalCost q J

private theorem same_point (q J a b k l s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hk : Γ ⊢[PRAAx] le (s+extra q J) k) (hl : Γ ⊢[PRAAx] le k l) :
    let z := vertex J a b
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J l) z) (evaluate (source q J k) z) two (unit s) := by
  intro z
  ipra_rcases FarRightPrincipalValue.guards J b zero a zero hb ha h4 (zero_le _) (zero_le _) as
    ⟨phase,coord,box⟩
  have bound := StageCloseness.stage_closeness_le q J a b zero (b*zero) b k l hq hb hb
    (by ipra_le! with [ha]) phase coord box hl
  have read := query_eq_vertex J b zero a zero hb
  have hu := unit_positive (Γ := Γ) s
  exact distance_congr (evaluate_congr (.eqRefl _) read) (evaluate_congr (.eqRefl _) read)
    (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hu (distance_radius_mono_same hu Common.one_le_two
      (dyadic_rescale (binary_length_correct _).andE₁ hk bound)))

theorem against_roots (q J u v h r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (near : Γ ⊢[PRAAx] le (collarScale q J) (unit h))
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u))
    (hu : Γ ⊢[PRAAx] le (h+h+extra q J) u)
    (hv : Γ ⊢[PRAAx] le (reportStage q J u) v) (hr : Γ ⊢[PRAAx] le r h) :
    let b := unit h
    let R := principalRoots q J u
    Γ ⊢[PRAAx] distanceBounded (logDerivative q J (reportStage q J v) (b+one) b)
      (rootSum R (length R) (polePoint J)) (cost q J) (unit r) := by
  intro b R
  let k := reportStage q J u
  let l := reportStage q J v
  let z := polePoint J
  let w := vertex J (b+one) b
  have hb := unit_positive (Γ := Γ) h
  have h4 : Γ ⊢[PRAAx] le (b+one) (num 4*b) := by ipra_le! with [hb]
  have cz := (center_admitted (Γ := Γ) J).andE₁
  have cw := (RHContourAnchorRetained.admitted J b hb).andE₁
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_vertex_three_eighths_gap J one zero one zero (le_refl _) (by ipra_le!)
        (by ipra_le!) (zero_le _) (zero_le _))
  have hw := centered_vertex_three_eighths_gap J b zero (b+one) zero hb
    (by ipra_le!) h4 (zero_le _) (zero_le _)
  have dz := RHContourAnchorRetained.step J b hb
  have early := scheduled_adjacent_derivative_error q J k z w b hq hb hz hw cz cw dz
  have late := reverse _ _ _ _ _ (scheduled_derivative_error_at_step q J l w z _ _ b
    hq hb hw hz cw cz (reverse_step _ _ _ dz) (reverse_bound _ hb) (reverse_inverse _ hb))
  have hB : Γ ⊢[PRAAx] le one (num 8*q) := by ipra_le! with [hq]
  have fx := lower_weaken _ one (num 8*q) (num 3) (num 8*q) hB hB (by ipra_le! with [hq])
    (stored_pole_lower q J (reportLength u) hq (report_length_large u))
  have fy := report_floor q J v b one hq hb h4
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) near)
  have hk := le_trans hu (report_stage_late q J u hq)
  have hl := le_trans hv (report_stage_late q J v hq)
  have hz' := pole_point_eq_vertex (Γ := Γ) J
  have base := distance_congr (evaluate_congr (.eqRefl _) hz'.eqSymm) (evaluate_congr (.eqRefl _) hz'.eqSymm)
    (.eqRefl _) (.eqRefl _) (same_point q J one one k l _ hq (le_refl _) (le_refl _) (by ipra_le!) hk hl)
  have close : Γ ⊢[PRAAx] distanceBounded (logDerivative q J l (b+one) b)
      (logValue (source q J k) z)
      (RHContourAnchorSecant.error (derivativeCap q J*outerNumerator J) (derivativeCap q J) (num 8*q)) b :=
    RHContourAnchorSecant.compare _ _ _ _ _ _ _ _ _ _ _ hb hB
      (le_congr (pw_add two h h) (.eqRefl _) (le_refl _)) fx fy
      (scheduled_derivative_bounded q J k z hq hz) early late base
      (same_point q J (b+one) b k l _ hq hb (le_add_right _ _) h4 hk hl)
  have rk : Γ ⊢[PRAAx] le r (reportStage q J u) := by ipra_le! with [hr,hk]
  have ur := unit_positive (Γ := Γ) r
  exact distance_triangle_same _ _ _ _ _ _ ur
    (distance_radius_mono_den ur (unit_monotone hr) close)
    (distance_radius_mono_den ur (unit_monotone rk) (principal_log_derivative_at_one q J u hq small))

#print axioms against_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorPrincipal
