import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder
import IPRADerivations.Foundations.MonusBounds

/-! Every real continuation center is a positive distance to the
right of the barrier. The same distance works for the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPoleClearance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open JoinNoGoOrder (lower_radius)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open RetainedHorizontalContourGeometry (subst_point)
open RHContourChartPoles (pole)
open RHContourRealCentre (denominator index lastIndex point index_split)
open RHContourRealPath (scale steps scale_positive)
open WeightedContourRH (chartOrigin chart_point_centered)
open WeightedContourTables (chartPoint)

open private positive_radius_difference from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem physical (J W E D t : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] chartPoint (chartOrigin J) (point J W E D t) ≐
      radiusPoint (monus (index W E D) t) (denominator W E D) := by
  let B := denominator W E D
  let a := monus (index W E D) t
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [scale_positive W E D hW hE hD] using [B,denominator]
  refine (FarRightPrincipalChart.chart_vertex_point J a B zero zero hB).eqTrans ?_
  change Γ ⊢[PRAAx] RetainedHorizontalContourGeometry.point a B zero (B*zero) ≐ radiusPoint a B
  have zeroHeight : Γ ⊢[PRAAx] RetainedHorizontalContourGeometry.point a B zero (B*zero) ≐
      RetainedHorizontalContourGeometry.point a B zero zero := by
    ipra_congr (RetainedHorizontalContourGeometry.point (var 0) (var 1) zero (var 2) : PTm 3)
      with [.eqRefl a, .eqRefl B, (by ipra_ring : Γ ⊢[PRAAx] B*zero ≐ zero)]
  exact zeroHeight

private theorem origin_barrier (q r0 rb s β B E a C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] qsub q r0 ≐ s) (hr : Γ ⊢[PRAAx] qsub rb r0 ≐ β)
    (hs : Γ ⊢[PRAAx] s ≐ radiusPoint a B) (hβ : Γ ⊢[PRAAx] β ≐ radiusPoint C E)
    (above : Γ ⊢[PRAAx] le ((two*C+one)*B) ((two*E)*a)) :
    Γ ⊢[PRAAx] lower (qsub q rb) one (two*E) ⋏ lower (qsub q r0) one (two*E) := by
  have h2E : Γ ⊢[PRAAx] le one (two*E) := by ipra_pos
  have hBE : Γ ⊢[PRAAx] le one (B*E) := by ipra_pos
  have ordered : Γ ⊢[PRAAx] le (C*B) (a*E) :=
    Common.mul_cancel_le Common.one_le_two (by ipra_le! with [above])
  let gap := monus (a*E) (C*B)
  have gapRoom : Γ ⊢[PRAAx] le B (two*gap) := by
    have split := congrMul (.eqRefl two) (eq_add_of_le ordered)
    ipra_le! with [above,split] using [gap]
  have cross : Γ ⊢[PRAAx] qsub q rb ≐ radiusPoint gap (B*E) := by
    have cancel : Γ ⊢[PRAAx] qsub q rb ≐ qsub (qsub q r0) (qsub rb r0) := by ipra_gauss_eq
    exact cancel.eqTrans
      ((qsub_congr (hq.eqTrans hs) (hr.eqTrans hβ)).eqTrans
        (positive_radius_difference a B C E hB hE ordered))
  have atBarrier := lower_congr cross.eqSymm (.eqRefl _) (.eqRefl _)
    (lower_radius gap (B*E) one (two*E) hBE h2E
      (by ipra_le! with [mul_le_mul_right E gapRoom]))
  have atOrigin := lower_congr (hq.eqTrans hs).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_radius a B one (two*E) hB h2E (by ipra_le! with [above]))
  exact .andI atBarrier atOrigin

/-- Each later model chart is separated by at least 1/(2E) from both
explicit poles, all the way through the last center. -/
theorem clear (J W C E D t : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E) (ht : Γ ⊢[PRAAx] le t (steps W C E D)) :
    Γ ⊢[PRAAx] lower (qsub (point J W E D t) (pole J C E)) one (two*E) ⋏
      lower (qsub (point J W E D t) (chartOrigin J)) one (two*E) := by
  let B := denominator W E D
  let a := monus (index W E D) t
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [scale_positive W E D hW hE hD] using [B,denominator]
  have htail : Γ ⊢[PRAAx] le (lastIndex W C D) a :=
    le_monus_of_add_le (by ipra_le! with [index_split W C E D hE hC,ht] using [a])
  have align : Γ ⊢[PRAAx] (two*C+one)*B ≐ (two*E)*lastIndex W C D := by
    unfold B denominator scale lastIndex
    ipra_ring
  have above := le_congr align.eqSymm (.eqRefl _) (mul_le_mul_left (two*E) htail)
  have barrier := chart_point_centered J C E zero zero hE
  exact origin_barrier (point J W E D t) (chartOrigin J) (pole J C E)
    (chartPoint (chartOrigin J) (point J W E D t)) (RetainedHorizontalContourGeometry.point C E zero zero)
    B E a C hB hE (.eqRefl _) barrier (physical J W E D t hW hE hD) (.eqRefl _) above

#print axioms physical
#print axioms clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPoleClearance
