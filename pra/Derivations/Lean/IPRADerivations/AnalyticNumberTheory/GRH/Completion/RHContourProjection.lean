import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCompact
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRegion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountContradiction

/-! Project each root in the enlarged box onto Re = 2 at its own
denominator. Uniform separation of these right-strip vertices pays
the right-side guard for the compact cover. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourProjection

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_eval eval_re_code eval_im_code)
open ContourCountContradiction (lower_bounded_absurd)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded_difference_iff distanceBounded qsub)
open GaussianRootAlgebra (re_sub im_sub)
open HighStageRootsRegion (canonical_vertex)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRightCrossingSeparation (rightVertexRow)
open RHContourTubeZone (zone)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open TubeMarksSearch (rightTube)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem close (J D H x j S : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (l : Γ ⊢[PRAAx] le (S*(two*D)) (S*x+D)) (r : Γ ⊢[PRAAx] le (S*x) (S*(two*D)+D)) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J D H (two*D) j) (centeredVertex J D H x j) one S := by
  refine (bounded_difference_iff _ _ _ _ _ one S hD hS
    (centered_vertex_represents _ _ _ _ _ hD) (centered_vertex_represents _ _ _ _ _ hD)).iffMpr ?_
  ipra_le sl l * sl r using
    simp only [normSq_eval, re_sub, im_sub, vertexNumerator, eval_re_code, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

theorem position (J r : PTm n) (hz : Γ ⊢[PRAAx] zone J r) :
    let D := rawDen r
    let H := J+num 8
    Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) ⋏
      le (imagNegative r) (D*H+imagPositive r) ⋏ le (rightVertexRow H r) (two*(D*H)) := by
  intro D H
  unfold zone at hz
  ipra_rcases hz as ⟨left,_,down,up⟩
  have lo : Γ ⊢[PRAAx] le (imagNegative r) (D*H+imagPositive r) := by
    ipra_le! with [down] using [D,H]
  have eq : Γ ⊢[PRAAx] D*H+imagPositive r ≐ imagNegative r+rightVertexRow H r := eq_add_of_le lo
  exact .andI (Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 32 : PTm n) by ipra_pos)
    (le_trans (le_add_left _ _) left)) (.andI lo (by ipra_le! with [up,eq] using [D,H]))

theorem guard (J r S F : PTm n) (hr : Γ ⊢[PRAAx] canonical r)
    (hz : Γ ⊢[PRAAx] zone J r) (hF : Γ ⊢[PRAAx] le one F)
    (cost : Γ ⊢[PRAAx] lt F S)
    (far : Γ ⊢[PRAAx] lower (qsub (centeredVertex J (rawDen r) (J+num 8)
      (two*rawDen r) (rightVertexRow (J+num 8) r)) r) one F) :
    Γ ⊢[PRAAx] rightTube J S one r := by
  let D := rawDen r
  let H := J+num 8
  let x := rootAbscissa J r
  let j := rightVertexRow H r
  let a := (S+S)*D+S*realNegative r
  let b := S*realPositive J r
  have hS := le_trans hF (le_of_lt cost)
  have hd := raw_den_positive (Γ := Γ) r
  ipra_rcases position J r hz as ⟨lo,down,_⟩
  have vert := canonical_vertex J H r hr lo down
  have re : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+x := eq_add_of_le lo
  have scaled := congrMul (.eqRefl S) re
  ipra_cases lt_or_le b (a+one*D) as [rgt,away] with [scaled,hd,hF,hS,cost,far,vert]
  swap
  · exact .orI₁ away
  ipra_cases lt_or_le a (b+one*D) as [lft,away] with [rgt,scaled,hd,hF,hS,cost,far,vert]
  swap
  · exact .orI₂ away
  have near := close J D H x j S hd hS
    (by ipra_le! with [lft,scaled] using [a,b]) (by ipra_le! with [rgt,scaled] using [a,b])
  exact lower_bounded_absurd _ one F one S _ hF hS far
    (distance_congr (.eqRefl _) vert (.eqRefl _) (.eqRefl _) near) (by ipra_le! with [cost])

#print axioms close
#print axioms position
#print axioms guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourProjection
