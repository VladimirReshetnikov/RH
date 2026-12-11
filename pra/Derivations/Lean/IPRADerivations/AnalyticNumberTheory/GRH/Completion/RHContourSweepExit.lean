import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWeightedNodes

/-! Evaluate the observation transported from the physical point 2
at the centre of the target chart. One choice of precision at the
start works for the weighted agreement on all four sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepExit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainExit (chainPoint)
open AgreementChainModel (modelRadius modelCap)
open AgreementChainTable (table_point)
open ContourJoinNodeClear (onContour)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_congr)
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ModelGermChart (weighted_sum_congr)
open ModelGermPole (unit_succ)
open ModelGermWeighted (weightedSum)
open RetainedHorizontalContourGeometry (centered)
open RHContourSegment (scale)
open RHContourSegmentPath (at_node)
open RHContourSweep (ready boundary)
open RHContourWeightedNodes (uniform allNodes atColumn)
open WeightedContourNode (windowTable)
open WeightedContourRH (chartOrigin)
open WideTransformPair (stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (D : PTm n) := binaryLength (num 8*D)
def target (Ru Rt F M L B N D : PTm n) := stepDemand (B+modelCap Ru Rt one F M L) N (bits D)

ipra_subst bits
ipra_subst target [modelCap]

def sufficient (J S X U H P N K rb κ f r0 Ru Rt F M L B D : PTm n) : Fm PTm n :=
  le one D ⋏ le (modelRadius Ru Rt F M*unit (bits D+two)) (one*unit (succ N)) ⋏
  ready J S X U H P N K rb κ f r0 Ru Rt F M L B (target Ru Rt F M L B N D)

ipra_subst sufficient [modelRadius]

theorem at_base (z m : PTm n) (hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z) :
    Γ ⊢[PRAAx] qadd z (qmul m (chainPoint qzero qzero)) ≐ z := by
  ipra_gauss_eq with [hz] using [chainPoint]

theorem point (J S X U H P N K rb κ f r0 Ru Rt F M L B D A x j : PTm n)
    (given : Γ ⊢[PRAAx] sufficient J S X U H P N K rb κ f r0 Ru Rt F M L B D)
    (hA : Γ ⊢[PRAAx] le one A) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    let z := centered J x (A*S) j (A*U)
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (weightedSum K rb κ f r0 Ru Rt z) one (num 8*D) := by
  intro z
  unfold sufficient at given
  ipra_rcases given as ⟨hD,paid,ok⟩
  have obs := boundary J S X U H P N K rb κ f r0 Ru Rt F M L B _ A x j ok hA on
  unfold ready at ok
  ipra_rcases ok as ⟨hS,_,_,_,hF,hN,hP,res,all,_,_⟩
  have h2 := Common.one_le_mul _ _ Common.one_le_two hF
  have reach : Γ ⊢[PRAAx] le (one*num 3*(two*F)) (one*((two*F)*num 4)) := by ipra_le!
  have hz : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one := by ipra_bound_arith
  have data := at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ all hA on
  have near := table_point P N K rb κ f r0 Ru Rt z (scale F) _ one F M L one (two*F) one (two*F)
    B (modelCap Ru Rt one F M L) (bits D) qzero qzero (le_refl _) hF hN h2 data.andE₁ res
    data.andE₂.andE₁ (radius_bounded _ _ h2) reach (le_refl _) hP h2 reach data.andE₂.andE₂
    (le_refl _) paid obs hz hz
  have eq := at_base z (scale F)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (Common.one_le_mul _ _ hA hS))
  have pay : Γ ⊢[PRAAx] le (num 8*D) (unit (succ (bits D))) := by
    have h : Γ ⊢[PRAAx] le (num 8*D) (unit (bits D)) := (binary_length_correct _).andE₁
    ipra_le! with [h,unit_succ (Γ := Γ) (bits D)]
  exact distance_radius_mono_den (by ipra_pos with [hD]) pay
    (distance_congr (evaluate_congr (.eqRefl _) eq) (weighted_sum_congr eq)
      (.eqRefl _) (.eqRefl _) near)

/-- Specialize the uniform continuation to the weighted table used
in the window endpoint. -/
theorem all_points (J S X U H Pw d K rb κ f Ru Rt F M L B D : PTm n)
    (given : Γ ⊢[PRAAx] sufficient J S X U H (windowTable Pw d f (chartOrigin J))
      (d+(one+one)) K rb κ f (chartOrigin J) Ru Rt F M L B D) :
    Γ ⊢[PRAAx] uniform J S X U K rb κ f Ru Rt Pw d D := by
  unfold uniform
  ipra_enter [hA] with [given]
  unfold allNodes
  ipra_enter [on] with [given,hA]
  exact point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given hA on

#print axioms point
#print axioms all_points

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepExit
