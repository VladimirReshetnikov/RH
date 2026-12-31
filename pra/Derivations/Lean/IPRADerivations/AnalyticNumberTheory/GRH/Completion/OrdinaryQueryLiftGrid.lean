import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftBody
import IPRADerivations.Foundations.LabelGrid

/-! # A common program for the last lift grid

The three varying indices are the group element t, the last row h
and the right factor s. Specializing the last two indices recovers
the lookup used by the class projection. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 83000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex pointCode subst_pointCode
  twoPrimeExtension subst_twoPrimeExtension)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (representative indexMap indexMap_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (labelRows label_rows_eq gridLabels grid_labels_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)

def liftGrid (b x B : PTm 1) : PTm 4 :=
  let z := var 3
  let atZ := fun v => inst1 v z
  let W := inst1 cutoffCoordinate x
  let U := auxiliaryRank W
  let row := representative (rankComparison codeRows codeIndex) (Frame.row.tag W) b x
  let v := inst2 row (pairT (atZ (nearRank W)) (var 1)) z
  let p := atZ (inst1 second x)
  let a := twoPrimeExtension (atZ U) (atZ (nearRank W*(num 5*U))) (atZ (degree x))
    (fstT v) p (sndT v) (inst2 (groupBody x) (var 0) z) (inst2 (groupBody x) (var 2) z)
  inst2 (indexMap (rankComparison codeRows codeIndex) B (pairT (liftTag x) x))
    (pointCode liftRows (fstT v+(p+p)) a) z

theorem lift_grid_at (b x B t h s : PTm 1) :
    inst4 (liftGrid b x B) t h s (var 0) =
      inst2 (liftBody b x h B (groupRow x s)) t (var 0) := by
  rw [liftBody_point]
  simp only [inst4,liftGrid,subst_inst2,subst_inst1,subst_pointCode,subst_twoPrimeExtension,
    PTm.subst_add,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,inst1_var,groupBody_at,indexMap_at]
  rfl

theorem lift_grid_rows {M : PRAModel} {z : M.V} (b x B h s A : PTm 1) :
    let N := groupSize x
    (labelRows (gridLabels (liftGrid b x B)) N (pairT (pairT h s) (var 0)) A ≐
      labelRows (liftBody b x h B (groupRow x s)) N (var 0) A) ∈ theory M z := by
  intro N
  apply label_rows_eq
  intro t _
  rw [← lift_grid_at]
  ipra_derive []
  exact grid_labels_at _ _ _ _ _

#print axioms lift_grid_at
#print axioms lift_grid_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots
