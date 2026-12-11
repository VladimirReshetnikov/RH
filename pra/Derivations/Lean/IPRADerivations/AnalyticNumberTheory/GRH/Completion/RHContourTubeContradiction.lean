import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeContinuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeMarks

/-! For the tube-marked rectangle the local approximation and cap
force equal counts. On the lower-bound side a positive count on
one list and zero on the other give a contradiction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeContradiction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourCountRoots (offSides)
open ContourJoinPoleTest (joint_mesh_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (reciprocal qone)
open RetainedRectangleRootSelection (crossingCount)
open RHContourModelBound (excludes_five)
open RHContourTube (guarded outside miss off_sides)
open RHContourSeparation (separated of_guarded)
open RHContourTubeContinuation (degree sized nodes_of_separated estimates)
open RHContourTubeMarks (C E S U scale horizontal vertical paid pole_gap of_cover)
open RHContourTubeZone (cover)
open RHContourWeightedNodes (at_mesh sides)
open RHContourWindow (Window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_uniform (w : Window n)
    (hS : Γ ⊢[PRAAx] le one w.S) (pos : Γ ⊢[PRAAx] le one w.X)
    (hX : Γ ⊢[PRAAx] lt w.X w.S)
    (left : Γ ⊢[PRAAx] le w.S (two*w.X)) (right : Γ ⊢[PRAAx] le (num 4*w.X) (num 3*w.S))
    (low : Γ ⊢[PRAAx] le w.S w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (hE : Γ ⊢[PRAAx] le one w.E) (β : Γ ⊢[PRAAx] lt (w.S*w.C) (w.X*w.E))
    (offU : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Ru)
    (offT : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (hf : Γ ⊢[PRAAx] qmul w.f (reciprocal w.f) ≐ qone) (fl : Γ ⊢[PRAAx] lower w.f one one)
    (hP : Γ ⊢[PRAAx] length w.Pw ≐ succ w.d)
    (uniform : Γ ⊢[PRAAx] RHContourWeightedNodes.uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw w.d w.D)
    (differ : Γ ⊢[PRAAx] neg (crossingCount w.J w.S w.X w.U w.Ru ≐
      crossingCount w.J w.S w.X w.U w.Rt)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hG : Γ ⊢[PRAAx] le one (w.G zero) := by ipra_pos using [Window.G]
  have hA : Γ ⊢[PRAAx] le one (w.A zero) :=
    joint_mesh_positive _ _ _ (Common.one_le_mul _ _ hG (raw_den_positive _))
  have upper : Γ ⊢[PRAAx] le w.X (two*w.S) := by ipra_le! with [hX]
  have hU := le_trans hS low
  have sampled := at_mesh w.J w.S w.X w.U (w.A zero) w.K w.rb w.κ w.f w.Ru w.Rt w.Pw
    w.d w.D uniform hA
  have near := sides w.J w.S w.X w.U (w.A zero) w.K w.rb w.κ w.f w.Ru w.Rt w.Pw
    w.d w.D hS hA pos hX left right low (miss _ _ _ _ _ gap)
    hf fl hP (le_add_right _ _) sampled
  have small := w.upper zero hS pos hX hU high hE β hP hf near
  exact (excludes_five w.J w.S w.X w.U w.H w.Ru w.Rt (w.F zero) hS upper high
    offU offT differ (w.mesh zero)).impE small

theorem of_separated (w : Window n) (B : PTm n)
    (hS : Γ ⊢[PRAAx] le one w.S) (pos : Γ ⊢[PRAAx] le one w.X)
    (hX : Γ ⊢[PRAAx] lt w.X w.S)
    (left : Γ ⊢[PRAAx] le w.S (two*w.X)) (right : Γ ⊢[PRAAx] le (num 4*w.X) (num 3*w.S))
    (low : Γ ⊢[PRAAx] le w.S w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (hE : Γ ⊢[PRAAx] le one w.E) (β : Γ ⊢[PRAAx] lt (w.S*w.C) (w.X*w.E))
    (offU : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Ru)
    (offT : Γ ⊢[PRAAx] offSides w.J w.S w.X w.U w.Rt)
    (gu : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (hf : Γ ⊢[PRAAx] qmul w.f (reciprocal w.f) ≐ qone) (fl : Γ ⊢[PRAAx] lower w.f one one)
    (hP : Γ ⊢[PRAAx] length w.Pw ≐ succ (degree w B))
    (given : Γ ⊢[PRAAx] estimates w B)
    (differ : Γ ⊢[PRAAx] neg (crossingCount w.J w.S w.X w.U w.Ru ≐
      crossingCount w.J w.S w.X w.U w.Rt)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have upper : Γ ⊢[PRAAx] le w.X (two*w.S) := by ipra_le! with [hX]
  exact of_uniform (sized w B) hS pos hX left right low high hE β offU offT gap hf fl hP
    (nodes_of_separated w B hS upper (le_trans hS low) high gu gt gap given) differ

theorem contradiction (w : Window n) (B : PTm n)
    (hS : Γ ⊢[PRAAx] le one w.S) (pos : Γ ⊢[PRAAx] le one w.X)
    (hX : Γ ⊢[PRAAx] lt w.X w.S)
    (left : Γ ⊢[PRAAx] le w.S (two*w.X)) (right : Γ ⊢[PRAAx] le (num 4*w.X) (num 3*w.S))
    (low : Γ ⊢[PRAAx] le w.S w.U) (high : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (hE : Γ ⊢[PRAAx] le one w.E) (β : Γ ⊢[PRAAx] lt (w.S*w.C) (w.X*w.E))
    (gu : Γ ⊢[PRAAx] guarded w.J w.S w.X w.U w.Ru)
    (gt : Γ ⊢[PRAAx] guarded w.J w.S w.X w.U w.Rt)
    (gap : Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb)
    (hf : Γ ⊢[PRAAx] qmul w.f (reciprocal w.f) ≐ qone) (fl : Γ ⊢[PRAAx] lower w.f one one)
    (hP : Γ ⊢[PRAAx] length w.Pw ≐ succ (degree w B))
    (given : Γ ⊢[PRAAx] estimates w B)
    (differ : Γ ⊢[PRAAx] neg (crossingCount w.J w.S w.X w.U w.Ru ≐
      crossingCount w.J w.S w.X w.U w.Rt)) :
    Γ ⊢[PRAAx] Fm.bot :=
  of_separated w B hS pos hX left right low high hE β (off_sides _ _ _ _ _ gu)
    (off_sides _ _ _ _ _ gt) (of_guarded _ _ _ _ _ hS gu) (of_guarded _ _ _ _ _ hS gt)
    gap hf fl hP given differ

def window (J T M W Ru Rt K κ f Pw : PTm n) : Window n :=
  ⟨J,S T M,RHContourTubeMarks.X J T M W,U J T M W,J+num 5,Ru,Rt,K,C T,E T,κ,f,Pw,zero⟩

/-- Continuation on the tube-marked rectangle, leaving the choice of
degree and starting disk to the caller. -/
def Continues (Γ : List (Fm PTm n)) (w : Window n) (d : PTm n) : Prop :=
  (Γ ⊢[PRAAx] le one w.S) → (Γ ⊢[PRAAx] le w.X (two*w.S)) →
  (Γ ⊢[PRAAx] le one w.U) → (Γ ⊢[PRAAx] le w.U (w.S*w.H)) →
  (Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Ru) →
  (Γ ⊢[PRAAx] separated w.J w.S w.X w.U w.Rt) →
  (Γ ⊢[PRAAx] outside w.J w.S w.X w.U w.rb) →
  (Γ ⊢[PRAAx] RHContourWeightedNodes.uniform w.J w.S w.X w.U w.K w.rb w.κ w.f w.Ru w.Rt w.Pw d w.D)

theorem of_continuation (J T M W Ru Rt K κ f Pw d : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (cu : Γ ⊢[PRAAx] cover J (S T M) W Ru)
    (offT : Γ ⊢[PRAAx] offSides J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt)
    (gt : Γ ⊢[PRAAx] separated J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) (fl : Γ ⊢[PRAAx] lower f one one)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (given : Continues Γ (window J T M W Ru Rt K κ f Pw) d)
    (pos : Γ ⊢[PRAAx] le one (crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Ru))
    (none : Γ ⊢[PRAAx] crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt ≐ zero) :
    Γ ⊢[PRAAx] Fm.bot := by
  let w := window J T M W Ru Rt K κ f Pw
  have h32 := scale T M hT
  have hS : Γ ⊢[PRAAx] le one (S T M) := le_trans (by ipra_pos) h32
  ipra_rcases horizontal J T M W hT hW as ⟨hx,left,right,_,_⟩
  ipra_rcases vertical J T M W hT hW as ⟨low,high⟩
  ipra_rcases paid J T M W hT as ⟨hE,_,gap⟩
  have hX : Γ ⊢[PRAAx] lt (RHContourTubeMarks.X J T M W) (S T M) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_pos)
    ipra_le! with [right,h32]
  have hU : Γ ⊢[PRAAx] le (S T M) (U J T M W) := le_trans (by ipra_le!) low
  have β : Γ ⊢[PRAAx] lt (S T M*C T) (RHContourTubeMarks.X J T M W*E T) := by ipra_le! with [gap,hS]
  have gu := of_cover _ _ _ _ _ hT hW cu
  have upper : Γ ⊢[PRAAx] le (RHContourTubeMarks.X J T M W) (two*(S T M)) := by ipra_le! with [hX]
  have outside := pole_gap J T M W hT
  have uniform := given hS upper (le_trans hS hU) high (of_guarded _ _ _ _ _ hS gu) gt outside
  refine of_uniform {w with d := d} hS hx hX left right hU high hE β
    (off_sides _ _ _ _ _ gu) offT outside hf fl hP uniform ?_
  exact .impI (le_lt_absurd _ (le_congr (.eqRefl _) (Prf.hyp0.eqTrans none.wk) pos.wk)
      (Order.lt_succ_of_le (le_refl zero)))

theorem of_one_cover (J T M W Ru Rt K κ f Pw B : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (cu : Γ ⊢[PRAAx] cover J (S T M) W Ru)
    (offT : Γ ⊢[PRAAx] offSides J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt)
    (gt : Γ ⊢[PRAAx] separated J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) (fl : Γ ⊢[PRAAx] lower f one one)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ (degree (window J T M W Ru Rt K κ f Pw) B))
    (given : Γ ⊢[PRAAx] estimates (window J T M W Ru Rt K κ f Pw) B)
    (pos : Γ ⊢[PRAAx] le one (crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Ru))
    (none : Γ ⊢[PRAAx] crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt ≐ zero) :
    Γ ⊢[PRAAx] Fm.bot := by
  let w := window J T M W Ru Rt K κ f Pw
  exact of_continuation J T M W Ru Rt K κ f Pw (degree w B) hT hW cu offT gt hf fl hP
    (fun hs hx hu hh iu it gap => nodes_of_separated w B hs hx hu hh iu it gap given) pos none

theorem of_covers (J T M W Ru Rt K κ f Pw B : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (cu : Γ ⊢[PRAAx] cover J (S T M) W Ru)
    (ct : Γ ⊢[PRAAx] cover J (S T M) W Rt)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) (fl : Γ ⊢[PRAAx] lower f one one)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ (degree (window J T M W Ru Rt K κ f Pw) B))
    (given : Γ ⊢[PRAAx] estimates (window J T M W Ru Rt K κ f Pw) B)
    (pos : Γ ⊢[PRAAx] le one (crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Ru))
    (none : Γ ⊢[PRAAx] crossingCount J (S T M) (RHContourTubeMarks.X J T M W) (U J T M W) Rt ≐ zero) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hS : Γ ⊢[PRAAx] le one (S T M) := le_trans (by ipra_pos) (scale T M hT)
  have gt := of_cover _ _ _ _ _ hT hW ct
  exact of_one_cover J T M W Ru Rt K κ f Pw B hT hW cu (off_sides _ _ _ _ _ gt)
    (of_guarded _ _ _ _ _ hS gt) hf fl hP given pos none

#print axioms of_uniform
#print axioms of_continuation
#print axioms of_separated
#print axioms of_one_cover
#print axioms contradiction
#print axioms of_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeContradiction
