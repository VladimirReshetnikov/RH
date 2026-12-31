import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointLabels
import IPRADerivations.Foundations.GeneratedModels.FirstCoverMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLabelPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingPrograms

/-! # An ordinary class bound for every prefix of one comparison program

The search for a match never reads the size of the table. The principal
level used to bound the number of labels can be chosen after the original
input is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTwistParameter (coefficient)
open RationalDoubleCoset (TransportLevel isometricMask isometricRows isometricRows_mask
  activeRow point_labels pointRelation)
open TerminalLiftKernel.Program (classes)

def movingRelation (F : TransportLevel) (L V : PTm 2) (d X U c : PTm 1) :=
  let T := atLevel d X
  let f := fullCount (num 18480) X
  pointRelation F L V T.E T.a T.C U (two*f) T.scale c (f*f*(two+two*coefficient d))

def movingMask (L V : PTm 2) (d X U : PTm 1) :=
  let T := atLevel d X
  isometricMask L V T.E T.a T.C U (two*fullCount (num 18480) X)

theorem moving_valid {Γ : List (Fm PTm 1)} (L V : PTm 2) (d X U N y : PTm 1) :
    let T := atLevel (inst1 d y) (inst1 X y)
    Γ ⊢[PRAAx] isometricRows L V (movingMask L V d X U) N T.E T.a T.C (inst1 U y)
      (two*fullCount (num 18480) (inst1 X y)) y := by
  have h := isometricRows_mask (Γ := Γ) L V (atLevel d X).E (atLevel d X).a
    (atLevel d X).C U (two*fullCount (num 18480) X) N y
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension] at h
  exact h

variable {M : PRAModel} {x : M.V} {F : TransportLevel} {d X U c K y : PTm 1}

theorem moving_labels (L V : PTm 2)
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (N : PTm 1) :
    FirstCover.Labels M x (movingRelation F L V d X U c) N y (classes (inst1 X y))
      (activeRow M x (movingMask L V d X U) y) := by
  let T := atLevel d X
  let f := fullCount (num 18480) X
  let idx := movingLabel F L V (movingMask L V d X U) N
    (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) y
  refine point_labels F L V T.E T.a T.C U (two*f) T.scale c (f*f*(two+two*coefficient d))
    idx (var 0) ?_ ?_ ?_
  · dsimp only [T,f]
    rw [inst1_E,inst1_a,inst1_C,inst1_dimension]
    ipra_derive [bounds]
    exact trace_basis_at_level _ _ bounds.andE₁
  · dsimp only [T,f]
    rw [inst1_E,inst1_C,inst1_dimension,inst1_weight]
    ipra_derive []
    exact metric_weight _ _
  intro i j hi hj ai aj
  dsimp only [T,f]
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension,inst1_scale]
  unfold activeRow at ai aj
  ipra_derive [bounds,hi,hj,ai,aj]
  exact moving_label_pair bounds (moving_valid L V d X U N y) hi hj ai aj

theorem moving_capped (L V : PTm 2)
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x) :
    FirstCover.Capped M x (movingRelation F L V d X U c) y :=
  ⟨classes (inst1 X y),fun N => (moving_labels L V bounds N).length_le⟩

#print axioms moving_valid
#print axioms moving_labels
#print axioms moving_capped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
