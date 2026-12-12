import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFramePadding

/-! The only determinant ratio needed is on the two fixed frames.
The common family coordinates are read modulo the defining polynomial
on the original stacks. They generate the entire twisted family. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open TerminalCorrectedGram (Data)
open TerminalIndexResidues (entries gram_actions)
open TerminalIndexSplit (forward paired det changed forward_of_stacks subst_leftChange subst_rightChange)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (refl compose symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameGram (a : Data n) (P Q d : PTm n) :=
  changed a (full P d a.rowCount a.columnCount) (full Q d a.rowCount a.columnCount)

def family (a : Data n) (P Q A B d : PTm n) :=
  twisted a (left P A d a.rowCount a.columnCount) (right Q B d a.rowCount a.columnCount) (d+d)

def coordinates (a : Data n) (P Q A B d : PTm n) :=
  let f := family a P Q A B d
  entries a.F a.degree a.left f.left a.entryDegree a.rowCount a.columnCount ⋏
  entries a.F a.degree a.right f.right a.entryDegree a.rowCount a.columnCount

theorem from_frame (a : Data n) (P Q A B d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d)) :
    Γ ⊢[PRAAx] forward a.F (det a a.columnCount A d) (det a a.columnCount B d)
      (frameGram a P Q d).D (family a P Q A B d).D a.degree := by
  refine forward_of_stacks a (frameGram a P Q d).left (frameGram a P Q d).right
    (family a P Q A B d).left (family a P Q A B d).right A d B d hm ?_ ?_
  · ipra_rw [hw] using [subst_leftChange]
    exact frame_left _ _ _ _ _
  · ipra_rw [hw] using [subst_rightChange]
    exact frame_right _ _ _ _ _

theorem volume (a : Data n) (P Q T U A B d : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d))
    (v : Γ ⊢[PRAAx] paired a.F (frameGram a T U d).D (frameGram a P Q d).D a.Z a.degree)
    (c : Γ ⊢[PRAAx] coordinates a P Q A B d) :
    Γ ⊢[PRAAx] paired a.F (family a T U A B d).D a.D a.Z a.degree := by
  have x := from_frame a P Q A B d hm hw
  have y := from_frame a T U A B d hm hw
  have f := common_coordinates x y v
  have e := gram_actions a a.left a.right (family a P Q A B d).left
    (family a P Q A B d).right hm c.andE₁ c.andE₂
  unfold paired at f ⊢
  exact TerminalIndexedMatrix.trans f (compose (symm e) (refl (action a.F a.Z a.degree) a.degree))

#print axioms from_frame
#print axioms volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
