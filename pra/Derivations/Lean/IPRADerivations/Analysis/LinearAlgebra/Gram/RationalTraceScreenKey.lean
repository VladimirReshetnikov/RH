import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeyLabels

/-! # Keys for the screened trace terms

The similarity belongs to the query. The positive correction can
depend on the output but must be common to all its terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalMatrixFamilies (allLabels)
open RationalMatrixFamilies.KeyLabels (all_labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positive (A : PTm 2) : PTm 2 := inst2 A (fstT (var 1)) (sndT (var 1))

def key (X A R : PTm 2) : PTm 2 :=
  let N := fstT trailer
  let E := fstT (sndT trailer)
  let C := fstT (sndT (sndT trailer))
  let P := fstT (sndT (sndT (sndT trailer)))
  let f := fstT (sndT (sndT (sndT (sndT (sndT (var 1))))))
  action X (positive A) P N E C base blocks f R

def labels (c : Cut 2) (X A : PTm 2) :=
  let b := computed c X
  RationalMatrixFamilies.KeyLabels.tag (key X A b.rank) b.term

theorem positive_at (A : PTm 2) (j i p : PTm n) :
    Γ ⊢[PRAAx] inst2 (positive A) j (pairT i p) ≐ inst2 A i p := by
  unfold inst2
  simp only [positive,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  exact congrInst2 A (fst_pair _ _) (snd_pair _ _)

theorem action_congr {X A P N E C g t f r X' A' P' N' E' C' g' t' f' r' : PTm n}
    (eX : Γ ⊢[PRAAx] X ≐ X') (eA : Γ ⊢[PRAAx] A ≐ A') (eP : Γ ⊢[PRAAx] P ≐ P')
    (eN : Γ ⊢[PRAAx] N ≐ N') (eE : Γ ⊢[PRAAx] E ≐ E') (eC : Γ ⊢[PRAAx] C ≐ C')
    (eg : Γ ⊢[PRAAx] g ≐ g') (et : Γ ⊢[PRAAx] t ≐ t') (ef : Γ ⊢[PRAAx] f ≐ f')
    (er : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] action X A P N E C g t f r ≐ action X' A' P' N' E' C' g' t' f' r' := by
  ipra_rw [eX,eA,eP,eN,eE,eC,eg,et,ef,er] using [subst_action]

theorem key_at (X A R : PTm 2) (j i N m g t f E C P y : PTm n) :
    let p := source N m g t f E C (pairT P y)
    let w := pairT i p
    Γ ⊢[PRAAx] inst2 (key X A R) j w ≐
      action (inst2 X j w) (inst2 A i p) P N E C g t f (inst2 R j w) := by
  intro p w
  dsimp only [p,w]
  unfold inst2
  simp only [key,trailer,base,blocks,subst_action,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  refine action_congr (.eqRefl _) (positive_at A j i p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.eqRefl _)
  all_goals
    unfold source input header tables
    ipra_pair_simp

theorem label_bound (c : Cut 2) (X A : PTm 2) (M B p : PTm n) :
    Γ ⊢[PRAAx] allLabels (labels c X A) M B (succ B) (pairT B p) :=
  all_labels _ _ _ _ _

#print axioms action_congr
#print axioms positive_at
#print axioms key_at
#print axioms label_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
