import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenKey

/-! # An action key read at either side of a filtered pair

Both the label program and the section calculation use the same
similarity. The positive block is evaluated once per output. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row out)
open MomentParameters (readField readField_at rowValues shared shared_at)
open RationalMatrixFamilies.PairScan (contribution)
open TraceDiagram (storeOrder stored_fields storedMatrix read_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_action (d : TraceDiagram 2) (K side X A R : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C P x : PTm n) :
    let p := source N m g t f E C (pairT P y)
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let read := fun Q => inst2 (readField K side Q) w u
    let ref := fun Q => inst2 (readField K (row K) Q) w u
    let D := d.storedOrder.read w u
    Γ ⊢[PRAAx] contribution (key X A R) K side w u p ≐
      action (read X) (ref (positive A)) (inst2 storedMatrix w u) (inst2 (sndT (sndT shared)) w u)
        D.E D.C (ref base) (ref blocks) (inst2 (sndT (fstT shared)) w u) (read R) := by
  intro p u read rowRead D
  let L := storeOrder E a C (pairT P x)
  let q := pairT cfg (rowValues k f level N L)
  have ref := fun P => readField_at (Γ := Γ) K (row K) P w M B H m z p v q
  have hg := (ref base).eqTrans (base_at _ _ _ _ _ _ _ _)
  have ht := (ref blocks).eqTrans (blocks_at _ _ _ _ _ _ _ _)
  have e := shared_at (Γ := Γ) w M B H m z p v cfg k f level N L
  change Γ ⊢[PRAAx] inst2 shared w u ≐ pairT (pairT k f) (pairT level N) at e
  have hf : Γ ⊢[PRAAx] inst2 (sndT (fstT shared)) w u ≐ f := by
    simpa only [inst2,subst_fstT,subst_sndT] using
      (congrSnd ((congrFst e).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)
  have hn : Γ ⊢[PRAAx] inst2 (sndT (sndT shared)) w u ≐ N := by
    simpa only [inst2,subst_sndT] using
      (congrSnd ((congrSnd e).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  have ord := stored_fields (Γ := Γ) d w M B H m z p v cfg k f level N E a C (pairT P x)
  change Γ ⊢[PRAAx] (D.E ≐ E) ⋏ (D.a ≐ a) ⋏ (D.C ≐ C) at ord
  have line (P : PTm 2) : Γ ⊢[PRAAx] read P ≐ inst2 P (inst2 side w u) (pairT (inst2 (out K) w u) p) :=
    readField_at K side P w M B H m z p v q
  have ha : Γ ⊢[PRAAx] rowRead (positive A) ≐ inst2 A (inst2 (out K) w u) p :=
    (ref (positive A)).eqTrans (positive_at _ _ _ _)
  have hp : Γ ⊢[PRAAx] inst2 storedMatrix w u ≐ P :=
    read_matrix w M B H m z p v cfg k f level N E a C P x
  change Γ ⊢[PRAAx] rowRead base ≐ g at hg
  change Γ ⊢[PRAAx] rowRead blocks ≐ t at ht
  exact (key_at X A R _ _ N m g t f E C P y).eqTrans
    (action_congr (line X) ha hp hn ord.andE₁ ord.andE₂.andE₂ hg ht hf (line R)).eqSymm

#print axioms read_action

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
