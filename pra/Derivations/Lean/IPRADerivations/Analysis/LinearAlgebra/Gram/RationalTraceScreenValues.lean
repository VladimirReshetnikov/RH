import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCut

/-! # The cut and the trace row read the same order data

The cut uses the individual term payload. The rank argument uses
the shared values of the scan, including its stored trace order.
Compare both presentations at either side of a selected pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row out)
open MomentParameters (readField readField_at rowValues shared shared_at)
open RationalMatrixFamilies.PairScan (parameters)
open TraceDiagram (storeOrder stored_fields)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (N m g t f E C y : PTm n) :=
  input (pw N (two*f)) m g t f (tables N E C y)

def params (M B H m z g t f y v cfg k level N E a C x : PTm n) :=
  parameters M B H m z (source N m g t f E C y) v cfg (rowValues k f level N (storeOrder E a C x))

ipra_subst source [subst_input,subst_tables]
ipra_subst params [RationalMatrixFamilies.PairScan.subst_parameters,subst_source,
  rowValues,TraceDiagram.subst_storeOrder]

theorem read_entries (d : TraceDiagram 2) (c : Cut 2) (K side X : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C x : PTm n) :
    let u := params M B H m z g t f y v cfg k level N E a C x
    let read := fun P => inst2 (readField K side P) w u
    let b := computed c X
    let D := d.storedOrder.read w u
    Γ ⊢[PRAAx] entries (read b.rank) (read b.term) (read b.minor) (read X) D.E D.C
      (inst2 (readField K (row K) base) w u) (inst2 (readField K (row K) blocks) w u)
      (inst2 (sndT (fstT shared)) w u) (inst2 (sndT (sndT shared)) w u) := by
  intro u read b D
  let p := source N m g t f E C y
  let L := storeOrder E a C x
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
  have ord := stored_fields (Γ := Γ) d w M B H m z p v cfg k f level N E a C x
  change Γ ⊢[PRAAx] (D.E ≐ E) ⋏ (D.a ≐ a) ⋏ (D.C ≐ C) at ord
  have line (P : PTm 2) : Γ ⊢[PRAAx] read P ≐ inst2 P (inst2 side w u) (pairT (inst2 (out K) w u) p) :=
    readField_at K side P w M B H m z p v q
  change Γ ⊢[PRAAx] inst2 (readField K (row K) base) w u ≐ g at hg
  change Γ ⊢[PRAAx] inst2 (readField K (row K) blocks) w u ≐ t at ht
  ipra_rw [hg,ht,hf,hn,ord.andE₁,ord.andE₂.andE₂,line b.rank,line b.term,line b.minor,line X]
    using [subst_entries]
  exact evaluated c X _ _ _ _ _ _ _ _ _ _ _

#print axioms read_entries

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
