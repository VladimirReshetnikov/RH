import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenTerms

/-! # Transport the individual source checks into the scan

The common residue is read at the output index, independently
of which side of the pair is under consideration. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row out)
open MomentParameters (readField readField_at rowValues shared shared_at)
open RationalMatrixFamilies.PairScan (contribution)
open TraceDiagram (storeOrder stored_fields)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matEq)

theorem read_single (d : TraceDiagram 2) (K side X F A R : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C) :
    let p := source N m g t f E C y
    let u := params M B H m z g t f y v cfg k level N E a C x
    let i := inst2 (out K) w u
    let j := inst2 side w u
    let rowRead := fun P => inst2 (readField K (row K) P) w u
    let D := d.storedOrder.read w u
    (Γ ⊢[PRAAx] lt i M) → (Γ ⊢[PRAAx] lt j B) →
    (Γ ⊢[PRAAx] neg (matEq (contribution (screened X F) K side w u p) (zeroMat m m) m m)) →
    (Γ ⊢[PRAAx] single (inst2 (readField K side X) w u) (rowRead (positive A)) (inst2 R i p)
      (rowRead base) (rowRead blocks) (inst2 (sndT (fstT shared)) w u) (inst2 (sndT (sndT shared)) w u)
      D.E D.a D.C (inst2 (fstT (sndT shared)) w u)) := by
  intro p u i j rowRead D hi hj nz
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
  have hm : Γ ⊢[PRAAx] inst2 (fstT (sndT shared)) w u ≐ level := by
    simpa only [inst2,subst_fstT,subst_sndT] using
      (congrFst ((congrSnd e).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have ord := stored_fields (Γ := Γ) d w M B H m z p v cfg k f level N E a C x
  change Γ ⊢[PRAAx] (D.E ≐ E) ⋏ (D.a ≐ a) ⋏ (D.C ≐ C) at ord
  have hx : Γ ⊢[PRAAx] inst2 (readField K side X) w u ≐ inst2 X j (pairT i p) :=
    readField_at K side X w M B H m z p v q
  have ha : Γ ⊢[PRAAx] rowRead (positive A) ≐ inst2 A i p :=
    (ref (positive A)).eqTrans (positive_at _ _ _ _)
  change Γ ⊢[PRAAx] rowRead base ≐ g at hg
  change Γ ⊢[PRAAx] rowRead blocks ≐ t at ht
  ipra_rw [hx,ha,hg,ht,hf,hn,ord.andE₁,ord.andE₂.andE₁,ord.andE₂.andE₂,hm] using [subst_single]
  exact screened_item h hi hj nz

#print axioms read_single

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
