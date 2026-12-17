import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceImaginaryNorm

/-! # Share the norm similarity with all rows of a trace diagram -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (rowValues shared shared_at)
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalMatrixFamilies.PairScan (parameters values values_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C P N f : PTm n}

def storedMatrix : PTm 2 := fstT (sndT (sndT (inst1 values (var 1))))

theorem read_matrix (w M B H m z y v cfg k f level N E a C P x : PTm n) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    Γ ⊢[PRAAx] inst2 storedMatrix w u ≐ P := by
  intro u
  have h := values_at (Γ := Γ) M B H m z y v cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
  simp only [u,storedMatrix,inst2,subst_fstT,subst_sndT,subst_inst1,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [h] using [subst_inst1]
  unfold rowValues storeOrder
  ipra_pair_simp

theorem read_similarity (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k level x : PTm n)
    (norm : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f)) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let p := (d.prepared c K).read w u
    let r := ((d.prepared c K).output mix c K).read w u
    Γ ⊢[PRAAx] traceSimilarity p.E p.a p.C (inst2 storedMatrix w u) r.N (two*r.f) := by
  intro u p r
  let extra := storeOrder E a C (pairT P x)
  have dims : Γ ⊢[PRAAx] r.f ≐ f :=
    read_count (d.prepared c K) mix c K w M B H m z y v cfg k f level N extra
  have hn : Γ ⊢[PRAAx] r.N ≐ N := by
    change Γ ⊢[PRAAx] inst2 (sndT (sndT shared)) w u ≐ N
    have eq := shared_at (Γ := Γ) w M B H m z y v cfg k f level N extra
    simpa only [inst2,subst_sndT] using
      (congrSnd ((congrSnd eq).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  have mat : Γ ⊢[PRAAx] inst2 storedMatrix w u ≐ P :=
    read_matrix w M B H m z y v cfg k f level N E a C P x
  have fields := stored_fields (Γ := Γ) (d.crossWeights c K) w M B H m z y v cfg k f level N E a C (pairT P x)
  change Γ ⊢[PRAAx] (p.E ≐ E) ⋏ (p.a ≐ a) ⋏ (p.C ≐ C) at fields
  ipra_rcases fields as ⟨e,b,t⟩
  ipra_rw [e,b,t,mat,hn,dims] using [subst_traceSimilarity]
  exact norm

def similarities (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) (J u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let p := d.read (var 0) (Syn.shift u)
    let r := (d.output mix c K).read (var 0) (Syn.shift u)
    traceSimilarity p.E p.a p.C (inst2 storedMatrix (var 0) (Syn.shift u)) r.N (two*r.f))

theorem stored_similarities (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J M B H m z y v cfg k level x : PTm n)
    (norm : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f)) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    Γ ⊢[PRAAx] (d.prepared c K).similarities mix c K J u := by
  dsimp only [similarities]
  ipra_enter [hw] with [norm] using [subst_traceSimilarity,rowValues,subst_storeOrder]
  exact read_similarity d mix c K _ _ _ _ _ _ _ _ _ _ _ _ norm

#print axioms stored_similarities

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
