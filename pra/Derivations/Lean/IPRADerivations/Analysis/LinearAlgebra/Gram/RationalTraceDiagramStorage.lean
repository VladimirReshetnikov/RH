import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramRows

/-! # Store the common algebra tables once for a scan of trace rows -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (rowValues shared shared_at)
open RationalMatrixFamilies.PairScan (parameters values values_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def storeOrder (E a C x : PTm n) := pairT (pairT E (pairT a C)) x

ipra_subst storeOrder []

def storedOrder (d : TraceDiagram 2) :=
  let t := fstT (sndT (inst1 values (var 1)))
  {d with E := fstT t, a := fstT (sndT t), C := sndT (sndT t)}

theorem stored_fields (d : TraceDiagram 2) (w M B H m z y v cfg k f level N E a C x : PTm n) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
    let p := d.storedOrder.read w u
    Γ ⊢[PRAAx] (p.E ≐ E) ⋏ (p.a ≐ a) ⋏ (p.C ≐ C) := by
  intro u p
  have h := values_at (Γ := Γ) M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
  simp only [p,read,storedOrder,inst2,subst_fstT,subst_sndT,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one]
  unfold u
  ipra_rw [h] using [subst_inst1]
  unfold rowValues storeOrder
  exact .andI (by ipra_pair_simp) (.andI (by ipra_pair_simp) (by ipra_pair_simp))

theorem read_count (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k f level N x : PTm n) :
    let u := parameters M B H m z y v cfg (rowValues k f level N x)
    Γ ⊢[PRAAx] ((d.build mix c K).raw c K |>.read w u).f ≐ f := by
  intro u
  change Γ ⊢[PRAAx] inst2 (sndT (fstT shared)) w u ≐ f
  have eq := shared_at (Γ := Γ) w M B H m z y v cfg k f level N x
  simpa only [inst2,subst_fstT,subst_sndT] using
    (congrSnd ((congrFst eq).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)

#print axioms stored_fields
#print axioms read_count

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
