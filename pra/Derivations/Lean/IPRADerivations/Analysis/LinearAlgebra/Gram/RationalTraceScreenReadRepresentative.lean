import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRepresentatives

/-! # Read the output representative at the shared dimensions -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row out)
open MomentParameters (readField readField_at rowValues shared shared_at)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_representative (K L R : PTm 2) (b : EntryCongruence 2)
    (w M B H m z g t f y v cfg k q p N E a C x : PTm n) :
    let s := source N m g t f E C y
    let u := params M B H m z g t f y v cfg k (q*p) N E a C x
    let i := inst2 (out K) w u
    let read := fun P => inst2 (readField K (row K) P) w u
    (Γ ⊢[PRAAx] coverage L R b s g t f N q p i) →
    (Γ ⊢[PRAAx] (inst2 (fstT (sndT shared)) w u ≐ q*p) ⋏
      coverage L R b s (read base) (read blocks) (inst2 (sndT (fstT shared)) w u)
        (inst2 (sndT (sndT shared)) w u) q p i) := by
  intro s u i read rep
  let more := storeOrder E a C x
  let tail := pairT cfg (rowValues k f (q*p) N more)
  have ref := fun P => readField_at (Γ := Γ) K (row K) P w M B H m z s v tail
  have hg : Γ ⊢[PRAAx] read base ≐ g := (ref base).eqTrans (base_at _ _ _ _ _ _ _ _)
  have ht : Γ ⊢[PRAAx] read blocks ≐ t := (ref blocks).eqTrans (blocks_at _ _ _ _ _ _ _ _)
  have e := shared_at (Γ := Γ) w M B H m z s v cfg k f (q*p) N more
  change Γ ⊢[PRAAx] inst2 shared w u ≐ pairT (pairT k f) (pairT (q*p) N) at e
  have hf : Γ ⊢[PRAAx] inst2 (sndT (fstT shared)) w u ≐ f := by
    simpa only [inst2,subst_fstT,subst_sndT] using
      (congrSnd ((congrFst e).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)
  have hn : Γ ⊢[PRAAx] inst2 (sndT (sndT shared)) w u ≐ N := by
    simpa only [inst2,subst_sndT] using
      (congrSnd ((congrSnd e).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  have hm : Γ ⊢[PRAAx] inst2 (fstT (sndT shared)) w u ≐ (q*p) := by
    simpa only [inst2,subst_fstT,subst_sndT] using
      (congrFst ((congrSnd e).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  refine .andI hm ?_
  ipra_rw [hg,ht,hf,hn] using [subst_coverage]
  exact rep

#print axioms read_representative

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
