import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleLift

/-! # Use the same frame data under each of the two term binders -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (holdSecond onRows onRows_compare)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)

def overRow (D : Data q) := D.reindex (fun i => var i.succ)
def overPair (D : Data q) := overRow (overRow D)

private theorem overRow_hold (D : Data q) :
    (overRow D).reindex holdSecond = overPair D := by
  simp only [overPair,overRow,Data.reindex,Syn.subst_subst,Syn.subst_var]
  rfl

def rowInput (C : FrameLattices) (D : Data q) (L : Lift (q+1)) (J N x z b j f : PTm q) :=
  C.singleData (overRow D) L (Syn.shift J) (Syn.shift N) (pairT (var 0) (Syn.shift x))
    (Syn.shift z) (Syn.shift b) (Syn.shift j) (Syn.shift f)

variable {L : Lift (q+1)} {Δ : List (Fm PTm (q+2))}

theorem rowInput_left
    (ok : Δ ⊢[PRAAx] Fm.shift (C.rowInput D L J N x z b j f)) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Δ ⊢[PRAAx] C.singleData (overPair D) (leftLift L) (up J) (up N)
      (pairT (var 1) (up x)) (up z) (up b) (up j) (up f) := by
  simp only [Fm.shift,rowInput,subst_singleData,subst_pairT] at ok
  exact ok

theorem rowInput_right
    (ok : Δ ⊢[PRAAx] (C.rowInput D L J N x z b j f).subst holdSecond) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Δ ⊢[PRAAx] C.singleData (overPair D) (rightLift L) (up J) (up N)
      (pairT (var 0) (up x)) (up z) (up b) (up j) (up f) := by
  unfold rowInput at ok
  rw [subst_singleData,overRow_hold] at ok
  simp only [subst_pairT,holdSecond,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] at ok
  exact ok

#print axioms rowInput_left
#print axioms rowInput_right

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
