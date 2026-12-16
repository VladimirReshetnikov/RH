import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueContext

/-! # Use a residue label from each retained term inside the two row binders -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula onRows_square)
variable {L : Lift (q+1)} {s : PTm (q+1)} {Δ : List (Fm PTm (q+2))}

def scoreInput (C : FrameLattices) (D : Data q) (L : Lift (q+1)) (s : PTm (q+1))
    (J N x z b j f : PTm q) :=
  C.scoreData (overRow D) L s (Syn.shift J) (Syn.shift N) (pairT (var 0) (Syn.shift x))
    (Syn.shift z) (Syn.shift b) (Syn.shift j) (Syn.shift f)

theorem scoreInput_left
    (ok : Δ ⊢[PRAAx] Fm.shift (C.scoreInput D L s J N x z b j f)) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Δ ⊢[PRAAx] C.singleData (atScore (overPair D) (Syn.shift s)) (leftLift L) (up J) (up N)
      (pairT (var 1) (up x)) (up z) (up b) (up j) (up f) := by
  simp only [Fm.shift,scoreInput,subst_scoreData,subst_pairT] at ok
  exact ok

theorem scoreInput_right (e : Δ ⊢[PRAAx] Syn.shift s ≐ Syn.subst holdSecond s)
    (ok : Δ ⊢[PRAAx] (C.scoreInput D L s J N x z b j f).subst holdSecond) :
    let up := fun t : PTm q => Syn.shift (Syn.shift t)
    Δ ⊢[PRAAx] C.singleData (atScore (overPair D) (Syn.shift s)) (rightLift L) (up J) (up N)
      (pairT (var 0) (up x)) (up z) (up b) (up j) (up f) := by
  unfold scoreInput at ok
  rw [subst_scoreData,overRow_hold] at ok
  have changed := scoreData_change e.eqSymm ok
  simp only [subst_pairT,holdSecond,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] at changed
  exact changed

#print axioms scoreInput_left
#print axioms scoreInput_right

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
