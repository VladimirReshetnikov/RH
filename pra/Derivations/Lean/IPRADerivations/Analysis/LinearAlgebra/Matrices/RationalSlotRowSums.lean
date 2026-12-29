import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowWitness
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Sums of rows supported on a tensor slot

A row factorization at one position lifts to the whole tensor.
Each summand may use a different factorization through the same
one-position matrix. The remaining coordinates are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalGreedySubspaceSelection (matSum)
open RationalInnerInverse (inRows subst_inRows rows_of_factor inRows_trans eachInRows
  inRows_of_matEq inRows_matSum_rect)
open RationalMatrixAlgebra (matEq matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S A D B m f j l k x y : PTm n} {F G : PTm 2}

theorem tensorSlot_rows (B : PTm n) (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] inRows S A m m m) :
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot S m f B j) (tensorSlot A m f B j) N N N := by
  unfold inRows at h
  exact rows_of_factor (matEq_symm (tensorSlot_mul B hj (matEq_symm h)))

def slotPieces (F G : PTm 2) (S m f B j l k x y : PTm n) :=
  let N := pw (Syn.shift m) (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let A := inst2 G (var 0) (Syn.shift y)
    inRows (Syn.shift S) A (Syn.shift m) (Syn.shift m) (Syn.shift m) ⋏
    inRows (tensorSlot A (Syn.shift m) (Syn.shift f) (Syn.shift B) (Syn.shift j))
      (inst2 F (var 0) (Syn.shift x)) N N (Syn.shift l))

ipra_subst slotPieces [Syn.subst_shift,Syn.shift_subst,subst_inRows,subst_tensorSlot,subst_inst2,subst_ap2]

theorem slot_of_pieces (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] slotPieces F G S m f B j l k x y) :
    let N := pw m f*B
    Γ ⊢[PRAAx] eachInRows F k x (tensorSlot S m f B j) N N l := by
  dsimp only [eachInRows]
  ipra_enter [hi] with [hj] using [subst_inRows,subst_inst2,subst_tensorSlot,subst_ap2]
  ipra_scope i sh Δ shifting [B]
  have e := h.allOpen.wk.impE hi
  exact inRows_trans (tensorSlot_rows B' hj e.andE₁) e.andE₂

theorem slot_of_sum (hj : Γ ⊢[PRAAx] lt j f) (hl : Γ ⊢[PRAAx] le l (pw m f*B))
    (h : Γ ⊢[PRAAx] slotPieces F G S m f B j l k x y)
    (e : Γ ⊢[PRAAx] matEq D (matSum F k x (pw m f*B)) l (pw m f*B)) :
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot S m f B j) D N N l :=
  inRows_of_matEq e (inRows_matSum_rect hl (le_refl _) (slot_of_pieces hj h))

#print axioms tensorSlot_rows
#print axioms slot_of_pieces
#print axioms slot_of_sum

end LeanProofs.IPRA.Analysis.RationalTensorPower
