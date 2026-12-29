import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSectionEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows

/-! # A local row criterion for a tensor slot

The inner inverse of S computes the same right projection on every
section. Inserting that inverse in the tensor product therefore gives
a single row factorization, even when S is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 23400

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra


open RationalInnerInverse (inRows subst_inRows rows_of_factor inverse subst_inverse)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D S l a m b r t f B j : PTm n}

def sectionRowsAt (S D l a m b r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    inRows (Syn.shift S) (slotSection (Syn.shift D) (Syn.shift l) (Syn.shift a) (Syn.shift m)
      (Syn.shift b) (Syn.shift r) (var 0)) (Syn.shift m) (Syn.shift m) (Syn.shift l))

def sectionRows (S D l a m b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶
    sectionRowsAt (Syn.shift S) (Syn.shift D) (Syn.shift l) (Syn.shift a) (Syn.shift m)
      (Syn.shift b) (var 0))

ipra_subst sectionRowsAt [Syn.shift_subst,Syn.subst_shift,subst_inRows,subst_slotSection]
ipra_subst sectionRows [Syn.shift_subst,Syn.subst_shift,subst_sectionRowsAt]

theorem sectionRows_at (h : Γ ⊢[PRAAx] sectionRows S D l a m b)
    (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] inRows S (slotSection D l a m b r t) m m l := by
  ipra_elim h at r with [hr] using [sectionRows,subst_sectionRowsAt]
    at t with [ht] using [sectionRowsAt,subst_inRows,subst_slotSection]

theorem slotSection_factor (h : Γ ⊢[PRAAx] inRows S (slotSection D l a m b r t) m m l) :
    let N := a*(m*b)
    let X := matMul D (slotBlock (inverse S m m) a m b) l N N
    Γ ⊢[PRAAx] matEq (slotSection D l a m b r t)
      (slotSection (matMul X (slotBlock S a m b) l N N) l a m b r t) l m := by
  intro N X
  exact ipra_chain matEq_trans with matEq_symm [h,
    ← matMul_congr_left S l m m (slotSection_mul D (inverse S m m) l a m b r t),
    ← slotSection_mul X S l a m b r t]

theorem slotBlock_rows_of_sections (h : Γ ⊢[PRAAx] sectionRows S D l a m b) :
    let N := a*(m*b)
    Γ ⊢[PRAAx] inRows (slotBlock S a m b) D N N l := by
  intro N
  let X := matMul D (slotBlock (inverse S m m) a m b) l N N
  apply rows_of_factor (X := X)
  apply matEq_of_slotSections
  unfold slotSectionEq slotSectionEqAt
  dsimp only [X,N]
  ipra_enter [hr,ht] with [h] using [subst_sectionRows,subst_matEq,subst_slotSection,
    subst_matMul,subst_slotBlock,subst_inverse,subst_ap2]
  exact slotSection_factor (sectionRows_at h hr ht)

theorem tensorSlot_rows_of_sections (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] sectionRows S D l (pw m j) m (pw m (monus f (succ j))*B)) :
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot S m f B j) D N N l := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_inRows]
  exact slotBlock_rows_of_sections h

#print axioms sectionRows_at
#print axioms slotSection_factor
#print axioms slotBlock_rows_of_sections
#print axioms tensorSlot_rows_of_sections

end LeanProofs.IPRA.Analysis.RationalTensorPower
