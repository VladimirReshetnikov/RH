import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedExpansion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotColumnRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotDifference

/-! # Testing shifted trace expansions term by term

Suppose two shifted traces have the same common column. Their
remaining summands may be indexed differently. It suffices to
test each remaining summand in each slot, before taking the sum
or the difference of the two trace columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 28600

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total total_pos total_product subst_total)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalInnerInverse (eachInRows inRows_matSum_rect subst_inRows)
open RationalMatrixAlgebra (subst_matEq)
open RationalTensorPower (tensorSlot slotRows slotRows_at subst_slotRows subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2}
  {q p d f a b X Y C S k x t y m B M l : PTm n}

def eachSlotRows (F : PTm 2) (k x S l m f B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    slotRows (inst2 F (var 0) (Syn.shift x)) (Syn.shift S) (Syn.shift l) (Syn.shift m)
      (Syn.shift f) (Syn.shift B))

ipra_subst eachSlotRows [Syn.shift_subst,Syn.subst_shift,subst_slotRows,subst_inst2]

theorem eachSlotRows.atSlot {j : PTm n} (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] eachSlotRows F k x S l m f B) :
    let N := pw m f*B
    Γ ⊢[PRAAx] eachInRows F k x (tensorSlot S m f B j) N N l := by
  dsimp only [eachInRows]
  ipra_enter [hi] with [hj] using [subst_inRows,subst_inst2,subst_tensorSlot,subst_ap2]
  exact slotRows_at (h.allOpen.wk.impE hi) hj

theorem eachSlotRows.sum (hl : Γ ⊢[PRAAx] le l M) (hm : Γ ⊢[PRAAx] le (pw m f*B) M)
    (h : Γ ⊢[PRAAx] eachSlotRows F k x S l m f B) :
    Γ ⊢[PRAAx] slotRows (matSum F k x M) S l m f B := by
  unfold slotRows
  ipra_enter [hj] with [hl,hm,h] using [subst_inRows,subst_matSum,subst_eachSlotRows,
    subst_tensorSlot,subst_ap2]
  exact inRows_matSum_rect hl hm (eachSlotRows.atSlot hj h)

theorem shiftedExpansion.slots (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] shiftedExpansion F q p d f a X C k x)
    (h : Γ ⊢[PRAAx] eachSlotRows F k x S one (Tuple.total q d one) f (Tuple.total p d f)) :
    Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f (shiftedColumn q p d f a X) C one)
      S one (Tuple.total q d one) f (Tuple.total p d f) := by
  have size := (total_product d f hq hp).eqTrans (congrMul (Tuple.total_power d f hq) (.eqRefl _))
  have hm := le_congr size (.eqRefl _) (le_refl (total q p d f))
  refine slotRows_congr ?_ (eachSlotRows.sum (total_pos d f hq hp) hm h)
  ipra_rw [← size] using [subst_matEq]
  exact shiftedExpansion_rows hq hp e

theorem slotRows_common_column (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (left : Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f X C l)
      S l (Tuple.total q d one) f (Tuple.total p d f))
    (right : Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f Y C l)
      S l (Tuple.total q d one) f (Tuple.total p d f)) :
    Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f X Y l)
      S l (Tuple.total q d one) f (Tuple.total p d f) := by
  unfold slotRows
  ipra_enter [hj] with [hq,hp,left,right] using [subst_slotRows,subst_leftSlotRows,
    subst_inRows,subst_tensorSlot,Tuple.subst_total,subst_ap2]
  exact leftSlotRows_inRows hq hp (slotRows_at left hj) (slotRows_at right hj)

theorem slots_of_expansions (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] shiftedExpansion F q p d f a X C k x)
    (h : Γ ⊢[PRAAx] eachSlotRows F k x S one (Tuple.total q d one) f (Tuple.total p d f))
    (e' : Γ ⊢[PRAAx] shiftedExpansion G q p d f b Y C t y)
    (h' : Γ ⊢[PRAAx] eachSlotRows G t y S one (Tuple.total q d one) f (Tuple.total p d f)) :
    Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f (shiftedColumn q p d f a X) (shiftedColumn q p d f b Y) one)
      S one (Tuple.total q d one) f (Tuple.total p d f) :=
  slotRows_common_column hq hp (shiftedExpansion.slots hq hp e h) (shiftedExpansion.slots hq hp e' h')

#print axioms eachSlotRows.atSlot
#print axioms eachSlotRows.sum
#print axioms shiftedExpansion.slots
#print axioms slotRows_common_column
#print axioms slots_of_expansions

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
