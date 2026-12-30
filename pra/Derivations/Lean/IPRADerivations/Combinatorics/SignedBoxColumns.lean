import IPRADerivations.Combinatorics.SignedBoxGrid
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Two signed coefficient columns from one box slot

For each slot, store the two pairs of coefficient lists in the order
used for a quadratic polynomial A + B W. Both columns use the same
offset list. The component laws retain the actual stored representatives
even when different pairs of naturals denote the same integer. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.SignedBoxGrid

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (cell)
open FlagGridSplitting (lexIdx)
open SignedBoxShell (first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient data for slot `j`, without the generator and its bound. -/
def slotData (L m r w j : PTm n) :=
  let o := entry (offset L m r) j
  pairT (pairT (entry (block L m r w zero) j) o)
    (pairT (entry (block L m r w (L*m)) j) o)

ipra_subst slotData [subst_entry,subst_block,subst_offset]

/-- `false` selects the coefficient of 1, and `true` the coefficient of W. -/
def column (side : Bool) : ZB :=
  let p : PTm 2 := if side then sndT (var 1) else fstT (var 1)
  ⟨entry (fstT p) (var 0),entry (sndT p) (var 0)⟩

theorem column_entries (side : Bool) (A B C D i : PTm n) :
    let z := (column side).val i (pairT (pairT A B) (pairT C D))
    Γ ⊢[PRAAx] (z.pos ≐ entry (if side then C else A) i) ⋏
      (z.neg ≐ entry (if side then D else B) i) := by
  cases side <;> intro z <;> refine .andI ?_ ?_ <;>
    dsimp [z,column,ZB.val] <;> ipra_eval [subst_entry]

theorem column_parts (side : Bool) (L m r w j i : PTm n) :
    let z := (column side).val i (slotData L m r w j)
    Γ ⊢[PRAAx] (z.pos ≐ cell (block L m r w (if side then L*m else zero)) j i) ⋏
      (z.neg ≐ cell (offset L m r) j i) := by
  have h := column_entries (Γ := Γ) side (entry (block L m r w zero) j) (entry (offset L m r) j)
    (entry (block L m r w (L*m)) j) (entry (offset L m r) j) i
  cases side <;> exact h

theorem column_at (side : Bool) (L m r w j i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((column side).val i (slotData L m r w j))
      ⟨cell (block L m r w (if side then L*m else zero)) j i,cell (offset L m r) j i⟩ := by
  have h := column_parts (Γ := Γ) side L m r w j i
  exact ZT.eq_of_parts h.andE₁ h.andE₂

theorem column_digit (side : Bool) (L m r w j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq ((column side).val i (slotData L m r w j))
      ⟨first r w ((if side then L*m else zero) + lexIdx m j i),r⟩ :=
  ZT.eq_trans (column_at side L m r w j i)
    (ZT.eq_of_parts (block_at L m r w _ j i hj hi) (offset_at L m r j i hj hi))

#print axioms column_entries
#print axioms column_parts
#print axioms column_at
#print axioms column_digit

end LeanProofs.IPRA.Combinatorics.SignedBoxGrid
