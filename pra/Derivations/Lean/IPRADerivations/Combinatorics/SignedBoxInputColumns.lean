import IPRADerivations.Combinatorics.SignedBoxAddresses
import IPRADerivations.Combinatorics.SignedBoxColumns
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Recovering both original columns in every slot

Read the unencoded vector at the same row-major indices as the
sampler. The two pairs of natural parts may differ from those
stored in the word. They define equal signed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxGrid

open_ipra


open FlagGridSplitting (lexIdx subst_lexIdx lexIdx_lt_bound)
open SignedBoxShell (represents subst_represents represents_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readArgs (L m x j : PTm n) := pairT (pairT L m) (pairT x j)

ipra_subst readArgs

def readColumn (f : ZB) (side : Bool) : ZB :=
  let u : PTm 2 := fstT (var 1)
  let v : PTm 2 := sndT (var 1)
  let d := if side then fstT u * sndT u else zero
  let z := f.val (d + lexIdx (sndT u) (sndT v) (var 0)) (fstT v)
  ⟨z.pos,z.neg⟩

theorem readColumn_at (f : ZB) (side : Bool) (L m x j i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((readColumn f side).val i (readArgs L m x j))
      (f.val ((if side then L*m else zero) + lexIdx m j i) x) := by
  cases side <;> apply ZT.eq_of_parts <;>
    dsimp [readColumn,readArgs,ZB.val] <;> ipra_eval! [subst_inst2,subst_lexIdx]

theorem entry_lt (side : Bool) (L m j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt ((if side then L*m else zero) + lexIdx m j i) (two*(L*m)) := by
  have h := lexIdx_lt_bound hj hi
  cases side
  · exact lt_congr (zero_add _).eqSymm (by ipra_ring) (Order.lt_add_right (L*m) h)
  · exact lt_congr (.eqRefl _) (by ipra_ring) (Order.add_lt_add_left (L*m) h)

theorem recoverColumn (f : ZB) (side : Bool) (L m x s w j : PTm n)
    (h : Γ ⊢[PRAAx] represents f (L*m) x s w) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] ZB.sameOn (column side) (readColumn f side) m (slotData L m s w j)
      (readArgs L m x j) := by
  unfold ZB.sameOn
  ipra_enter [hi] with [h,hj] using [subst_slotData,subst_readArgs,subst_represents]
  exact ZT.eq_trans (column_digit side _ _ _ _ _ _ hj hi)
    (ZT.eq_trans (represents_at h (entry_lt side _ _ _ _ hj hi))
      (ZT.eq_symm (readColumn_at f side _ _ _ _ _)))

#print axioms readColumn_at
#print axioms entry_lt
#print axioms recoverColumn

end LeanProofs.IPRA.Combinatorics.SignedBoxGrid
