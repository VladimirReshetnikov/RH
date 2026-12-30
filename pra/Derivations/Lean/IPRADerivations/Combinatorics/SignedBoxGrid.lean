import IPRADerivations.Combinatorics.SignedBoxShell
import IPRADerivations.Combinatorics.FlagGridSplitting
import IPRADerivations.Foundations.Table

/-! # Signed box coordinates as two rectangular tables

Each block is read in row-major order. Both tables share a constant
offset. Division by the row width locates the cell attaining the
radius in a word selected by the shell enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxGrid

open_ipra

open LeanProofs.IPRA.Foundations.Table (table subst_table cell subst_cell table_lookup)
open LeanProofs.IPRA.Common (ad)
open FlagGridSplitting (lexIdx subst_lexIdx)
open SignedBoxShell (first subst_first first_le size word witness witness_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  let p := fstT (var 2)
  let q := sndT (var 2)
  first (fstT p) (sndT p) (sndT q + lexIdx (fstT q) (var 0) (var 1))

def block (L m r w s : PTm n) := table body L m (pairT (pairT r w) (pairT m s))
def offset (L m r : PTm n) := table (var 2) L m r
def magnitude (L m r w s j i : PTm n) :=
  ad (cell (block L m r w s) j i) (cell (offset L m r) j i)

ipra_subst block [subst_table]
ipra_subst offset [subst_table]
ipra_subst magnitude [subst_cell,subst_block,subst_offset,ad]

theorem block_at (L m r w s j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (block L m r w s) j i ≐ first r w (s + lexIdx m j i) := by
  refine (table_lookup body L m (pairT (pairT r w) (pairT m s)) j i hj hi).eqTrans ?_
  ipra_eval [body,subst_first,subst_lexIdx]

theorem offset_at (L m r j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (offset L m r) j i ≐ r := by
  simpa only [offset,Syn.subst_var,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] using
    (table_lookup (var 2) L m r j i hj hi)

theorem magnitude_at (L m r w s j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] magnitude L m r w s j i ≐ ad (first r w (s + lexIdx m j i)) r :=
  Foundations.NaturalDistance.absd_congr (block_at L m r w s j i hj hi) (offset_at L m r j i hj hi)

theorem bounded (L m r w s j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (magnitude L m r w s j i) r :=
  le_congr (magnitude_at L m r w s j i hj hi).eqSymm (.eqRefl _) (first_le _ _ _)

theorem locate (L m r w k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] lt k (L*m)) (hit : Γ ⊢[PRAAx] SignedBoxShell.boundary (L*m) r w k) :
    Γ ⊢[PRAAx] lt (quo k m) L ⋏ lt (rem k m) m ⋏
      ((magnitude L m r w zero (quo k m) (rem k m) ≐ r) ⋎
       (magnitude L m r w (L*m) (quo k m) (rem k m) ≐ r)) := by
  have pos := Common.pos_of_one_le hm
  have hj := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl k) (mul_comm L m) hk)
  have h := div_mod_at (x := k) pos
  have addr : Γ ⊢[PRAAx] lexIdx m (quo k m) (rem k m) ≐ k :=
    (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans h.andE₁.eqSymm
  refine .andI hj (.andI h.andE₂ ?_)
  ipra_rw [magnitude_at L m r w zero _ _ hj h.andE₂,
    magnitude_at L m r w (L*m) _ _ hj h.andE₂,addr,zero_add k] using [subst_magnitude,ad,subst_first]
  exact hit

theorem selected (E : PTm 3) (L m r p t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] lt t (size E (L*m) r p)) :
    let w := word E (L*m) r p t
    let k := witness (L*m) r w
    Γ ⊢[PRAAx] lt (quo k m) L ⋏ lt (rem k m) m ⋏
      ((magnitude L m r w zero (quo k m) (rem k m) ≐ r) ⋎
       (magnitude L m r w (L*m) (quo k m) (rem k m) ≐ r)) :=
  locate L m r _ _ hm (witness_spec ht).andE₁ (witness_spec ht).andE₂

#print axioms block_at
#print axioms offset_at
#print axioms magnitude_at
#print axioms bounded
#print axioms locate
#print axioms selected

end LeanProofs.IPRA.Combinatorics.SignedBoxGrid
