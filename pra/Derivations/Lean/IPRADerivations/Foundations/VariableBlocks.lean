import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.Search
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.SumTactics

/-! # Addresses in a sequence of blocks of variable length

A flat index belongs to the first block whose right endpoint exceeds
the index. Bounded search therefore skips empty blocks. Both the
number of blocks and their lengths are internal to the derivation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Foundations.VariableBlocks

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def start (len : PTm 2) (r x : PTm n) := ap2 (sumF len) r x
def index (len : PTm 2) (r j x : PTm n) := start len r x + j

def crossing (len : PTm 2) : PTm 2 :=
  monus (succ (fstT (var 1))) (start len (succ (var 0)) (sndT (var 1)))

def block (len : PTm 2) (K i x : PTm n) := Search.mu (crossing len) K (pairT i x)
def slot (len : PTm 2) (K i x : PTm n) := monus i (start len (block len K i x) x)

ipra_subst [start,index]
ipra_subst block [Search.mu,subst_ap2,subst_pairT]
ipra_subst slot

theorem start_mono (len : PTm 2) (r s x : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (start len r x) (start len s x) :=
  le_of_eq_add (SumTactics.sum_split_of_le len (x := x) h)

theorem index_lt_next (len : PTm 2) (r j x : PTm n) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] lt (index len r j x) (start len (succ r) x) :=
  lt_congr (.eqRefl _) (sum_succ' len r x).eqSymm (Order.add_lt_add_left (start len r x) hj)

theorem index_lt (len : PTm 2) (K r j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r K) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] lt (index len r j x) (start len K x) :=
  lt_of_lt_of_le (index_lt_next len r j x hj) (start_mono len (succ r) K x hr)

theorem crossing_at (len : PTm 2) (r i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossing len) r (pairT i x) ≐ monus (succ i) (start len (succ r) x) := by
  ipra_eval! [crossing,PTm.subst_monus,subst_start]

theorem block_index (len : PTm 2) (K r j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r K) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] block len K (index len r j x) x ≐ r := by
  let i := index len r j x
  have hit : Γ ⊢[PRAAx] inst2 (crossing len) r (pairT i x) ≐ zero :=
    (crossing_at len r i x).eqTrans (index_lt_next len r j x hj)
  have found := Search.search_found hit hr
  have upper : Γ ⊢[PRAAx] lt i (start len (succ (block len K i x)) x) :=
    (crossing_at len _ i x).eqSymm.eqTrans found.andE₂.andE₁
  refine .orE (lt_or_eq_of_le found.andE₂.andE₂) ?_ Prf.hyp0
  exact le_lt_absurd _
    (le_trans (start_mono len (succ (block len K i x)) r x Prf.hyp0) (le_add_right _ j)) upper.wk

theorem slot_index (len : PTm 2) (K r j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r K) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] slot len K (index len r j x) x ≐ j := by
  have e := congrAp2 (sumF len) (block_index len K r j x hr hj) (.eqRefl x)
  exact Common.monus_of_eq (congrAdd e.eqSymm (.eqRefl j))

#print axioms start_mono
#print axioms index_lt_next
#print axioms index_lt
#print axioms crossing_at
#print axioms block_index
#print axioms slot_index

end LeanProofs.IPRA.Foundations.VariableBlocks
