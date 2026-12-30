import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.VariableBlocks

/-! # Decodable addresses for an unbounded sequence of variable blocks

Keep the first K blocks consecutive. Later blocks use a pair above
the finite prefix, so reading any address only searches the first K
blocks. Empty blocks are allowed, even arbitrarily long runs of them. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Foundations.VariableBlockTags

open_ipra
open IntervalBranch (below subst_below)
open VariableBlocks (start index crossing block slot crossing_at index_lt block_index slot_index
  subst_start subst_index subst_block subst_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tag (len : PTm 2) (K r j x : PTm n) :=
  below r K (index len r j x) (start len K x + pairT r j)

def read (len : PTm 2) (K i x : PTm n) :=
  below i (start len K x) (pairT (block len K i x) (slot len K i x)) (monus i (start len K x))

ipra_subst tag [subst_below,subst_index,subst_start]
ipra_subst read [subst_below,subst_start,subst_block,subst_slot]

theorem tag_head (len : PTm 2) (K r j x : PTm n) (hr : Γ ⊢[PRAAx] lt r K) :
    Γ ⊢[PRAAx] tag len K r j x ≐ index len r j x :=
  IntervalBranch.of_lt _ _ hr

theorem tag_tail (len : PTm 2) (K r j x : PTm n) (hr : Γ ⊢[PRAAx] le K r) :
    Γ ⊢[PRAAx] tag len K r j x ≐ start len K x + pairT r j :=
  IntervalBranch.of_le _ _ hr

theorem read_head (len : PTm 2) (K i x : PTm n) (hi : Γ ⊢[PRAAx] lt i (start len K x)) :
    Γ ⊢[PRAAx] read len K i x ≐ pairT (block len K i x) (slot len K i x) :=
  IntervalBranch.of_lt _ _ hi

theorem read_tail (len : PTm 2) (K i x : PTm n) (hi : Γ ⊢[PRAAx] le (start len K x) i) :
    Γ ⊢[PRAAx] read len K i x ≐ monus i (start len K x) :=
  IntervalBranch.of_le _ _ hi

theorem read_tag (len : PTm 2) (K r j x : PTm n) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] read len K (tag len K r j x) x ≐ pairT r j := by
  ipra_cases (lt_or_le r K) as [early,late] with [hj]
  · ipra_rw [tag_head len K r j x early] using [subst_read]
    exact (read_head len K _ x (index_lt len K r j x early hj)).eqTrans
      (congrPairT (block_index len K r j x early hj) (slot_index len K r j x early hj))
  · ipra_rw [tag_tail len K r j x late] using [subst_read]
    exact (read_tail len K _ x (le_add_right _ _)).eqTrans (Common.monus_of_eq (.eqRefl _))

/-- Search minimality bounds the left endpoint even when the search fails. -/
theorem start_block_le (len : PTm 2) (K i x : PTm n) :
    Γ ⊢[PRAAx] le (start len (block len K i x) x) i := by
  let b := block len K i x
  ipra_cases (zero_or_succ b) as [hz,hs]
  · have z := (congrAp2 (sumF len) hz (.eqRefl x)).eqTrans (sum_zero len x)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le i)
  · ipra_cases (lt_or_le i (start len b x)) as [bad,good] with [hs]
    · have earlier := Search.search_minimal (f := crossing len) (N := K) (x := pairT i x)
        (Common.pred_lt hs)
      have hit := lt_congr (.eqRefl _) (congrAp2 (sumF len) hs (.eqRefl x)) bad
      exact .botE _ (earlier.impE ((crossing_at len (pred b) i x).eqTrans hit))
    · exact good

/-- Every address below the cutoff belongs to a genuine entry. -/
theorem prefix_entry (len : PTm 2) (K i x : PTm n) (hi : Γ ⊢[PRAAx] lt i (start len K x)) :
    Γ ⊢[PRAAx] lt (block len K i x) K ⋏ lt (slot len K i x) (inst2 len (block len K i x) x) ⋏
      (index len (block len K i x) (slot len K i x) x ≐ i) := by
  let b := block len K i x
  have spec := Search.search_spec (Γ := Γ) (f := crossing len) K zero (pairT i x)
  have low := start_block_le (Γ := Γ) len K i x
  have hb : Γ ⊢[PRAAx] lt b K := by
    refine .orE (lt_or_eq_of_le spec.andE₁) Prf.hyp0 ?_
    exact le_lt_absurd _ (le_congr (congrAp2 (sumF len) Prf.hyp0 (.eqRefl x)) (.eqRefl _) low.wk) hi.wk
  have high : Γ ⊢[PRAAx] lt i (start len (succ b) x) :=
    (crossing_at len b i x).eqSymm.eqTrans (spec.andE₂.andE₁.impE hb)
  exact .andI hb (.andI
    (Order.monus_lt_of_le_of_lt_add low (lt_congr (.eqRefl _) (sum_succ' len b x) high))
    (eq_add_of_le low).eqSymm)

#print axioms tag_head
#print axioms tag_tail
#print axioms read_head
#print axioms read_tail
#print axioms read_tag
#print axioms start_block_le
#print axioms prefix_entry

end LeanProofs.IPRA.Foundations.VariableBlockTags
