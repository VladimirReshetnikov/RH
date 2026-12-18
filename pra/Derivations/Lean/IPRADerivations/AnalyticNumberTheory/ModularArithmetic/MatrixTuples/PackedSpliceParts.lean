import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergCompanion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalByRows

/-! # The final square block of a matrix with prescribed initial rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d t i j A B C : PTm n}

def finalBlock (p N d t A : PTm n) := lowerPart p d t t (quo A (size p N d))

ipra_subst finalBlock [subst_lowerPart,subst_size]

theorem finalBlock_lt (N d t A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (finalBlock p N d t A) (size p t t) := lowerPart_lt _ _ _ _ hp

theorem finalBlock_at (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p t (finalBlock p N d t A) i j ≐ entry p N A (d+i) (d+j) := by
  have e := horizontal_parts hp hn ha
  refine (lowerPart_at hp hn e.andE₂.andE₁ hi hj).eqTrans
    ((horizontal_right _ _ hp e.andE₁ (bottom_index hn hi)).eqSymm.eqTrans ?_)
  ipra_rw [e.andE₂.andE₂] using [subst_entry]

theorem finalBlock_splice (C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hb : Γ ⊢[PRAAx] lt B (size p t t)) :
    Γ ⊢[PRAAx] finalBlock p N d t (splice p N d t C B) ≐ B := by
  refine ext hp (finalBlock_lt _ _ _ _ hp) hb ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hn] using [subst_entry,subst_finalBlock,subst_splice]
  exact (finalBlock_at hp hn (splice_lt _ _ hp hn) hi hj).eqTrans (splice_right _ _ hp hn hi hj)

theorem splice_final_companion (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] sameHead p N A (splice p N d t C B)) (b : Γ ⊢[PRAAx] companion p t B) :
    Γ ⊢[PRAAx] companion p t (finalBlock p N d t A) := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,hn,ha,h,b] using
    [subst_entry,subst_size,subst_finalBlock,subst_sameHead,subst_splice,subst_companion]
  have a := le_of_lt hi
  have k := bottom_index hn a
  have w := lt_congr (add_succ _ _) (.eqRefl _) (bottom_index hn hi)
  exact (finalBlock_at hp hn ha a hj).eqTrans
    ((same_row_entry hp k k (bottom_index hn hj) (sameHead_at h w)).eqTrans
      ((splice_right _ _ hp hn a hj).eqTrans (companion_at b hi hj)))

theorem splice_upperPart (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (ht : Γ ⊢[PRAAx] le one t) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] sameHead p N A (splice p N d t C B)) :
    Γ ⊢[PRAAx] upperPart p d t t (quo A (size p N d)) ≐ junction p d t := by
  refine upperPart_eq hp hn (horizontal_parts hp hn ha).andE₂.andE₁ (pack_lt _ _ _ _ hp) ?_
  unfold matchesRows matchesRow
  ipra_enter [hi,hj] with [hp,hn,ht,ha,h] using
    [subst_entry,subst_size,subst_junction,subst_sameHead,subst_splice]
  ipra_rw [zero_add] using [subst_entry]
  have k := top_index hn hi
  have e := horizontal_parts hp hn ha
  have w := lt_of_le_of_lt hi (lt_congr (IPRA.add_zero _) (.eqRefl _) (bottom_index hn ht))
  refine (horizontal_right _ _ hp e.andE₁ k).eqSymm.eqTrans ?_
  ipra_rw [e.andE₂.andE₂] using [subst_entry]
  exact (same_row_entry hp k k (bottom_index hn hj) (sameHead_at h w)).eqTrans
    ((horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) k).eqTrans (vertical_top _ _ hp hn hi hj))

#print axioms splice_upperPart
#print axioms splice_final_companion

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
