import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDiagonalCopies
import IPRADerivations.Core.InductTactics

/-! # Initial columns of a direct sum of copies

An initial segment of complete blocks has exactly the same column
words as the shorter direct sum. The additional high digits vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext coef_high_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b r i j : PTm n}

theorem copies_prefix_entry (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) (hi : Γ ⊢[PRAAx] lt i (d*b)) (hj : Γ ⊢[PRAAx] lt j (d*b)) :
    Γ ⊢[PRAAx] entry p (d*r) (copies p d r B) i j ≐ entry p (d*b) (copies p d b B) i j := by
  have a := Common.pos_of_one_le hd
  have u := block_index hd hi
  have v := block_index hd hj
  have x := (div_mod_at (x := i) a).andE₂
  have y := (div_mod_at (x := j) a).andE₂
  ipra_rw [pair_eta a i,pair_eta a j] using [subst_entry]
  exact (copies_entry _ hp hd (lt_of_lt_of_le u hb) (lt_of_lt_of_le v hb) x y).eqTrans
    (copies_entry _ hp hd u v x y).eqSymm

theorem copies_high (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) (hi : Γ ⊢[PRAAx] lt i (d*r)) (hj : Γ ⊢[PRAAx] lt j (d*b))
    (h : Γ ⊢[PRAAx] le (d*b) i) :
    Γ ⊢[PRAAx] entry p (d*r) (copies p d r B) i j ≐ zero := by
  have a := Common.pos_of_one_le hd
  have v := block_index hd hj
  have x := (div_mod_at (x := i) a).andE₂
  have y := (div_mod_at (x := j) a).andE₂
  have ne : Γ ⊢[PRAAx] neg (quo i d ≐ quo j d) := by
    refine .impI ?_
    have low : (quo i d ≐ quo j d) :: Γ ⊢[PRAAx] lt (quo i d) b :=
      lt_congr Prf.hyp0.eqSymm (.eqRefl _) v.wk
    exact lt_irrefl _ _ (lt_of_lt_of_le
      (lt_congr (pair_eta a.wk i).eqSymm (.eqRefl _) (block_lt low x.wk)) h.wk)
  ipra_rw [pair_eta a i,pair_eta a j] using [subst_entry]
  exact copies_other _ hp hd (block_index hd hi) (lt_of_lt_of_le v hb) ne x y

theorem copies_prefix_digit (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) (hi : Γ ⊢[PRAAx] lt i (d*r)) (hj : Γ ⊢[PRAAx] lt j (d*b)) :
    Γ ⊢[PRAAx] digit p (column p (d*r) (copies p d r B) j) i ≐
      digit p (column p (d*b) (copies p d b B) j) i := by
  refine (entry_digit _ _ hp hi).eqSymm.eqTrans ?_
  ipra_cases (lt_or_le i (d*b)) as [low,high] with [hp,hd,hb,hi,hj]
  · exact (copies_prefix_entry _ hp hd hb low hj).eqTrans (entry_digit _ _ hp low)
  exact (copies_high _ hp hd hb hi hj high).eqTrans (coef_high_zero hp (column_lt _ _ _ hp) high).eqSymm

theorem copies_prefix (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) (hj : Γ ⊢[PRAAx] lt j (d*b)) :
    Γ ⊢[PRAAx] column p (d*r) (copies p d r B) j ≐ column p (d*b) (copies p d b B) j := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d*r)) ⟶
      digit (Syn.shift p) (Syn.shift (column p (d*r) (copies p d r B) j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (column p (d*b) (copies p d b B) j)) (var 0)) := by
    ipra_enter [hi] with [hp,hd,hb,hj] using [subst_digit,subst_column,subst_copies]
    exact copies_prefix_digit _ hp hd hb hi hj
  refine word_ext hp (column_lt _ _ _ hp)
    (lt_of_lt_of_le (column_lt _ _ _ hp) (pw_le_pw_exp hp (mul_le_mul_left d hb))) ?_
  exact e.allOpen.wk.impE .hyp0

#print axioms copies_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
