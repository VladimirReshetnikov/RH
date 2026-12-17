import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePair

/-! # One translation index for both moduli

The quotient and remainder recover the corresponding translations
independently. Their two inverse laws combine on the very same code. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open Tuple (limit limit_pos subst_limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j : PTm n}

def translate (rev : Bool) (q p d f a b : PTm n) :=
  join p d f (Tuple.translate rev q d f (left p d f a) (left p d f b))
    (Tuple.translate rev p d f (right p d f a) (right p d f b))

ipra_subst translate [subst_join,Tuple.subst_translate,subst_left,subst_right]

theorem translate_valid (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) (hb : Γ ⊢[PRAAx] valid q p d f b) :
    Γ ⊢[PRAAx] valid q p d f (translate rev q p d f a b) :=
  join_valid (le_trans Common.one_le_two hp)
    (Tuple.translate_valid rev hq ha.andE₁ hb.andE₁)
    (Tuple.translate_valid rev hp ha.andE₂ hb.andE₂)

theorem translate_read (rev : Bool) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) (hb : Γ ⊢[PRAAx] valid q p d f b) :
    let v := translate rev q p d f a b
    Γ ⊢[PRAAx] (left p d f v ≐ Tuple.translate rev q d f (left p d f a) (left p d f b)) ⋏
      (right p d f v ≐ Tuple.translate rev p d f (right p d f a) (right p d f b)) :=
  read_join _ (le_trans Common.one_le_two hp) (Tuple.translate_valid rev hp ha.andE₂ hb.andE₂).andE₁

private theorem replace_second (rev : Bool) (q d f a : PTm n) {x y : PTm n}
    (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] Tuple.translate rev q d f a x ≐ Tuple.translate rev q d f a y := by
  ipra_rw [e] using [Tuple.subst_translate]

theorem undo (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) (hb : Γ ⊢[PRAAx] valid q p d f b) :
    Γ ⊢[PRAAx] translate (!rev) q p d f a (translate rev q p d f a b) ≐ b := by
  have read := translate_read rev hp ha hb
  have l := (replace_second (!rev) q d f (left p d f a) read.andE₁).eqTrans
    (Tuple.undo rev hq ha.andE₁ hb.andE₁)
  have r := (replace_second (!rev) p d f (right p d f a) read.andE₂).eqTrans
    (Tuple.undo rev hp ha.andE₂ hb.andE₂)
  exact (congrAdd (congrMul l (.eqRefl _)) r).eqTrans
    (join_read d f b (le_trans Common.one_le_two hp))

theorem relative_both (v : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) (hb : Γ ⊢[PRAAx] valid q p d f b)
    (hj : Γ ⊢[PRAAx] lt j f) :
    let c := translate true q p d f a b
    let l := fun x => Tuple.get q d (left p d f x) j
    let r := fun x => Tuple.get p d (right p d f x) j
    Γ ⊢[PRAAx] (act q d (l a) (act q d (l c) v) ≐ act q d (l b) v) ⋏
      (act p d (r a) (act p d (r c) v) ≐ act p d (r b) v) := by
  intro c l r
  have read := translate_read true hp ha hb
  have lrow : Γ ⊢[PRAAx] l c ≐ relative q d (l a) (l b) :=
    (Tuple.get_congr q d j read.andE₁).eqTrans
      (Tuple.translate_get true _ _ _ (le_trans Common.one_le_two hq) hj)
  have rrow : Γ ⊢[PRAAx] r c ≐ relative p d (r a) (r b) :=
    (Tuple.get_congr p d j read.andE₂).eqTrans
      (Tuple.translate_get true _ _ _ (le_trans Common.one_le_two hp) hj)
  refine .andI ?_ ?_
  · ipra_rw [lrow] using [subst_act]
    exact relative_act _ hq (Tuple.get_unit ha.andE₁ hj) (Tuple.get_unit hb.andE₁ hj).andE₁
  · ipra_rw [rrow] using [subst_act]
    exact relative_act _ hp (Tuple.get_unit ha.andE₂ hj) (Tuple.get_unit hb.andE₂ hj).andE₁

#print axioms translate_valid
#print axioms undo
#print axioms relative_both

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
