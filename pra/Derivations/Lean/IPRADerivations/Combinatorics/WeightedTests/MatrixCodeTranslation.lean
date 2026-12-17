import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTuple

/-! # Translate all matrix slots at once

Use one program for each direction. Both are total on tuple codes,
preserve the bound and take invertible tuples to invertible tuples. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d f a b v i j : PTm n}

def op (rev : Bool) (q d a b : PTm n) :=
  if rev then relative q d a b else mul q d a b

def slot (rev : Bool) : PTm 2 :=
  let q := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  op rev q d (get q d a (var 0)) (get q d b (var 0))

def translate (rev : Bool) (q d f a b : PTm n) :=
  packed (slot rev) f (pairT (pairT q d) (pairT a b)) (size q d)

ipra_subst translate [subst_packed,subst_size]

theorem slot_at (rev : Bool) (q d a b j : PTm n) :
    Γ ⊢[PRAAx] inst2 (slot rev) j (pairT (pairT q d) (pairT a b)) ≐
      op rev q d (get q d a j) (get q d b j) := by
  cases rev <;> simp only [slot,op,Bool.false_eq_true,if_false,if_true] <;>
    ipra_eval [subst_relative,subst_mul,subst_get]

private theorem slot_lt (rev : Bool) (d f a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 (slot rev) (var 0) (Syn.shift (pairT (pairT q d) (pairT a b)))) (Syn.shift (size q d))) := by
  ipra_enter [_hj] with [hq] using [subst_size]
  refine lt_congr (slot_at _ _ _ _ _ _).eqSymm (.eqRefl _) ?_
  cases rev <;> exact mul_lt _ _ _ hq

theorem translate_get (rev : Bool) (d a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] get q d (translate rev q d f a b) j ≐ op rev q d (get q d a j) (get q d b j) :=
  (packed_digit _ _ _ _ _ (slot_lt rev d f a b hq) hj).eqTrans (slot_at _ _ _ _ _ _)

theorem translate_valid (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] valid q d f a) (hb : Γ ⊢[PRAAx] valid q d f b) :
    Γ ⊢[PRAAx] valid q d f (translate rev q d f a b) := by
  have pos := le_trans Common.one_le_two hq
  refine .andI (packed_lt _ _ _ _ (slot_lt rev d f a b pos)) ?_
  ipra_enter [hj] with [ha,hb,hq,pos] using [subst_valid,subst_isUnit,subst_get,subst_translate]
  ipra_rw [translate_get rev _ _ _ pos hj] using [subst_isUnit]
  cases rev
  · exact mul_unit hq (get_unit ha hj) (get_unit hb hj)
  · exact relative_unit hq (get_unit ha hj) (get_unit hb hj)

theorem undo (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] valid q d f a) (hb : Γ ⊢[PRAAx] valid q d f b) :
    Γ ⊢[PRAAx] translate (!rev) q d f a (translate rev q d f a b) ≐ b := by
  have pos := le_trans Common.one_le_two hq
  have bound := translate_valid (!rev) hq ha (translate_valid rev hq ha hb)
  refine digit_ext (size_pos d pos) bound.andE₁ hb.andE₁ ?_
  ipra_enter [hj] with [ha,hb,hq,pos] using [subst_valid,subst_digit,subst_translate,subst_size]
  refine (translate_get (!rev) _ _ _ pos hj).eqTrans ?_
  have e := translate_get rev (d := Syn.shift d) (a := Syn.shift a) (b := Syn.shift b) pos hj
  have left := get_unit ha hj
  have right := (get_unit hb hj).andE₁
  cases rev
  · exact (mul_congr _ _ (.eqRefl _) e).eqTrans (relative_mul hq left right)
  · exact (mul_congr _ _ (.eqRefl _) e).eqTrans (mul_relative hq left right)

#print axioms translate_valid
#print axioms undo

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
