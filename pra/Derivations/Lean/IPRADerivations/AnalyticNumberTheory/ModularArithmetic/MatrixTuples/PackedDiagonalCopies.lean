import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowBlocks

/-! # A direct sum of copies of a square matrix -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd rem_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r l s i j : PTm n}

private def copyBody : PTm 3 :=
  let d := fstT (sndT (var 2))
  eqb (quo (var 1) d) (quo (var 0) d) *
    entry (fstT (var 2)) d (sndT (sndT (var 2))) (rem (var 1) d) (rem (var 0) d)

def copies (p d r B : PTm n) := pack copyBody p (d*r) (d*r) (pairT p (pairT d B))

ipra_subst copies [subst_pack]

theorem copies_lt (d r B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (copies p d r B) (size p (d*r) (d*r)) := pack_lt _ _ _ _ hp

theorem copies_entry (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) (hs : Γ ⊢[PRAAx] lt s r)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*r) (copies p d r B) (l*d+i) (s*d+j) ≐
      rem (eqb l s * entry p d B i j) p := by
  have e : Γ ⊢[PRAAx] inst3 copyBody (s*d+j) (l*d+i) (pairT p (pairT d B)) ≐
      eqb (quo (l*d+i) d) (quo (s*d+j) d) * entry p d B (rem (l*d+i) d) (rem (s*d+j) d) := by
    ipra_eval [copyBody,subst_entry,rem,quo]
  have a := Common.pos_of_one_le hd
  refine (pack_at _ _ hp (block_lt hl hi) (block_lt hs hj)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans ?_)
  ipra_rw [pair_fst a hi,pair_fst a hj,pair_snd a hi,pair_snd a hj] using [subst_entry]

theorem copies_same (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*r) (copies p d r B) (l*d+i) (l*d+j) ≐ entry p d B i j :=
  (copies_entry B hp hd hl hl hi hj).eqTrans
    ((congrAp2 remF ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)))

theorem copies_other (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) (hs : Γ ⊢[PRAAx] lt s r) (h : Γ ⊢[PRAAx] neg (l ≐ s))
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*r) (copies p d r B) (l*d+i) (s*d+j) ≐ zero :=
  (copies_entry B hp hd hl hs hi hj).eqTrans
    ((congrAp2 remF (mul_eq_zero_of_left (eqb_of_ne h)) (.eqRefl _)).eqTrans (rem_zero_left hp))

theorem rowBlock_mul_right (d m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] rowBlock p d r k (mul p (d*r) m k A B) l ≐ mul p d m k (rowBlock p d r m A l) B := by
  refine ext_rows hp (rowBlock_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,hl] using [subst_row,subst_rowBlock,subst_mul]
  exact (rowBlock_at _ _ _ _ hp hi).eqTrans ((row_mul _ _ _ _ hp (block_lt hl hi)).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (rowBlock_at _ _ _ _ hp hi).eqSymm).eqTrans
      (row_mul _ _ _ _ hp hi).eqSymm))

#print axioms copies_same
#print axioms copies_other
#print axioms rowBlock_mul_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
