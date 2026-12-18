import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowBlocks

/-! # Stacking a sequence of rectangular matrices by rows -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r k l z i : PTm n} {f : PTm 2}

private def stackRow (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let d := fstT (sndT a)
  row (fstT a) d (sndT (sndT a)) (inst2 f (quo (var 0) d) (sndT (var 1))) (rem (var 0) d)

def stack (f : PTm 2) (p d r k z : PTm n) :=
  fromRows (stackRow f) p (d*r) k (pairT (pairT p (pairT d k)) z)

ipra_subst stack [subst_fromRows]

theorem stack_lt (f : PTm 2) (d r k z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (stack f p d r k z) (size p (d*r) k) := fromRows_lt _ _ _ _ hp

private theorem stackRow_at (f : PTm 2) (p k z l : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst2 (stackRow f) (l*d+i) (pairT (pairT p (pairT d k)) z) ≐
      row p d k (inst2 f l z) i := by
  change Γ ⊢[PRAAx] Syn.subst ![l*d+i,pairT (pairT p (pairT d k)) z] (stackRow f) ≐ _
  simp only [stackRow,subst_row,subst_inst2,subst_fstT,subst_sndT,rem,quo,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := Common.pos_of_one_le hd
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,pair_fst h hi,pair_snd h hi]
    using [subst_row,subst_inst2]

theorem stack_row (f : PTm 2) (k z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hl : Γ ⊢[PRAAx] lt l r) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p (d*r) k (stack f p d r k z) (l*d+i) ≐ row p d k (inst2 f l z) i := by
  have e := stackRow_at (Γ := Γ) f p k z l hd hi
  exact (fromRows_at _ hp (block_lt hl hi) (lt_congr e.eqSymm (.eqRefl _) (row_lt _ _ _ _ hp))).eqTrans e

theorem rowBlock_stack (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) (h : Γ ⊢[PRAAx] lt (inst2 f l z) (size p d k)) :
    Γ ⊢[PRAAx] rowBlock p d r k (stack f p d r k z) l ≐ inst2 f l z := by
  refine ext_rows hp (rowBlock_lt _ _ _ _ _ hp) h ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,hd,hl] using [subst_row,subst_rowBlock,subst_stack,subst_inst2]
  exact (rowBlock_at _ _ _ _ hp hi).eqTrans (stack_row _ _ _ hp hd hl hi)

#print axioms rowBlock_stack

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
