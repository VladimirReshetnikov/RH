import IPRADerivations.Foundations.SignedSumLemmas

/-! # Exchanging bounded signed sums with separate parameter codes

Each outer term evaluates a sum in its own encoding. Use the column
encoding for the intermediate table so the entry comparison follows
the supplied order of the two bounded quantifiers. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnTable (b : ZB) : ZB3 :=
  let v : ZT 3 := b.val (var 0) (pairT (var 1) (var 2))
  ⟨v.pos,v.neg⟩

private theorem columnTable_at (b : ZB) (i j y : PTm n) :
    (columnTable b).val i j y = b.val i (pairT j y) := by
  change (b.val (var 0) (pairT (var 1) (var 2))).subst ![i,j,y] = _
  simp only [subst_val,subst_pairT]
  rfl

/-- Exchange a rectangular sum when the two encodings agree on its entries. -/
theorem sum_exchange (a b c d : ZB) (M N x y z w : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      ZT.eq (a.val (var 0) (Syn.shift x))
        (b.sum (Syn.shift N) (pairT (var 0) (Syn.shift y)))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (c.val (var 0) (Syn.shift z))
        (d.sum (Syn.shift M) (pairT (var 0) (Syn.shift w)))))
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        ZT.eq (b.val (var 0) (pairT (var 1) (Syn.shift (Syn.shift y))))
          (d.val (var 1) (pairT (var 0) (Syn.shift (Syn.shift w))))))) :
    Γ ⊢[PRAAx] ZT.eq (a.sum M x) (c.sum N z) := by
  apply ZT.derive
  refine Eq.trans ?_ ((ZB3.toZ_fubini (columnTable d) M N w).trans ?_)
  · refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
    rw [shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq rows.allImpOpen,ZT.toZ_eq (ZB3.rows_val _ _ _ _)]
    refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
    rw [shift_pairT,shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.rowBody_val _ _ _ _),columnTable_at]
    exact ZT.toZ_eq cells.allImpOpen.allImpOpen
  · refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
    rw [shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq cols.allImpOpen,ZT.toZ_eq (ZB3.cols_val _ _ _ _)]
    refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
    rw [shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),columnTable_at]

#print axioms sum_exchange

end LeanProofs.IPRA.ZB
