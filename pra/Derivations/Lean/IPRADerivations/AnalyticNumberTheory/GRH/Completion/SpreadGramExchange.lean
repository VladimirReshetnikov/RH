import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramEntries

/-! The sum of squared magnitudes of all entries of `X X*` equals
that of `X* X` for rectangular matrices of Gaussian integers. Both
dimensions are object terms. Expand the Gram entries and exchange
the two flattened pairs of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramExchange

open_ipra
open FiniteGramEnergy (gram entry energy energy_eq_gram)
open SpreadGramEntries (Coordinates channel rectangle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (A : Coordinates) (dual : Bool) (L N x : PTm n) : PTm n :=
  energy (channel A dual false) N (L*L) (pairT L x) +
  energy (channel A dual true) N (L*L) (pairT L x)

def row (f : ZB3) : ZB := ⟨rowB f.pos,rowB f.neg⟩
def col (f : ZB3) : ZB := ⟨colB f.pos,colB f.neg⟩

theorem row_entry (f : ZB3) (i j x : PTm n) :
    ZT.toZ Γ ((row f).val j (pairT i x)) = ZT.toZ Γ (entry f i j x) := by
  simp only [ZB.toZ_val,row,inst2_rowB]
  exact congrArg₂ (· - ·)
    (natEq (congrInst3 f.pos (fst_pair _ _) (.eqRefl _) (snd_pair _ _)))
    (natEq (congrInst3 f.neg (fst_pair _ _) (.eqRefl _) (snd_pair _ _)))

theorem col_entry (f : ZB3) (i j x : PTm n) :
    ZT.toZ Γ ((col f).val i (pairT j x)) = ZT.toZ Γ (entry f i j x) := by
  simp only [ZB.toZ_val,col,inst2_colB]
  exact congrArg₂ (· - ·)
    (natEq (congrInst3 f.pos (.eqRefl _) (fst_pair _ _) (snd_pair _ _)))
    (natEq (congrInst3 f.neg (.eqRefl _) (fst_pair _ _) (snd_pair _ _)))

theorem row_sum (f : ZB3) (i N x : PTm n) :
    ZT.toZ Γ (f.rows.val i (pairT N x)) = ZT.toZ Γ ((row f).sum N (pairT i x)) :=
  congrArg₂ (· - ·) (natEq (oB_at f.pos i N x)) (natEq (oB_at f.neg i N x))

theorem col_sum (f : ZB3) (j L x : PTm n) :
    ZT.toZ Γ (f.cols.val j (pairT L x)) = ZT.toZ Γ ((col f).sum L (pairT j x)) :=
  congrArg₂ (· - ·) (natEq (pB_at f.pos j L x)) (natEq (pB_at f.neg j L x))

theorem val_add (b c : ZB) (i x : PTm n) :
    ZT.toZ Γ ((b+c).val i x) = ZT.toZ Γ (b.val i x) + ZT.toZ Γ (c.val i x) := by
  change ZT.toZ Γ (⟨inst2 (addBody b.pos c.pos) i x,inst2 (addBody b.neg c.neg) i x⟩ : ZT n) = _
  rw [inst2_addBody,inst2_addBody]
  exact ZT.toZ_add (b.val i x) (c.val i x)

private abbrev g (A : Coordinates) (dual imag : Bool) := gram (channel A dual imag)

private theorem line (A : Coordinates) (w L N x : PTm n) :
    ZT.toZ Γ (((g A false false).cols+(g A false true).cols).val w
      (pairT (L*L) (pairT N (pairT L x)))) =
    ZT.toZ Γ (((g A true false).rows+(g A true true).rows).val w
      (pairT (L*L) (pairT L (pairT N x)))) := by
  rw [val_add,col_sum,col_sum,val_add,row_sum,row_sum,← ZB.toZ_sum_add,← ZB.toZ_sum_add]
  apply ZB.toZ_sum_congr
  ipra_enter [_hu]
  apply ZT.derive
  rw [val_add,col_entry,col_entry,val_add,row_entry,row_entry]
  exact rectangle A _ _ _ _ _

theorem exchange (A : Coordinates) (L N x : PTm n)
    (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] mass A false L N x ≐ mass A true N L x := by
  unfold mass
  apply deriveNat
  rw [Q.mk_add,map_add,Q.mk_add,map_add,
    energy_eq_gram _ _ _ _ hN,energy_eq_gram _ _ _ _ hN,
    energy_eq_gram _ _ _ _ hL,energy_eq_gram _ _ _ _ hL,
    ← ZB3.toZ_fubini _ (N*N), ← ZB3.toZ_fubini _ (N*N),
    ← ZB.toZ_sum_add,← ZB.toZ_sum_add]
  apply ZB.toZ_sum_congr
  ipra_enter [_hw]
  exact ZT.derive (line A _ _ _ _)

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramExchange
