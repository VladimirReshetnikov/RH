import IPRADerivations.Foundations.SignedWeightedSum
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Weighted column sums of a signed array

The row index is the first input of the body. The second input pairs
the column index with the common parameter. The weights u may depend
on both indices. A second weight w is constant within each column. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalEmbeddingMean

def total (A : ZB) (w : PTm 2) (m y : PTm n) := (weighted A w).sum m y

end TerminalEmbeddingMean

open TerminalEmbeddingMean (total)

namespace TerminalEmbeddingSource

def fees (E : ZB) (w : PTm 2) (m : PTm 1) : ZB :=
  let T := total E w (scalarAt m (var 1)) (pairT (var 0) (var 1))
  ⟨T.pos,T.neg⟩

theorem fees_at (E : ZB) (w : PTm 2) (m : PTm 1) (p x : PTm n) :
    (fees E w m).val p x = total E w (scalarAt m x) (pairT p x) := by
  simp only [fees,total,ZB.sum,ZB.val,inst2,subst_ap2,subst_scalarAt,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

end TerminalEmbeddingSource

namespace TerminalEmbeddingCost

theorem exchange (A B : ZB) (w : PTm 2) (m x : PTm n)
    (eq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      ZT.eq (A.val (var 0) (Syn.shift x)) (B.val (var 0) (Syn.shift x)))) :
    ZT.toZ Γ (total A w m x) = ZT.toZ Γ (total B w m x) := by
  apply ZB.toZ_sum_congr
  ipra_enter [hi]
  have h := ZT.toZ_eq (eq.allOpen.wk.impE hi)
  apply ZT.derive
  simp only [weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul] at h ⊢
  rw [← sub_mul,← sub_mul]
  exact congrArg (· * _) h

#print axioms exchange

end TerminalEmbeddingCost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

namespace LeanProofs.IPRA.Foundations.SignedWeightedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Probability.Independence (inst3_mul')
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)
open TerminalEmbeddingSource (fees fees_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (a w : PTm 2) : PTm 3 :=
  inst2 w (var 1) (var 2)*inst2 a (var 0) (pairT (var 1) (var 2))

def matrix (A : ZB) (u w : PTm 2) : ZB3 :=
  ⟨entry (A.pos*u) w, entry (A.neg*u) w⟩

theorem entry_at (a w : PTm 2) (i j x : PTm n) :
    inst3 (entry a w) i j x = inst2 w j x*inst2 a i (pairT j x) := by
  unfold entry
  rw [inst3_mul']
  simp only [inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem at_pair (A : ZB) (u w : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((matrix A u w).val i j x)
      (ZT.ofNat (inst2 w j x)*(weighted A u).val i (pairT j x)) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZB3.val,matrix,entry_at,ZT.toZ,weighted,ZB.val,Q.mk_mul,map_mul]
  ring

theorem column_at (A : ZB) (u w : PTm 2) (m j x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((matrix A u w).cols.val j (pairT m x))
      (ZT.ofNat (inst2 w j x)*(weighted A u).sum m (pairT j x)) := by
  let W := matrix A u w
  apply ZT.derive
  rw [ZT.toZ_eq (W.cols_val j m x),ZT.toZ_mul]
  apply ZB.toZ_sum_scale
  ipra_enter [_hi] using [ZT.subst_ofNat]
  apply ZT.derive
  rw [ZT.toZ_eq (W.colBody_val _ _ _),ZT.toZ_eq (at_pair A u w _ _ _)]

theorem transpose (A : ZB) (u w : PTm 2) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((matrix A u w).cols.sum N (pairT (scalarAt m x) x))
      ((weighted (fees A u m) w).sum N x) := by
  apply ZT.derive
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] using [subst_scalarAt]
  ipra_scope i sh Δ shifting [x]
  apply ZT.derive
  rw [ZT.toZ_eq (column_at A u w _ _ _)]
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  have e : (fees A u m).val i x' = (weighted A u).sum (scalarAt m x') (pairT i x') := fees_at A u m i x'
  dsimp only [i,x',Syn.shift] at e
  rw [← e]
  simp only [weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul]
  ring

#print axioms at_pair
#print axioms column_at
#print axioms transpose

end LeanProofs.IPRA.Foundations.SignedWeightedColumns
