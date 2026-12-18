import IPRADerivations.Foundations.NaturalGram
import IPRADerivations.Foundations.SignedSumScale
import IPRADerivations.Core.SumOrder

/-! # Double counting with signed row weights

Each row contributes its signed weight times the sum of its entries.
If every column has the same weighted sum, summing in the other order
gives the number of columns times that constant. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Foundations.SignedIncidence

open_ipra exports
open NaturalGram (terms terms_at against sum_columns column_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZB} {A : PTm 3} {M N x y : PTm n} {K : ZT n}

def weighted (f : ZB) (g : PTm 2) : ZB := ⟨terms f.pos g, terms f.neg g⟩

def column (f : ZB) (A : PTm 3) (M j x y : PTm n) :=
  (weighted f (colB A)).sum M (pairT x (pairT j y))

def rows (f : ZB) (A : PTm 3) (M N x y : PTm n) :=
  (weighted f (oB A)).sum M (pairT x (pairT N y))

ipra_subst column [ZB.subst_sum]
ipra_subst rows [ZB.subst_sum]

theorem weighted_at (f : ZB) (g : PTm 2) (i x y : PTm n) :
    ZT.toZ Γ ((weighted f g).val i (pairT x y)) =
      ZT.toZ Γ (f.val i x) * ZT.toZ Γ (ZT.ofNat (inst2 g i y)) := by
  simp only [ZB.toZ_val,weighted,ZT.toZ_ofNat]
  rw [natEq (terms_at _ _ _ _ _),natEq (terms_at _ _ _ _ _)]
  simp only [Q.mk_mul,map_mul]
  ring

theorem row_at (f : ZB) (A : PTm 3) (N i x y : PTm n) :
    ZT.toZ Γ ((weighted f (oB A)).val i (pairT x (pairT N y))) =
      ZT.toZ Γ (f.val i x) * ZT.toZ Γ (ZT.ofNat (ap2 (sumF (rowB A)) N (pairT i y))) := by
  rw [weighted_at,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (oB_at _ _ _ _)]

private def columns (f : ZB) (A : PTm 3) : ZB :=
  ⟨pB (against f.pos A),pB (against f.neg A)⟩

private theorem columns_sum (f : ZB) (A : PTm 3) (M N x y : PTm n) :
    ZT.toZ Γ (rows f A M N x y) =
      ZT.toZ Γ ((columns f A).sum N (pairT M (pairT x y))) := by
  simp only [rows,columns,weighted,ZB.toZ_sum]
  rw [← natEq (sum_columns f.pos A M N x y),← natEq (sum_columns f.neg A M N x y)]
  rfl

private theorem column_at (f : ZB) (A : PTm 3) (M j x y : PTm n) :
    ZT.toZ Γ ((columns f A).val j (pairT M (pairT x y))) =
      ZT.toZ Γ (column f A M j x y) := by
  simp only [columns,ZB.toZ_val,column,weighted,ZB.toZ_sum]
  rw [natEq (column_dot _ _ _ _ _ _),natEq (column_dot _ _ _ _ _ _)]
  rfl

theorem constant_sum (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (K.subst fun i => var i.succ))) :
    ZT.toZ Γ (f.sum N x) = ZT.toZ Γ (ZT.ofNat N) * ZT.toZ Γ K := by
  refine (SignedSumScale.sum_scale f (ZB.ofNat one) N zero x K ?_).trans ?_
  · ipra_enter [hj]
    apply ZT.derive
    refine (ZT.toZ_eq (h.allOpen.wk.impE hj)).trans ?_
    rw [ZT.toZ_mul]
    simp [ZB.ofNat,ZB.toZ_val,inst2]
  rw [ZB.toZ_sum_ofNat,natEq (sum_one_body _ _),ZT.toZ_ofNat,_root_.mul_comm]

theorem constant_columns (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (column f A (Syn.shift M) (var 0) (Syn.shift x) (Syn.shift y)) (K.subst fun i => var i.succ))) :
    ZT.toZ Γ (rows f A M N x y) = ZT.toZ Γ (ZT.ofNat N) * ZT.toZ Γ K := by
  refine (columns_sum _ _ _ _ _ _).trans (constant_sum ?_)
  ipra_enter [hj]
  apply ZT.derive
  rw [column_at]
  exact ZT.toZ_eq (h.allOpen.wk.impE hj)

#print axioms constant_sum
#print axioms constant_columns

end LeanProofs.IPRA.Foundations.SignedIncidence
