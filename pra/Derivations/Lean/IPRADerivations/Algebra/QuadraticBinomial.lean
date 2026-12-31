import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Algebra.QuadraticMatrixSlots
import IPRADerivations.Algebra.QuadraticProductCongruence
import IPRADerivations.Foundations.SignedBlockSum

/-! # A quadratic matrix column supported at two positions

Each selected position contributes its own summand. The positions may
coincide, in which case the column contains the sum of the two coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ scale subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoTerms (u v : QT n) (d e i : PTm n) :=
  QT.add (scale (ZT.ofNat (eqb i d)) u) (scale (ZT.ofNat (eqb i e)) v)

theorem two_terms_index (u v : QT n) (d e : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] QT.eqFm (twoTerms u v d e i) (twoTerms u v d e j) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [twoTerms,QT.add,scale,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
      natEq (Common.congrEqb h (.eqRefl d)),natEq (Common.congrEqb h (.eqRefl e))]

private theorem sum_indicators (f : ZB) (u v : ZT n) (N d e x : PTm n)
    (hd : Γ ⊢[PRAAx] lt d N) (he : Γ ⊢[PRAAx] lt e N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (ZT.ofNat (eqb (var 0) (Syn.shift d)) * liftZ u +
          ZT.ofNat (eqb (var 0) (Syn.shift e)) * liftZ v))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (u+v) := by
  have t := ZB.sum_linear (Γ := Γ) f ZB.unitVector ZB.unitVector N x d e (ZT.ofNat one) u v (by
    refine .allImpI ?_
    simp only [ZB.unitVector_at,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
    ipra_zlc [liftZ] h.allImpOpen)
  ipra_zlc t + ZT.toZ Γ u * ZB.sum_unit N d hd + ZT.toZ Γ v * ZB.sum_unit N e he

theorem sum_two_terms (f : QBody) (u v : QT n) (N d e x : PTm n)
    (hd : Γ ⊢[PRAAx] lt d N) (he : Γ ⊢[PRAAx] lt e N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (f.val (var 0) (Syn.shift x))
        (twoTerms (liftQ u) (liftQ v) (Syn.shift d) (Syn.shift e) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (f.sum N x) (QT.add u v) :=
  .andI (sum_indicators f.re u.re v.re N d e x hd he (.allImpI h.allImpOpen.andE₁))
    (sum_indicators f.im u.im v.im N d e x hd he (.allImpI h.allImpOpen.andE₂))

private theorem mul_indicator (A : QBody) (a b : ZT n) (u : QT n) (i k d x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (A.cell i k x) (scale (ZT.ofNat (eqb k d)) u))
      (scale (ZT.ofNat (eqb k d)) (QT.mul a b (A.cell i d x) u)) := by
  ipra_rcases eq_or_ne k d as hit | miss
  · have h := A.cell_congr x (.eqRefl i) hit
    refine .andI ?_ ?_ <;> apply ZT.derive <;>
      simp only [QT.mul,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq h.andE₁,ZT.toZ_eq h.andE₂] <;> ring
  · refine .andI ?_ ?_ <;> apply ZT.derive <;>
      simp [QT.mul,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,natEq (eqb_of_ne miss)]

private theorem mul_two_terms (A : QBody) (a b : ZT n) (u v : QT n) (i k d e x : PTm n)
    {w : QT n} (h : Γ ⊢[PRAAx] QT.eqFm w (twoTerms u v d e k)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (A.cell i k x) w)
      (twoTerms (QT.mul a b (A.cell i d x) u) (QT.mul a b (A.cell i e x) v) d e k) := by
  apply QT.derive a b
  rw [QT.toQ_mul,QT.toQ_eq _ _ h]
  unfold twoTerms
  rw [QT.toQ_add,QT.toQ_add,_root_.mul_add,← QT.toQ_mul,← QT.toQ_mul]
  exact congrArg₂ (· + ·) (QT.toQ_eq _ _ (mul_indicator A a b u i k d x))
    (QT.toQ_eq _ _ (mul_indicator A a b v i k e x))

private theorem lift_product (a b : ZT n) (u v : QT n) :
    liftQ (QT.mul a b u v) = QT.mul (liftZ a) (liftZ b) (liftQ u) (liftQ v) := by
  simp only [liftQ,liftZ,QT.mul,ZT.subst_add,ZT.subst_mul]

theorem product_column_two (A B : QBody) (a b : ZT n) (u v : QT n)
    (N i j d e x y : PTm n) (hd : Γ ⊢[PRAAx] lt d N) (he : Γ ⊢[PRAAx] lt e N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (twoTerms (liftQ u) (liftQ v) (Syn.shift d) (Syn.shift e) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y)
      (QT.add (QT.mul a b (A.cell i d x) u) (QT.mul a b (A.cell i e x) v)) := by
  refine sum_two_terms _ _ _ _ _ _ _ hd he (.allImpI ?_)
  simp only [lift_product,lift_cell,termArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  exact qt_trans (terms_at A B (liftZ a) (liftZ b) (sh i) (sh j) (sh x) (sh y) k)
    (mul_two_terms A _ _ _ _ _ _ _ _ _ h.allImpOpen)

#print axioms two_terms_index
#print axioms sum_two_terms
#print axioms product_column_two

end LeanProofs.IPRA.QBody
