import IPRADerivations.Algebra.QuadraticMatrixProduct
import IPRADerivations.Foundations.SignedDotUnit

/-! # Scaled coordinate rows over a quadratic order

A row supported at a single in-range index selects that row
of the right factor, scaled by a signed integer. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale image pairDot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selector (e : ZT n) (t j : PTm n) : QT n :=
  ⟨e * ZT.ofNat (eqb j t),ZT.ofNat zero⟩

def selectRow : QBody := bundle (k := 2) (selector ⟨var 1,var 2⟩ (var 3) (var 0))

def selectorArgs (e : ZT n) (t : PTm n) := pairT e.pos (pairT e.neg t)

theorem selector_at (e : ZT n) (t j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (selectRow.val j (selectorArgs e t)) (selector e t j) := by
  have h := bundle_at (Γ := Γ) (k := 2) (selector ⟨var 1,var 2⟩ (var 3) (var 0))
    j ![e.pos,e.neg,t]
  simp only [selector,ZT.subst_mul,ZT.subst_ofNat,PTm.subst_zero,subst_eqb] at h
  exact h

private theorem dot_selector (f r : ZB) (e : ZT n) (N t x y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (h : Γ ⊢[PRAAx] ZB.multiple r ZB.unitVector N x t e) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot f r N y x) (e * f.val t y) := by
  ipra_zlc ZB.dot_multiple r ZB.unitVector f N x t y e h + ZT.toZ Γ e * ZB.dot_unit f N y t ht

theorem product_selector (A V : QBody) (a b e : ZT n) (N i j t x y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (selector (liftZ e) (Syn.shift t) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (product A V a b N i j x y) (scale e (V.cell t j y)) := by
  have r : Γ ⊢[PRAAx] ZB.multiple A.re ZB.unitVector N (pairT i x) t e := by
    refine .allImpI ?_
    rw [shift_pairT,ZB.unitVector_at]
    exact h.allImpOpen.andE₁
  have s : Γ ⊢[PRAAx] ZB.multiple A.im ZB.unitVector N (pairT i x) t (ZT.ofNat zero) := by
    refine .allImpI ?_
    rw [shift_pairT,ZT.subst_ofNat,PTm.subst_zero]
    ipra_zlc [selector,cell,val] h.allImpOpen.andE₂
  have u := product_image (Γ := Γ) A V a b N i j x y
  have v := V.transpose_at (Γ := Γ) t j y
  have dr (f : ZB) := dot_selector f _ _ _ _ _ (pairT j y) ht r
  have ds (f : ZB) := dot_selector f _ _ _ _ _ (pairT j y) ht s
  refine .andI (ZT.eq_trans u.andE₁ ?_) (ZT.eq_trans u.andE₂ ?_)
  · ipra_zlc [image,QT.add,QT.mul,pairDot,scale,cell,val] dr V.transpose.re +
      ZT.toZ Γ a * ds V.transpose.im + ZT.toZ Γ e * v.andE₁
  · ipra_zlc [image,QT.add,QT.mul,pairDot,scale,cell,val] dr V.transpose.im +
      ds V.transpose.re + ZT.toZ Γ b * ds V.transpose.im + ZT.toZ Γ e * v.andE₂

#print axioms selector_at
#print axioms product_selector

end LeanProofs.IPRA.QBody
