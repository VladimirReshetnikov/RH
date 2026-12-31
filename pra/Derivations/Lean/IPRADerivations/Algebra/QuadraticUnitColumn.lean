import IPRADerivations.Algebra.QuadraticMatrixFamily
import IPRADerivations.Algebra.QuadraticMatrixSelector
import IPRADerivations.Algebra.QuadraticProductCongruence

/-! # Coordinate columns in quadratic matrix products

A column supported at t selects the t-th column of the left
factor. In particular, the linear combination with weights
given by a unit vector recovers the corresponding family member. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_column_selector (A B : QBody) (a b e : ZT n) (N i j t x y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (selector (liftZ e) (Syn.shift t) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (scale e (A.cell i t x)) := by
  have d := product_selector (Γ := Γ) B.transpose A.transpose a b e N j i t y x ht (by
    refine .allImpI (qt_trans (transpose_at B _ _ _) h.allImpOpen))
  have v := A.transpose_at (Γ := Γ) i t x
  refine qt_trans (product_flip A B a b N i j x y) (qt_trans d (.andI ?_ ?_))
  · ipra_zlc [scale] ZT.toZ Γ e * v.andE₁
  · ipra_zlc [scale] ZT.toZ Γ e * v.andE₂

theorem product_unit_column (A B : QBody) (a b : ZT n) (N i j t x y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (selector (ZT.ofNat one) (Syn.shift t) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (A.cell i t x) := by
  refine qt_trans (product_column_selector A B a b (ZT.ofNat one) N i j t x y ht ?_) ?_
  · simpa only [liftZ,Syn.shift,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero] using h
  refine .andI ?_ ?_ <;> apply ZT.derive <;> simp [scale,ZT.toZ_mul,ZT.toZ_ofNat]

def unitArgs (t : PTm n) := pairT zero t

theorem linear_unit (X : QBody) (a b : ZT n) (N i l p x t : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] QT.eqFm (linear X selectRow.transpose a b N i l one p x (unitArgs t))
      (X.cell i l (pairT p (pairT t x))) := by
  refine qt_trans (product_unit_column (family X) selectRow.transpose a b N i one t
    (pairT l (pairT p x)) (unitArgs t) ht ?_) (family_at X i l p x t)
  refine .allImpI ?_
  simp only [unitArgs,Syn.shift,subst_pairT,PTm.subst_zero,one,PTm.subst_succ]
  exact qt_trans (transpose_at selectRow _ _ _) (selector_at (ZT.ofNat one) _ _)

#print axioms product_column_selector
#print axioms product_unit_column
#print axioms linear_unit

end LeanProofs.IPRA.QBody
