import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Algebra.QuadraticMatrixFamily
import IPRADerivations.Algebra.QuadraticProductCongruence

/-! # Right multiplication of a linear combination of matrices

For a fixed row i, the columns of H are row i of the matrices
Xₜ, transposed. The product (Bᵀ H) W first multiplies each Xₜ
by B. The product Bᵀ (H W) first combines the matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightArgs (a b : ZT n) (N j p x : PTm n) :=
  args a b (pairT N (pairT j (pairT p x)))

theorem shift_rightArgs (a b : ZT n) (N j p x : PTm n) :
    Syn.shift (rightArgs a b N j p x) =
      rightArgs (liftZ a) (liftZ b) (Syn.shift N) (Syn.shift j) (Syn.shift p) (Syn.shift x) := by
  simp only [rightArgs,Syn.shift,subst_args,subst_pairT,liftZ]

private def rightBody (X B : QBody) : QT 10 :=
  let q := pairT (var 8) (var 9)
  (B.transpose.mul (family X.transpose)).cell (var 7) (var 0)
    (mulArgs ⟨var 2,var 3⟩ ⟨var 4,var 5⟩ (var 6) q (pairT (var 1) q))

def rightFamily (X B : QBody) := bundle (rightBody X B)

private theorem right_read (X B : QBody) (a b : ZT n) (N i j p x t : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((rightFamily X B).cell i t (rightArgs a b N j p x))
      ((B.transpose.mul (family X.transpose)).cell j t
        (mulArgs a b N (pairT p x) (pairT i (pairT p x)))) := by
  have h := bundle_at (Γ := Γ) (rightBody X B) t ![i,a.pos,a.neg,b.pos,b.neg,N,j,p,x]
  simp only [rightBody,cell,val,mulArgs,ZB.subst_val,subst_pairT,subst_args] at h
  exact h

theorem right_family_at (X B : QBody) (a b : ZT n) (N i j p x t : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((rightFamily X B).cell i t (rightArgs a b N j p x))
      (product X B a b N i j (pairT p (pairT t x)) (pairT p x)) := by
  refine qt_trans (right_read X B a b N i j p x t)
    (qt_trans (B.transpose.mul_at (family X.transpose) a b N j t _ _)
      (qt_trans ?_ (qt_symm (product_flip X B a b N i j _ _))))
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT]
  exact family_at X.transpose _ _ _ _ _

theorem transpose_linear (X W : QBody) (a b : ZT n) (D i l r p x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (linear X.transpose W a b D l i r p x y)
      (linear X W a b D i l r p x y) := by
  refine product_left (family X.transpose) (family X) W a b D l i r _ _ y (.allImpI ?_)
  simp only [shift_pairT]
  ipra_scope t sh Δ
  exact qt_trans (family_at X.transpose (sh l) (sh i) (sh p) (sh x) t)
    (qt_trans (X.transpose_at (sh i) (sh l) (pairT (sh p) (pairT t (sh x))))
      (qt_symm (family_at X (sh i) (sh l) (sh p) (sh x) t)))

theorem right_linear (X B W Z : QBody) (a b : ZT n) (N D i j r p x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (linear X W (liftZ a) (liftZ b) (Syn.shift D) (Syn.shift i) (var 0)
        (Syn.shift r) (Syn.shift p) (Syn.shift x) (Syn.shift y))
        (Z.cell (Syn.shift i) (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] QT.eqFm (product (rightFamily X B) W a b D i r (rightArgs a b N j p x) y)
      (product Z B a b N i j z (pairT p x)) := by
  let H := family X.transpose
  let q := pairT p x
  have c := product_assoc (Γ := Γ) B.transpose H W a b N D j r q (pairT i q) y
  refine qt_trans ?_ (qt_trans (qt_symm c)
    (qt_trans ?_ (qt_symm (product_flip Z B a b N i j z q))))
  · refine product_left _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
    rw [shift_rightArgs]
    simp only [q,mulArgs,Syn.shift,subst_pairT,subst_args]
    exact right_read X B _ _ _ _ _ _ _ _
  · refine product_right _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
    simp only [q,mulArgs,Syn.shift,subst_pairT,subst_args]
    ipra_scope l sh Δ
    exact qt_trans (H.mul_at W (liftZ a) (liftZ b) (sh D) l (sh r)
        (pairT (sh i) (pairT (sh p) (sh x))) (sh y))
      (qt_trans (transpose_linear X W _ _ _ (sh i) l _ (sh p) (sh x) _)
        (qt_trans h.allImpOpen (qt_symm (Z.transpose_at (sh i) l (sh z)))))

#print axioms shift_rightArgs
#print axioms right_family_at
#print axioms transpose_linear
#print axioms right_linear

end LeanProofs.IPRA.QBody
