import IPRADerivations.Algebra.QuadraticMatrixProduct

/-! # Pairing two rows in a quadratic order

For two families of vectors indexed by p, the pairing at p is
the diagonal entry of the product with the second family transposed.
The vector length and both row indices are object-language terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (image image_of_products liftZ subst_args scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_transpose (R Y : QBody) (a b : ZT n) (M i j y x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (image Y.re Y.im R.re R.im a b M (pairT j x) (pairT i y))
      (product R Y.transpose a b M i j y x) := by
  refine image_of_products Y.re Y.im R.re R.im (terms R Y.transpose).re
    (terms R Y.transpose).im a b M _ _ (termArgs a b i j y x) (.allImpI ?_)
  simp only [Syn.shift,subst_pairT,termArgs,subst_args]
  ipra_scope k sh Δ
  apply QT.derive (liftZ a) (liftZ b)
  have h := terms_at (Γ := Δ) R Y.transpose (liftZ a) (liftZ b) (sh i) (sh j) (sh y) (sh x) k
  refine (QT.toQ_eq _ _ h).trans ?_
  rw [QT.toQ_mul,QT.toQ_mul]
  exact congrArg (QT.toQ Δ (liftZ a) (liftZ b) (R.cell (sh i) k (sh y)) * ·)
    (QT.toQ_eq _ _ (Y.transpose_at (sh j) k (sh x)))

theorem scale_product (c e : ZT n) (v : QT n) :
    Γ ⊢[PRAAx] QT.eqFm (scale c (scale e v)) (scale (c*e) v) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;> simp only [scale,ZT.toZ_mul,_root_.mul_assoc]

#print axioms image_transpose
#print axioms scale_product

end LeanProofs.IPRA.QBody
