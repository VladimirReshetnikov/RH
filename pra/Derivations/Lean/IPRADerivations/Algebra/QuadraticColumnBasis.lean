import IPRADerivations.Algebra.QuadraticMatrixBasis
import IPRADerivations.Algebra.QuadraticUnitColumn
import IPRADerivations.Foundations.SignedBinders

/-! # A right inverse checked on one column

If column j of B D is a scaled coordinate vector modulo K, then
column j of X (B D) recovers the corresponding column of X at
the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisColumn (B D : QBody) (a b e : ZT n) (K N j t y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    congr (product B D (liftZ a) (liftZ b) (Syn.shift N) (var 0) (Syn.shift j)
      (Syn.shift y) (Syn.shift z)) (selector (liftZ e) (Syn.shift t) (var 0)) (Syn.shift K))

ipra_subst basisColumn [congr,product,sum,termArgs,selector,subst_remainder,ZB.subst_sum,
  subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,liftZ,ZT.subst_up_shift]

theorem column_basis_product (X B D : QBody) (a b e : ZT n) (K N i j t x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] basisColumn B D a b e K N j t y z) :
    Γ ⊢[PRAAx] congr (twoSided X B D a b N N i j x y z) (scale e (X.cell i t x)) K := by
  have s := product_column_selector X selectRow.transpose a b e N i e.pos t x (pairT e.neg t) ht (by
    refine .allImpI ?_
    rw [shift_pairT]
    exact qt_trans (transpose_at selectRow _ _ _) (selector_at (liftZ e) _ _))
  refine congr_trans ?_ (congr_of_eq hk s)
  refine product_mod_right _ _ _ _ _ _ _ _ _ _ _ _ _ hk (.allImpI ?_)
  simp only [mulArgs,Syn.shift,subst_pairT,subst_args]
  ipra_scope k sh Δ
  have pos : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hk).wk
  have d := qt_trans (Γ := Δ) (transpose_at selectRow (sh e.pos) k (pairT (sh e.neg) (sh t)))
    (selector_at (liftZ e) (sh t) k)
  exact congr_trans (congr_of_eq pos (mul_at B D (liftZ a) (liftZ b) (sh N) k (sh j) (sh y) (sh z)))
    (congr_trans h.allImpOpen (congr_symm (congr_of_eq pos d)))

#print axioms column_basis_product

end LeanProofs.IPRA.QBody
