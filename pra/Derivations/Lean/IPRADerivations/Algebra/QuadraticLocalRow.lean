import IPRADerivations.Algebra.QuadraticMatrixBasis
import IPRADerivations.Algebra.QuadraticProductCongruence

/-! # Selecting a fixed row in a family of local matrices

The prime p becomes the row index of the new program. The chosen
coordinate t is held fixed across all local parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localArgs (t x : PTm n) := pairT t x

def localRow (G : QBody) := bundle (k := 2)
  (G.cell (var 2) (var 0) (pairT (var 1) (var 3)))

theorem local_row_at (G : QBody) (p j t x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((localRow G).cell p j (localArgs t x)) (G.cell t j (pairT p x)) := by
  have h := bundle_at (Γ := Γ) (k := 2)
    (G.cell (var 2) (var 0) (pairT (var 1) (var 3))) j ![p,t,x]
  simp only [cell,val,ZB.subst_val,subst_pairT] at h
  exact h

theorem local_product (G F : QBody) (a b : ZT n) (N p j t x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product (localRow G) F a b N p j (localArgs t x) (pairT p y))
      (product G F a b N t j (pairT p x) (pairT p y)) := by
  refine product_left _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  simp only [localArgs,shift_pairT]
  exact local_row_at G _ _ _ _

theorem local_basis (G F : QBody) (a b e : ZT n) (K N p t x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] basisRow (localRow G) F a b e K N N p t (localArgs t x) (pairT p x)) :
    Γ ⊢[PRAAx] basisRow G F a b e K N N t t (pairT p x) (pairT p x) := by
  unfold basisRow
  refine .allImpI (congr_trans ?_ h.allImpOpen)
  simp only [localArgs,shift_pairT]
  exact congr_symm (congr_of_eq (Order.shift_one_le hk).wk (local_product G F _ _ _ _ _ _ _ _))

#print axioms local_basis
#print axioms local_row_at
#print axioms local_product

end LeanProofs.IPRA.QBody
