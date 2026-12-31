import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Algebra.QuadraticMatrixMod
import IPRADerivations.Algebra.QuadraticMatrixPairing
import IPRADerivations.Algebra.QuadraticMatrixSelector

/-! # Testing an inverse row on the basis of the input space

For F of size M × N, test row p of R on the N columns of F.
If it gives the scaled coordinate row e δₜ, pairing it with any
representative of F v recovers e vₜ. Both tests are modular.
In particular, the inverse test has no input vector parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ image subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisRow (R F : QBody) (a b e : ZT n) (K M N p t y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    congr (product R F (liftZ a) (liftZ b) (Syn.shift M) (Syn.shift p) (var 0)
      (Syn.shift y) (Syn.shift z)) (selector (liftZ e) (Syn.shift t) (var 0)) (Syn.shift K))

def presented (Y F V : QBody) (a b : ZT n) (K M N p j x z w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    congr (Y.cell (Syn.shift p) (var 0) (Syn.shift x))
      (product F V (liftZ a) (liftZ b) (Syn.shift N) (var 0) (Syn.shift j)
        (Syn.shift z) (Syn.shift w)) (Syn.shift K))

theorem basis_product (R F V : QBody) (a b e : ZT n) (K M N p j t y z w : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] basisRow R F a b e K M N p t y z) :
    Γ ⊢[PRAAx] congr (twoSided R F V a b M N p j y z w) (scale e (V.cell t j w)) K := by
  have s := product_selector (Γ := Γ) selectRow V a b e N e.pos j t (pairT e.neg t) w ht (by
    refine .allImpI ?_
    rw [shift_pairT]
    exact selector_at (liftZ e) _ _)
  refine congr_trans (congr_of_eq hk (product_assoc R F V a b M N p j y z w))
    (congr_trans ?_ (congr_of_eq hk s))
  refine product_mod_left _ _ _ _ _ _ _ _ _ _ _ _ _ hk (.allImpI ?_)
  simp only [mulArgs,Syn.shift,subst_pairT,subst_args]
  ipra_scope k sh Δ
  have pos : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hk).wk
  exact congr_trans (congr_of_eq pos (mul_at R F (liftZ a) (liftZ b) (sh M) (sh p) k (sh y) (sh z)))
    (congr_trans h.allImpOpen (congr_symm (congr_of_eq pos (selector_at (liftZ e) (sh t) k))))

theorem basis_image (R Y F V : QBody) (a b e : ZT n) (K M N p j t x y z w : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] basisRow R F a b e K M N p t y z)
    (g : Γ ⊢[PRAAx] presented Y F V a b K M N p j x z w) :
    Γ ⊢[PRAAx] congr (scale e (V.cell t j w))
      (image Y.re Y.im R.re R.im a b M (pairT p x) (pairT p y)) K := by
  refine congr_symm (congr_trans (congr_of_eq hk (image_transpose R Y a b M p p y x))
    (congr_trans ?_ (basis_product R F V a b e K M N p j t y z w hk ht h)))
  refine product_mod_right R Y.transpose (F.mul V) a b K M p p j y x
    (mulArgs a b N z w) hk (.allImpI ?_)
  simp only [mulArgs,Syn.shift,subst_pairT,subst_args]
  ipra_scope k sh Δ
  have pos : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hk).wk
  have u := F.mul_at (Γ := Δ) V (liftZ a) (liftZ b) (sh N) k (sh j) (sh z) (sh w)
  exact congr_trans (congr_of_eq pos (Y.transpose_at (sh p) k (sh x)))
    (congr_trans g.allImpOpen (congr_symm (congr_of_eq pos u)))

#print axioms basis_product
#print axioms basis_image

end LeanProofs.IPRA.QBody
