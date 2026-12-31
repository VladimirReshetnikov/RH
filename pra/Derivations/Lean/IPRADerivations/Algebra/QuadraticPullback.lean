import IPRADerivations.Algebra.QuadraticAdjointProduct
import IPRADerivations.Algebra.QuadraticFrameCancellation

/-! # Pulling back a sesquilinear form by a rectangular matrix

The common change of coordinates U in the two arguments of the
form replaces G by U* G U. All dimensions and both column indices
are variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pullback (U G : QBody) := (conjugateTranspose U).mul (G.mul U)

def pullbackArgs (a b : ZT n) (M u g : PTm n) :=
  mulArgs a b M (conjArgs b u) (mulArgs a b M g u)

@[simp] theorem subst_conjArgs {m : ℕ} (σ : Fin n → PTm m) (b : ZT n) (u : PTm n) :
    Syn.subst σ (conjArgs b u) = conjArgs (b.subst σ) (Syn.subst σ u) := by
  simp only [conjArgs,subst_pairT,ZT.subst]

ipra_subst pullbackArgs [mulArgs,subst_args,subst_pairT,subst_conjArgs]

theorem pullback_at (U G : QBody) (a b : ZT n) (M i j u g : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((pullback U G).cell i j (pullbackArgs a b M u g))
      (twoSided (conjugateTranspose U) G U a b M M i j (conjArgs b u) g u) :=
  mul_at _ _ _ _ _ _ _ _ _

/-- Move Y out of U* (G (U Y)), one entry at a time. -/
theorem pullback_right (U G Y : QBody) (a b : ZT n) (M N i j u g y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      (twoSided (conjugateTranspose U) G (U.mul Y) a b M M i j (conjArgs b u) g (mulArgs a b N u y))
      (product (pullback U G) Y a b N i j (pullbackArgs a b M u g) y) :=
  qt_trans (qt_symm (right_assoc (conjugateTranspose U) G U Y a b M N i j
    (conjArgs b u) g u y)) (product_assoc (conjugateTranspose U) (G.mul U) Y a b M N i j
      (conjArgs b u) (mulArgs a b M g u) y)

/-- Pair two transformed columns using the pullback of G. -/
theorem pullback_pair (U G X Y : QBody) (a b : ZT n) (M N i j u g x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      (twoSided (conjugateTranspose (U.mul X)) G (U.mul Y) a b M M i j
        (conjArgs b (mulArgs a b N u x)) g (mulArgs a b N u y))
      (twoSided (conjugateTranspose X) (pullback U G) Y a b N N i j
        (conjArgs b x) (pullbackArgs a b M u g) y) := by
  let V := G.mul (U.mul Y)
  let v := mulArgs a b M g (mulArgs a b N u y)
  let A := conjugateTranspose X
  let B := conjugateTranspose U
  refine qt_trans (product_left (conjugateTranspose (U.mul X)) (A.mul B) V a b M i i j
    _ (mulArgs a b N (conjArgs b x) (conjArgs b u)) v (.allImpI ?_)) ?_
  · simp only [mulArgs,conjArgs,Syn.shift,subst_args,subst_pairT]
    ipra_scope k sh Δ
    exact adjoint_mul_at U X (liftZ a) (liftZ b) (sh N) k (sh i) (sh u) (sh x)
  refine qt_trans (qt_symm (product_assoc A B V a b N M i j (conjArgs b x) (conjArgs b u) v)) ?_
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  simp only [v,pullbackArgs,mulArgs,conjArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  refine qt_trans (mul_at B V (liftZ a) (liftZ b) (sh M) k (sh j) _ _) ?_
  exact qt_trans (pullback_right U G Y (liftZ a) (liftZ b) (sh M) (sh N) k (sh j)
    (sh u) (sh g) (sh y)) (qt_symm (mul_at _ _ _ _ _ _ _ _ _))

#print axioms subst_conjArgs
#print axioms subst_pullbackArgs
#print axioms pullback_at
#print axioms pullback_right
#print axioms pullback_pair

end LeanProofs.IPRA.QBody
