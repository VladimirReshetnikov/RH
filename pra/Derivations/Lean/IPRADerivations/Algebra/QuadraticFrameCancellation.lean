import IPRADerivations.Algebra.QuadraticColumnBasis
import IPRADerivations.Algebra.QuadraticIntertwiningEquality

/-! # Cancelling two rectangular changes of frame at one entry

An inverse row for A and an inverse column for B recover a specified
entry of X from A (X B). Their integer factors multiply, even when
either factor is a zero divisor modulo the chosen precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder quotient same_residue same_remainder_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst basisRow [congr,product,sum,termArgs,selector,subst_remainder,ZB.subst_sum,
  subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,liftZ,ZT.subst_up_shift]

theorem congr_scale (e : ZT n) {u v : QT n} {K : PTm n}
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] congr u v K) :
    Γ ⊢[PRAAx] congr (scale e u) (scale e v) K := by
  have step (a b : ZT n) (g : Γ ⊢[PRAAx] remainder a K ≐ remainder b K) :
      Γ ⊢[PRAAx] remainder (e*a) K ≐ remainder (e*b) K := by
    refine same_residue K _ _ (e*(quotient a K - quotient b K)) hk ?_
    ipra_zlc ZT.toZ Γ e * same_remainder_difference a b K hk g
  exact .andI (step _ _ h.andE₁) (step _ _ h.andE₂)

/-- Reassociate the three rightmost factors inside the final product. -/
theorem right_assoc (R A V D : QBody) (a b : ZT n) (M N i j r u v z : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (twoSided R (A.mul V) D a b M N i j r (mulArgs a b M u v) z)
      (twoSided R A (V.mul D) a b M M i j r u (mulArgs a b N v z)) := by
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  simp only [mulArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  have t := product_assoc (Γ := Δ) A V D (liftZ a) (liftZ b) (sh M) (sh N)
    k (sh j) (sh u) (sh v) (sh z)
  exact qt_trans ((A.mul V).mul_at D _ _ _ _ _ _ _)
    (qt_trans (qt_symm t) (qt_symm (A.mul_at (V.mul D) _ _ _ _ _ _ _)))

theorem cancel_frame (R A X B D : QBody) (a b e f : ZT n) (K M N i j t r u x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i M) (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] basisRow R A a b e K M M i i r u)
    (g : Γ ⊢[PRAAx] basisColumn B D a b f K N j t y z) :
    Γ ⊢[PRAAx] congr (twoSided R (A.mul (X.mul B)) D a b M N i j r
      (mulArgs a b M u (mulArgs a b N x y)) z) (scale (e*f) (X.cell i t x)) K := by
  let v := mulArgs a b N x y
  have l := right_assoc (Γ := Γ) R A (X.mul B) D a b M N i j r u v z
  have p := basis_product R A ((X.mul B).mul D) a b e K M M i j i r u (mulArgs a b N v z) hk hi h
  have c := qt_trans (Γ := Γ) ((X.mul B).mul_at D a b N i j v z)
    (qt_symm (product_assoc X B D a b N N i j x y z))
  have q := column_basis_product X B D a b f K N i j t x y z hk ht g
  exact congr_trans (congr_of_eq hk l) (congr_trans p
    (congr_trans (congr_scale e hk (congr_trans (congr_of_eq hk c) q))
      (congr_of_eq hk (scale_product e f (X.cell i t x)))))

#print axioms congr_scale
#print axioms right_assoc
#print axioms cancel_frame

end LeanProofs.IPRA.QBody
