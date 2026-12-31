import IPRADerivations.Algebra.QuadraticRightFamily

/-! # A matrix given by a linear combination of basis matrices

For one local parameter p, every entry of Z agrees with the
corresponding sum of entries of X weighted by column r of W. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def represents (X W Z : QBody) (a b : ZT n) (M N D r p x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      QT.eqFm (linear X W (liftZ (liftZ a)) (liftZ (liftZ b)) (Syn.shift (Syn.shift D))
        (var 1) (var 0) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift p))
        (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift y)))
        (Z.cell (var 1) (var 0) (Syn.shift (Syn.shift z)))))

theorem represents_right (X B W Z : QBody) (a b : ZT n) (M N D j r p x y z : PTm n)
    (h : Γ ⊢[PRAAx] represents X W Z a b M N D r p x y z) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      QT.eqFm (((rightFamily X B).mul W).cell (var 0) (Syn.shift r)
        (Syn.shift (mulArgs a b D (rightArgs a b N j p x) y)))
        ((Z.mul B).cell (var 0) (Syn.shift j) (Syn.shift (mulArgs a b N z (pairT p x))))) := by
  refine .allImpI ?_
  simp only [mulArgs,rightArgs,Syn.shift,Algebra.QuadraticPrincipalIdeal.subst_args,subst_pairT]
  ipra_scope k sh Δ
  have v := right_linear X B W Z (liftZ a) (liftZ b) (sh N) (sh D)
    k (sh j) (sh r) (sh p) (sh x) (sh y) (sh z) h.allImpOpen
  exact qt_trans (mul_at (rightFamily X B) W _ _ _ _ _ _ _)
    (qt_trans v (qt_symm (mul_at Z B _ _ _ _ _ _ _)))

#print axioms represents_right

end LeanProofs.IPRA.QBody
