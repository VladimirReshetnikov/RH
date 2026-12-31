import IPRADerivations.Algebra.QuadraticCongrRestriction

/-! # Rectangular arrays of quadratic residues

The two dimensions are independent. In particular a row may
store the coefficients of an element in a power basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rectMod (A B : QBody) (K M N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      congr (A.cell (var 1) (var 0) (Syn.shift (Syn.shift x)))
        (B.cell (var 1) (var 0) (Syn.shift (Syn.shift y))) (Syn.shift (Syn.shift K))))

ipra_subst rectMod [congr,cell,val,subst_remainder,ZB.subst_val,subst_pairT]

theorem rect_mod_at (A B : QBody) (K M N x y i j : PTm n)
    (e : Γ ⊢[PRAAx] rectMod A B K M N x y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] congr (A.cell i j x) (B.cell i j y) K := by
  ipra_elim e at i with [hi] using [rectMod,congr,cell,val,subst_remainder,
      ZB.subst_val,subst_pairT,Syn.subst_up_shift]
    at j with [hj] using [congr,cell,val,subst_remainder,ZB.subst_val,subst_pairT]

theorem rect_mod_restrict (A B : QBody) (K d M N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K)
    (e : Γ ⊢[PRAAx] rectMod A B K M N x y) :
    Γ ⊢[PRAAx] rectMod A B d M N x y :=
  .allImpI (.allImpI (congr_restrict _ _ _ _
    (Order.shift_one_le (Order.shift_one_le hk).wk).wk
    (Gcd.shift_dvd (Gcd.shift_dvd hd).wk).wk e.allImpOpen.allImpOpen))

theorem rect_mod_trans (A B C : QBody) (K M N x y z : PTm n)
    (e : Γ ⊢[PRAAx] rectMod A B K M N x y) (f : Γ ⊢[PRAAx] rectMod B C K M N y z) :
    Γ ⊢[PRAAx] rectMod A C K M N x z :=
  .allImpI (.allImpI (congr_trans e.allImpOpen.allImpOpen f.allImpOpen.allImpOpen))

theorem rect_mod_symm (A B : QBody) (K M N x y : PTm n)
    (e : Γ ⊢[PRAAx] rectMod A B K M N x y) : Γ ⊢[PRAAx] rectMod B A K M N y x :=
  .allImpI (.allImpI (congr_symm e.allImpOpen.allImpOpen))

#print axioms rect_mod_trans
#print axioms rect_mod_symm
#print axioms subst_rectMod
#print axioms rect_mod_at
#print axioms rect_mod_restrict

end LeanProofs.IPRA.QBody
