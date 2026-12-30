import IPRADerivations.Foundations.SignedDotUnit
import IPRADerivations.Foundations.SignedDotDivisibility

/-! # Divisibility by pairing against all signed vectors

The universal quantifier ranges over pairs of list codes. Every signed
program supplies such a code on the finite interval. Testing the
standard coordinate vectors suffices for the converse. -/

set_option autoImplicit false
set_option maxHeartbeats 865000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.ZB

open_ipra


open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder zero_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allDots (f : ZB) (N x P : PTm n) : Fm PTm n :=
  Fm.all (remainder (dot f probe (Syn.shift N) (Syn.shift x) (var 0)) (Syn.shift P) ≐ zero)

ipra_subst allDots [subst_remainder,subst_dot]

theorem allDots_at (f : ZB) (N x P y : PTm n) (h : Γ ⊢[PRAAx] allDots f N x P) :
    Γ ⊢[PRAAx] remainder (dot f probe N x y) P ≐ zero := by
  unfold allDots at h
  ipra_elim h at y using [subst_remainder,subst_dot]

theorem allDots_of_testDiv (f : ZB) (N x P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (testDiv f N x P)) :
    Γ ⊢[PRAAx] allDots f N x P := by
  unfold allDots
  ipra_enter [] with [hp,h] using [subst_testDiv]
  exact dot_divisible f probe _ _ _ _ hp h

theorem testDiv_of_allDots (f : ZB) (N x P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] allDots f N x P) :
    Γ ⊢[PRAAx] le one (testDiv f N x P) := by
  refine testDiv_of_all f N x P ?_
  ipra_enter [hi] with [hp,h] using [subst_allDots]
  exact zero_of_equal hp (ZT.eq_symm (dot_probe_unit f _ _ _ hi)) (allDots_at f _ _ _ _ h)

theorem allDots_apply (f g : ZB) (N x y P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] allDots f N x P) :
    Γ ⊢[PRAAx] remainder (dot f g N x y) P ≐ zero :=
  zero_of_equal hp (ZT.eq_symm (dot_probe f g N x y)) (allDots_at f _ _ _ _ h)

#print axioms allDots_at
#print axioms allDots_of_testDiv
#print axioms testDiv_of_allDots
#print axioms allDots_apply

end LeanProofs.IPRA.ZB
