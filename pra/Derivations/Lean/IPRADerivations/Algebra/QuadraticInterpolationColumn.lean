import IPRADerivations.Algebra.QuadraticInterpolationBranches

/-! # Recover both branches of an interpolated column

Write Y = (1 − e) X + e JX, with e idempotent modulo K. Testing Y
gives a test of (1 − e) X and of e JX. Testing a row of JY then
supplies the missing (1 − e) JX. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (zero_of_equal)
open LeanProofs.IPRA.ZB (action actionArgs action_at dot_flip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem principal_at (f g : ZB) (a b : ZT n) (π : QT n) (K N x i : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ ⊢[PRAAx] test a b π (entry f g i x) K := by
  have p := (ZB.testDiv_join (form f g) (form f g) N N (realArgs a b π x) (imagArgs π x) K hk).iffMp h
  have e := coordinates (Γ := Γ) f g a b π i x
  exact .andI (zero_of_equal hk (ZT.eq_symm e.andE₁) (ZB.divides_at _ _ _ _ i p.andE₁ hi))
    (zero_of_equal hk (ZT.eq_symm e.andE₂) (ZB.divides_at _ _ _ _ i p.andE₂ hi))

theorem unmix_at (R f g : ZB) (a b : ZT n) (π e : QT n) (K N x p i : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N)
    (he : Γ ⊢[PRAAx] integral (QT.sub (QT.mul a b e e) e) K)
    (h : Γ ⊢[PRAAx] le one (principalBit (mixRe f g (action R f) (action R g))
      (mixIm f g (action R f) (action R g)) a b π K N (mixArgs a b e x (actionArgs N p x)))) :
    Γ ⊢[PRAAx] test a b π (QT.mul a b (QT.sub QT.one e) (entry f g i x)) K ⋏
      test a b π (entry (action R f) (action R g) i (actionArgs N p x)) K := by
  let y := actionArgs N p x
  have hj : Γ ⊢[PRAAx] QT.eqFm (entry (action R f) (action R g) i y)
      (pairDot f g R N x (pairT i p)) :=
    .andI (ZT.eq_trans (action_at R f N p x i) (dot_flip _ _ _ _ _))
      (ZT.eq_trans (action_at R g N p x i) (dot_flip _ _ _ _ _))
  have u := mix_at (Γ := Γ) f g (action R f) (action R g) a b e x y i
  have v := principal_at _ _ _ _ _ _ _ _ _ hk hi h
  have d := mix_dot (Γ := Γ) f g (action R f) (action R g) R a b e N x y (pairT i p)
  have l := mix_left _ _ _ _ _ _ _ _ hk he d (pairDot_test _ _ R _ _ _ _ _ _ (pairT i p) hk h)
  refine .andI (mix_left _ _ _ _ _ _ _ _ hk he u v)
    (test_add _ _ _ _ _ _ _ hk ?_ l (mix_right _ _ _ _ _ _ _ _ hk he u v))
  apply QT.derive a b
  dsimp only [y] at hj
  simp only [y,QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_one,QT.toQ_eq a b hj]
  ring

#print axioms principal_at
#print axioms unmix_at

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
