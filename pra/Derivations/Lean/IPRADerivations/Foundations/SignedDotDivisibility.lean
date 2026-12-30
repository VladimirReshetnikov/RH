import IPRADerivations.Foundations.SignedRowCongruence
import IPRADerivations.DiophantineNumberTheory.SignedMultiples

/-! # Divisibility of a signed dot product

A successful row test supplies an explicit row of quotients.
Pairing that row with any second row gives the quotient of the
dot product by the same positive modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder quotient subst_quotient zero_of_multiple multiple_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientRow (f : ZB) : ZB :=
  bundle (k := 1) (quotient (f.val (var 0) (var 2)) (var 1))

theorem quotientRow_at (f : ZB) (P x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((quotientRow f).val i (pairT P x)) (quotient (f.val i x) P) := by
  have e := bundle_at (Γ := Γ) (k := 1)
    (quotient (f.val (var 0) (var 2)) (var 1)) i ![P,x]
  simp only [subst_quotient,subst_val] at e
  exact e

private theorem multiple_entry (f : ZB) (P x i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] remainder (f.val i x) P ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (ZT.ofNat P * (quotientRow f).val i (pairT P x)) := by
  ipra_zlc multiple_of_zero hp h - 𝔞 P * quotientRow_at f P x i

theorem multiple_of_testDiv (f : ZB) (N x P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (testDiv f N x P)) :
    Γ ⊢[PRAAx] multiple f (quotientRow f) N x (pairT P x) (ZT.ofNat P) := by
  unfold multiple
  ipra_enter [hi] with [hp,h] using [subst_testDiv,subst_pairT,ZT.subst_ofNat]
  exact multiple_entry f _ _ _ hp (divides_at f _ _ _ _ h hi)

theorem dot_divisible (f g : ZB) (N x y P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (testDiv f N x P)) :
    Γ ⊢[PRAAx] remainder (dot f g N x y) P ≐ zero :=
  zero_of_multiple (dot (quotientRow f) g N (pairT P x) y) hp
    (multiple_dot f (quotientRow f) g N x (pairT P x) y _ (multiple_of_testDiv f N x P hp h))

#print axioms quotientRow_at
#print axioms multiple_of_testDiv
#print axioms dot_divisible

end LeanProofs.IPRA.ZB
