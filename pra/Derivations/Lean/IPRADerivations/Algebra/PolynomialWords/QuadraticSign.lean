import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.DiophantineNumberTheory.ReciprocityClasses
import IPRADerivations.DiophantineNumberTheory.QuadraticSupplements
import IPRADerivations.Foundations.ChineseRemainder

/-! # A nonsquare test for a quadratic with positive constant term

When −1 is a square, a putative root of X²+c gives a square
root of c. Combine this with quadratic reciprocity for p ≡ 1 mod 4. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticReciprocityGoal (signBit)
open ReciprocityClasses (reciprocity_one_left sign_cases)
open QuadraticSupplements (root_of_sign no_root_of_sign minus_one_law)
open ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr rem_of_balanced_add)
open Coprime (dvd_mul' dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst signBit []

private theorem rotate_root {p c x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] rem (pw x two + c) p ≐ zero)
    (hy : Γ ⊢[PRAAx] rem (y*y) p ≐ rem (pred p) p) :
    let z := rem (x*y) p
    Γ ⊢[PRAAx] rem (z*z) p ≐ rem c p := by
  have pos := prime_eq_succ_pred hp
  have rd := Euler.rem_rem hp.andE₁ (x*y)
  refine (rem_mul_congr2 pos rd rd).eqTrans ?_
  have eq : Γ ⊢[PRAAx] x*y*(x*y) + y*y*c ≐ (pw x two+c)*(y*y) := by
    ipra_rw [Common.pw_two]
    ipra_ring
  have base : Γ ⊢[PRAAx] c + pred p*c ≐ p*c :=
    (add_comm _ _).eqTrans ((succ_mul _ _).eqSymm.eqTrans (congrMul pos.eqSymm (.eqRefl _)))
  exact rem_of_balanced_add pos eq base (rem_mul_right_congr c pos hy)
    ((dvd_mul' pos (y*y) hx).eqTrans (dvd_of_eq' pos (.eqRefl (p*c))).eqSymm)

theorem noRoot_of_sign {p c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (two*two) ≐ one) (hc : Γ ⊢[PRAAx] signBit p c ≐ one) :
    Γ ⊢[PRAAx] noRoot p c := by
  unfold noRoot
  ipra_enter [hi,eq] with [hp,mod4,hc] using [Fermat.subst_prime,subst_signBit]
  have bits := FermatTwoSquares.mod4_parities mod4
  have unit := root_of_sign ((minus_one_law hp bits.andE₁).eqTrans bits.andE₂)
  have root := rotate_root hp eq unit.andE₂
  refine (no_root_of_sign hc ?_).impE root
  exact (Combinatorics.LegendreDigits.dm (prime_eq_succ_pred hp) _).andE₂

theorem noRoot_reciprocal {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (odd : Γ ⊢[PRAAx] par q ≐ one) (ne : Γ ⊢[PRAAx] neg (p ≐ q))
    (mod4 : Γ ⊢[PRAAx] rem p (two*two) ≐ one) (hq' : Γ ⊢[PRAAx] signBit q p ≐ one) :
    Γ ⊢[PRAAx] noRoot p q :=
  noRoot_of_sign hp mod4 ((reciprocity_one_left hp hq odd ne mod4).eqTrans hq')

#print axioms noRoot_of_sign
#print axioms noRoot_reciprocal

end LeanProofs.IPRA.Algebra.PolynomialWords
