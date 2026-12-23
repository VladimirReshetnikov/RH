import IPRADerivations.Algebra.PolynomialWords.RootlessNonresidue
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeResidues
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares

/-! # Rootless quadratics from the negative part of a prime character

For d prime and seven modulo eight, the character at two is positive.
This lets the negative character test supply the parity needed for reciprocity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (odd_of_prime_ne_two)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (sign_eq)
open Primes (prime)
open TwistPrimeResidues (half_at_class half_odd_at_class two_parts_at_class)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d : PTm n}

theorem noRoot_of_quadM (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] prime d)
    (op : Γ ⊢[PRAAx] par p ≐ one) (od : Γ ⊢[PRAAx] par d ≐ one)
    (halfOdd : Γ ⊢[PRAAx] par (half d) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ d)) (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one) :
    Γ ⊢[PRAAx] noRoot p d := by
  rw [inst2_quadM] at inert
  ipra_rw [eqb_of_eq (Gcd.gcd_distinct_primes hp hd ne),one_mul] at inert
  exact noRoot_of_nonresidue hp hd op od halfOdd ne ((sign_eq d p).eqTrans inert)

theorem odd_of_quadM_at_seven (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one) :
    Γ ⊢[PRAAx] par p ≐ one := by
  have atTwo := (JacobiCharacter.prime_parts d two hd).andE₂.eqSymm.eqTrans
    (two_parts_at_class d hd res).andE₂
  apply odd_of_prime_ne_two hp
  ipra_enter [same] with [inert,atTwo]
  exact Mobius.one_ne_zero'.impE
    (inert.eqSymm.eqTrans ((congrInst2 quadM same (.eqRefl d)).eqTrans atTwo))

theorem noRoot_of_quadM_at_seven (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (ne : Γ ⊢[PRAAx] neg (p ≐ d)) (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one) :
    Γ ⊢[PRAAx] noRoot p d :=
  noRoot_of_quadM hp hd (odd_of_quadM_at_seven hp hd res inert)
    (half_at_class d res).andE₂ (half_odd_at_class d res) ne inert

#print axioms noRoot_of_quadM
#print axioms odd_of_quadM_at_seven
#print axioms noRoot_of_quadM_at_seven

end LeanProofs.IPRA.Algebra.PolynomialWords
