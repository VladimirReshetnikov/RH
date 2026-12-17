import IPRADerivations.Algebra.PolynomialWords.QuadraticSplitting
import Mathlib.Tactic.NormNum.Prime

/-! # The splitting law at a numeral discriminant

`RootlessNonresidue` and `QuadraticSplitting` state the splitting law of
`X² + q` for a prime `q ≡ 3 (mod 4)` given by a term, with its primality and its
two parities as hypotheses. For a numeral `q` these follow from `q.Prime` and
`q % 4 = 3` (`numeral_class_three`), so the law reads, for an odd prime `p`
given by a term and different from `q`:

* `neg_sign_numeral`: `signBit p ((p − 1) q) = signBit q p`;
* `noRoot_numeral_nonresidue`: `X² + q` has no root modulo `p` if `p` is a nonsquare modulo `q`;
* `root_numeral_residue`: some `x < p` has `p ∣ x² + q` if `p` is a square modulo `q`.

The three statements are instantiated at `q = 9239`, a prime `≡ 3 (mod 4)`. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes
open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticReciprocityGoal (signBit)
open TwoSquaresObstruction (parities_three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A numeral prime `q ≡ 3 (mod 4)` is a prime of the calculus with `q` and `(q − 1)/2` odd. -/
theorem numeral_class_three {q : ℕ} (hq : q.Prime) (q3 : q % 4 = 3) :
    Γ ⊢[PRAAx] prime (num q : PTm n) ⋏ ((par (num q : PTm n) ≐ one) ⋏ (par (half (num q : PTm n)) ≐ one)) := by
  have m4 : Γ ⊢[PRAAx] rem (num q : PTm n) (two * two) ≐ succ two := by
    have h := num_remainder (Γ := Γ) (n := n) q 4 (by decide)
    rw [q3] at h
    exact (congrAp2 remF (.eqRefl _) (num_mul 2 2)).eqTrans h
  exact .andI (num_prime hq) (parities_three m4)

/-- `(−q/p) = (p/q)` at a numeral prime `q ≡ 3 (mod 4)`. -/
theorem neg_sign_numeral {p : PTm n} {q : ℕ} (hq : q.Prime) (q3 : q % 4 = 3)
    (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one) (ne : Γ ⊢[PRAAx] neg (p ≐ num q)) :
    Γ ⊢[PRAAx] signBit p (pred p * num q) ≐ signBit (num q) p :=
  have c := numeral_class_three (Γ := Γ) (n := n) hq q3
  neg_sign_reciprocal hp c.andE₁ op c.andE₂.andE₁ c.andE₂.andE₂ ne

/-- `X² + q` has no root modulo an odd prime `p ≠ q` that is a nonsquare modulo the numeral prime
`q ≡ 3 (mod 4)`. -/
theorem noRoot_numeral_nonresidue {p : PTm n} {q : ℕ} (hq : q.Prime) (q3 : q % 4 = 3)
    (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one) (ne : Γ ⊢[PRAAx] neg (p ≐ num q))
    (hs : Γ ⊢[PRAAx] signBit (num q) p ≐ one) : Γ ⊢[PRAAx] noRoot p (num q) :=
  have c := numeral_class_three (Γ := Γ) (n := n) hq q3
  noRoot_of_nonresidue hp c.andE₁ op c.andE₂.andE₁ c.andE₂.andE₂ ne hs

/-- A root of `X² + q` modulo an odd prime `p ≠ q` that is a square modulo the numeral prime
`q ≡ 3 (mod 4)`. -/
theorem root_numeral_residue {p : PTm n} {q : ℕ} (hq : q.Prime) (q3 : q % 4 = 3)
    (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one) (ne : Γ ⊢[PRAAx] neg (p ≐ num q))
    (hs : Γ ⊢[PRAAx] signBit (num q) p ≐ zero) :
    ∃ x : PTm n, Γ ⊢[PRAAx] lt x p ⋏ (rem (x * x + num q) p ≐ zero) :=
  have c := numeral_class_three (Γ := Γ) (n := n) hq q3
  root_of_residue hp c.andE₁ op c.andE₂.andE₁ c.andE₂.andE₂ ne hs

/-- `9239` is prime. -/
theorem nat_prime_9239 : Nat.Prime 9239 := by norm_num

/-- At an odd prime `p ≠ 9239` that is a nonsquare modulo `9239`, `X² + 9239` has no root. -/
theorem noRoot_9239 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ num 9239)) (hs : Γ ⊢[PRAAx] signBit (num 9239) p ≐ one) :
    Γ ⊢[PRAAx] noRoot p (num 9239) :=
  noRoot_numeral_nonresidue nat_prime_9239 (by decide) hp op ne hs

/-- At an odd prime `p ≠ 9239` that is a square modulo `9239`, some `x < p` has `p ∣ x² + 9239`. -/
theorem root_9239 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ num 9239)) (hs : Γ ⊢[PRAAx] signBit (num 9239) p ≐ zero) :
    ∃ x : PTm n, Γ ⊢[PRAAx] lt x p ⋏ (rem (x * x + num 9239) p ≐ zero) :=
  root_numeral_residue nat_prime_9239 (by decide) hp op ne hs

#print axioms numeral_class_three
#print axioms neg_sign_numeral
#print axioms noRoot_numeral_nonresidue
#print axioms root_numeral_residue
#print axioms nat_prime_9239
#print axioms noRoot_9239
#print axioms root_9239

end LeanProofs.IPRA.Algebra.PolynomialWords
