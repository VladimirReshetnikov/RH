import IPRADerivations.DiophantineNumberTheory.LinearDiophantine
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-!
# Linear congruences: solvability

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, Theorem
`el:linearcong`, first assertion: for `m > 0` and `g = gcd(a, m)`, the congruence `a x ≡ b (mod m)` is solvable
exactly when `g ∣ b`.

A congruence is an equality of remainders. Necessity also holds at zero, for both `a` and `m`.

* **`congruence_necessary`**: `a x ≡ b (mod m)` gives `gcd(a, m) ∣ b`;
* **`congruence_solvable`**: if `gcd(a, m) ∣ b`, one of two explicit numbers solves the congruence: with the
  Bézout coefficient `S` of `a` and `q = b / gcd(a, m)`, either `x = S q` (when the Bézout identity has the sign
  `S a − T m = g`) or `x = (m − 1) S q` (when it has the sign `T m − S a = g`, so that `−S q` is the solution).

The count of the solutions (`g` representatives in `[0, m)`) is not derived; the unit case `g = 1` with
uniqueness is `PowerResidue.res_spec`, `res_unique`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.LinearDiophantine (linear_solution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Necessity -/

theorem cross_alg {A m b q1 q2 r1 r2 : PTm n} (d1 : Γ ⊢[PRAAx] A ≐ m * q1 + r1)
    (d2 : Γ ⊢[PRAAx] b ≐ m * q2 + r2) (h : Γ ⊢[PRAAx] r1 ≐ r2) : Γ ⊢[PRAAx] A + m * q2 ≐ b + m * q1 := by
  ipra_lc natEq d1 - natEq d2 + natEq h

/-- Reduce modulo the gcd, which divides both the modulus and the left side. -/
theorem congruence_necessary_all {a m b x : PTm n}
    (h : Γ ⊢[PRAAx] rem (a * x) m ≐ rem b m) : Γ ⊢[PRAAx] dvd (gcd a m) b := by
  have d := Gcd.gcd_dvd_all (Γ := Γ) a m
  exact (rem_congr_of_dvd d.andE₂ h.eqSymm).eqTrans (dvd_mul_all x d.andE₁)

/-- `a x ≡ b (mod m)` gives `gcd(a, m) ∣ b`. -/
theorem congruence_necessary {a m b x : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] rem (a * x) m ≐ rem b m) :
    Γ ⊢[PRAAx] dvd (gcd a m) b :=
  let _ := ha
  let _ := hm
  congruence_necessary_all h

/-! ## The solution -/

theorem neg_alg {a m b pm X Y : PTm n} (e : Γ ⊢[PRAAx] m * Y ≐ b + a * X) (hm : Γ ⊢[PRAAx] m ≐ succ pm) :
    Γ ⊢[PRAAx] a * (pm * X) + m * Y ≐ m * (a * X) + b := by
  ipra_lc natEq e - 𝔞 a * 𝔞 X * natEq hm

/-- `a X = b + m Y` gives `a X ≡ b (mod m)`. -/
theorem sol_pos {a m b X Y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (e : Γ ⊢[PRAAx] a * X ≐ b + m * Y) :
    Γ ⊢[PRAAx] rem (a * X) m ≐ rem b m :=
  (congrAp2 remF (e.eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans (rem_add_mul hm Y b)

/-- `m Y = b + a X` gives `a · ((m − 1) X) ≡ b (mod m)`. -/
theorem sol_neg {a m b X Y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (e : Γ ⊢[PRAAx] m * Y ≐ b + a * X) :
    Γ ⊢[PRAAx] rem (a * (pred m * X)) m ≐ rem b m :=
  (rem_add_mul hm Y (a * (pred m * X))).eqSymm.eqTrans
    ((congrAp2 remF ((add_comm _ _).eqTrans (neg_alg e hm)) (.eqRefl _)).eqTrans (rem_add_mul hm (a * X) b))

/-- **Solvability**: if `gcd(a, m) ∣ b`, then `x = S q` or `x = (m − 1) S q` solves `a x ≡ b (mod m)`, where `S`
is the Bézout coefficient of `a` and `q = b / gcd(a, m)`. -/
theorem congruence_solvable {a m b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hd : Γ ⊢[PRAAx] dvd (gcd a m) b) :
    Γ ⊢[PRAAx]
      (rem (a * (Bezout.cur one zero (succ m) a m * quo b (gcd a m))) m ≐ rem b m) ⋎
      (rem (a * (pred m * (Bezout.cur one zero (succ m) a m * quo b (gcd a m)))) m ≐ rem b m) := by
  refine .orE (linear_solution ha hd) ?_ ?_
  · exact .orI₁ (sol_pos hm.wk Prf.hyp0)
  · exact .orI₂ (sol_neg hm.wk Prf.hyp0)

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
