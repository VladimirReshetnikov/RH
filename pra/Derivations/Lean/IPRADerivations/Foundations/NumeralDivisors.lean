import Mathlib.Data.Nat.Prime.Basic
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Foundations.NumeralPrimes

/-! # Splitting a failed coprimality test at a fixed positive modulus

Only the modulus is external. The tested term and the conclusion can
depend on every object-language variable. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NumeralPrimes

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem num_dvd {a b : ℕ} (ha : 1 ≤ a) (d : a ∣ b) :
    Γ ⊢[PRAAx] dvd (num a : PTm n) (num b) := by
  obtain ⟨c,rfl⟩ := d
  cases a with
  | zero => omega
  | succ a => exact dvd_of_eq (num_mul (a+1) c).eqSymm

theorem nonunit_prime_cases {m : ℕ} (hm : 1 ≤ m) {h : PTm n} {φ : Fm PTm n}
    (bad : Γ ⊢[PRAAx] neg (gcd h (num m) ≐ one))
    (cases : ∀ p : ℕ, p.Prime → p ∣ m → (Γ ⊢[PRAAx] dvd (num p) h ⟶ φ)) :
    Γ ⊢[PRAAx] φ := by
  let g := gcd h (num m)
  have pos := num_pos (Γ := Γ) hm
  have hg := Euler.gcd_positive_of_right (a := h) pos
  have both := gcd_dvd_at hg
  have right := (congrAp2 remF (.eqRefl (num m)) hg.eqSymm).eqTrans both.andE₂
  have bound := le_congr hg.eqSymm (.eqRefl _) (dvd_le right pos)
  refine BoundedDecision.cases_num m bound (fun j _ => .impI ?_)
  have eq : ((g ≐ num j) :: Γ) ⊢[PRAAx] g ≐ num j := .hyp0
  match j with
  | 0 => exact lt_zero_absurd _ (le_congr (.eqRefl _) eq (Common.one_le_of_pos hg.wk))
  | 1 => exact .botE _ (bad.wk.impE eq)
  | j+2 =>
    by_cases divides : j+2 ∣ m
    · obtain ⟨p,prime,dp⟩ := Nat.exists_prime_and_dvd (n := j+2) (by omega)
      have step := cases p prime (Nat.dvd_trans dp divides)
      have src := (congrAp2 remF (.eqRefl h) eq.eqSymm).eqTrans both.andE₁.wk
      have d := num_dvd (Γ := Γ) prime.pos dp
      cases p with
      | zero => exact absurd prime Nat.not_prime_zero
      | succ p => exact step.wk.impE (Primes.dvd_trans d.wk src)
    · exact .botE _ (not_dvd_num m (j+2) (by omega)
        (fun e => divides (Nat.dvd_of_mod_eq_zero e)) eq both.andE₂.wk)

#print axioms num_dvd
#print axioms nonunit_prime_cases

end LeanProofs.IPRA.Foundations.NumeralPrimes
