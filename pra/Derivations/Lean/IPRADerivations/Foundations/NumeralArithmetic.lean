import IPRADerivations.Foundations.NumeralPrimes
import Mathlib.Data.Nat.Prime.Basic

/-! # Arithmetic and primality certificates for fixed numerals

Transfer a remainder computation and a Lean primality proof to
derivations in an arbitrary iPRA context. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NumeralPrimes

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dmu)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Distinct numerals are different. -/
theorem num_ne {a b : ℕ} (h : a ≠ b) (e : Γ ⊢[PRAAx] (num a : PTm n) ≐ num b) : Γ ⊢[PRAAx] Fm.bot := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact lt_irrefl (num b) _ (lt_congr e (.eqRefl _) (num_lt hlt))
  · exact lt_irrefl (num b) _ (lt_congr (.eqRefl _) e (num_lt hgt))

theorem num_addition (r s : ℕ) : Γ ⊢[PRAAx] num r + num s ≐ (num (r+s) : PTm n) := by
  apply deriveNat
  ipra_simps
  exact (Nat.cast_add r s).symm

theorem num_factor {b d k : ℕ} (e : b = d*k) : Γ ⊢[PRAAx] (num b : PTm n) ≐ num d * num k := by
  rw [e]
  exact (num_mul d k).eqSymm

theorem num_remainder (a b : ℕ) (hb : 1 ≤ b) :
    Γ ⊢[PRAAx] rem (num a : PTm n) (num b) ≐ num (a % b) := by
  have step : Γ ⊢[PRAAx] (num a : PTm n) ≐ num b * num (a / b) + num (a % b) := by
    refine Prf.eqSymm ((congrAdd (num_mul _ _) (.eqRefl _)).eqTrans ?_)
    refine (num_addition _ _).eqTrans ?_
    rw [Nat.div_add_mod]
    exact .eqRefl _
  exact (dmu (num_pos hb) step (num_lt (Nat.mod_lt _ hb))).andE₂

/-- A residue class modulo `M = d·k` determines the class modulo `d`. -/
theorem class_reduction {p : PTm n} {M r d k : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (factor : M = d*k)
    (hr : Γ ⊢[PRAAx] rem p (num M) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num d) ≐ num (r % d) :=
  (Division.rem_rem_of_mul (num_pos hd) (num_pos hM) (num_factor factor)).eqSymm.eqTrans
    ((congrAp2 remF hr (.eqRefl _)).eqTrans (num_remainder r d hd))

theorem num_prime {p : ℕ} (hp : p.Prime) : Γ ⊢[PRAAx] prime (num p : PTm n) := by
  have h := hp.two_le
  refine prime_num p (p-1) h ?_ ?_
  · rw [Nat.sub_add_cancel hp.pos]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p from h) hp.pos
  · intro j hj hj' hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega

#print axioms num_ne
#print axioms num_addition
#print axioms num_factor
#print axioms num_remainder
#print axioms class_reduction
#print axioms num_prime

end LeanProofs.IPRA.Foundations.NumeralPrimes
