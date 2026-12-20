import IPRADerivations.Core.Integers
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite sums and alternating signs of signed integer terms

The length is a Lean natural number. Evaluating these terms commutes with
summation over `Fin k` and multiplication by a power of `-1`. -/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ZT

/-- `∑ i, f i` for integer terms. -/
def sumFin : {k : ℕ} → (Fin k → ZT n) → ZT n
  | 0, _ => natLit 0
  | k + 1, f => f 0 + sumFin fun i : Fin k => f i.succ

@[simp] theorem toZ_sumFin : {k : ℕ} → (f : Fin k → ZT n) →
    toZ Γ (sumFin f) = ∑ i, toZ Γ (f i)
  | 0, f => by simp [sumFin]
  | k + 1, f => by rw [sumFin, toZ_add, toZ_sumFin, Fin.sum_univ_succ]

/-- `(-1)ʲ x`. -/
def signPow (j : ℕ) (x : ZT n) : ZT n := if Even j then x else -x

@[simp] theorem toZ_signPow (j : ℕ) (x : ZT n) : toZ Γ (signPow j x) = (-1) ^ j * toZ Γ x := by
  unfold signPow
  split_ifs with h
  · simp [h.neg_one_pow]
  · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow]

end ZT

end LeanProofs.IPRA
