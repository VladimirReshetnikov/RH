import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.Foundations.RuntimePermutationWords
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Reading bounded radix words

Digits are ordered from the least significant position. A leading one at
position d leaves the lower d digits unchanged.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RadixWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic (eval_pw eval_quo eval_rem)
open RuntimePermutationWords (digit)

theorem eval_digit {k : ℕ} (q W i : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (digit q W i) e = (termValue W e / (termValue q e)^(termValue i e)) % termValue q e := by
  rw [digit, eval_rem _ _ _ hq, eval_quo _ _ _ (by rw [eval_pw]; exact Nat.pow_pos hq), eval_pw]

theorem add_pow_lt {q d W : ℕ} (hq : 1 < q) (hW : W < q^d) :
    W + q^d < q^(d+1) := by
  rw [pow_succ]
  exact (Nat.add_lt_add_right hW _).trans_le (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hq)

/-- Appending a leading one changes exactly its own digit. -/
theorem digit_add_pow {q d W : ℕ} (hq : 1 < q) (hW : W < q^d) (i : ℕ) :
    ((W + q^d) / q^i) % q = (if i = d then 1 else 0) + (W / q^i) % q := by
  have pos := Nat.zero_lt_of_lt hq
  have div (hi : i ≤ d) : (W + q^d) / q^i = W / q^i + q^(d-i) := by
    rw [show q^d = q^i * q^(d-i) by rw [← pow_add, Nat.add_sub_of_le hi],
      Nat.add_mul_div_left _ _ (Nat.pow_pos pos)]
  rcases lt_trichotomy i d with hi | rfl | hi
  · have dvd : q ∣ q^(d-i) := dvd_pow_self q (by omega)
    rw [div hi.le, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod,
      ite_eq_right (ne_of_lt hi), Nat.zero_add]
  · rw [div le_rfl, Nat.div_eq_of_lt hW, Nat.sub_self, pow_zero, Nat.zero_add,
      Nat.mod_eq_of_lt hq, ite_eq_left rfl, Nat.zero_mod, Nat.add_zero]
  · have bound := (add_pow_lt hq hW).trans_le (Nat.pow_le_pow_right pos hi)
    rw [Nat.div_eq_of_lt bound, Nat.div_eq_of_lt (hW.trans_le (Nat.pow_le_pow_right pos hi.le)),
      ite_eq_right (ne_of_gt hi), Nat.zero_add]

/-- Read the indexed digit of a bounded list in ordinary radix notation. -/
theorem digits_of_list (b : ℕ) (hb : 1 < b) (xs : List ℕ) (j : ℕ) (hj : j < xs.length)
    (hd : ∀ x ∈ xs, x < b) :
    (Nat.ofDigits b xs / b ^ j) % b = xs[j] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by omega) xs hd, Nat.ofDigits_mod_eq_head!]
  have hdrop : 0 < (xs.drop j).length := by simp only [List.length_drop]; omega
  rw [List.head!_eq_getElem!, getElem!_pos (xs.drop j) 0 hdrop, List.getElem_drop]
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (hd _ (List.getElem_mem hj))

/-- A bounded radix word is determined by all its live digits. -/
theorem word_eq_of_digits {q N a b : ℕ} (hq : 0 < q) (ha : a < q^N) (hb : b < q^N)
    (h : ∀ i : Fin N, (a / q^i.val) % q = (b / q^i.val) % q) : a = b := by
  induction N generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ N ih =>
    have qa : a / q < q^N := (Nat.div_lt_iff_lt_mul hq).2 (by simpa only [pow_succ] using ha)
    have qb : b / q < q^N := (Nat.div_lt_iff_lt_mul hq).2 (by simpa only [pow_succ] using hb)
    have qEq := ih qa qb (fun i => by
      simpa only [Nat.div_div_eq_div_mul, Fin.val_succ, pow_succ, Nat.mul_comm q _] using h i.succ)
    have mEq : a % q = b % q := by simpa using h 0
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div _ _).symm
      _ = b % q + q * (b / q) := by rw [mEq, qEq]
      _ = b := Nat.mod_add_div _ _

end LeanProofs.IPRA.Foundations.RadixWords
