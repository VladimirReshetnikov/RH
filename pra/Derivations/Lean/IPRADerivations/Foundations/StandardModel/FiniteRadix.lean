import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Finite vectors of radix digits

The least significant digit comes first. The size and lookup formulas
also hold for base one, when every admissible digit is zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RadixWords

open scoped BigOperators

/-- Read the indexed digit of a bounded list in ordinary radix notation. -/
theorem digits_of_list (b : ℕ) (hb : 1 < b) (xs : List ℕ) (j : ℕ) (hj : j < xs.length)
    (hd : ∀ x ∈ xs, x < b) :
    (Nat.ofDigits b xs / b ^ j) % b = xs[j] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by omega) xs hd, Nat.ofDigits_mod_eq_head!]
  have hdrop : 0 < (xs.drop j).length := by simp only [List.length_drop]; omega
  rw [List.head!_eq_getElem!, getElem!_pos (xs.drop j) 0 hdrop, List.getElem_drop]
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (hd _ (List.getElem_mem hj))

theorem digits_sum (b : ℕ) {N : ℕ} (f : Fin N → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin N, f i * b ^ (i : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ac_rfl

/-- Encoding a vector of bounded digits preserves both its width and each digit. -/
theorem ofFn_digits {b n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i < b) :
    Nat.ofDigits b (List.ofFn d) < b ^ n ∧
      ∀ i : Fin n, Nat.ofDigits b (List.ofFn d) / b ^ i.val % b = d i := by
  let f (i : Fin n) : Fin b := ⟨d i, hd i⟩
  rw [digits_sum]
  exact ⟨(finFunctionFinEquiv f).isLt,
    fun i => congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)⟩

end LeanProofs.IPRA.Foundations.RadixWords
