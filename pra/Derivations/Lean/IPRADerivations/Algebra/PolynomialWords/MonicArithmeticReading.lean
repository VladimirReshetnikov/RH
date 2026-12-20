import IPRADerivations.Foundations.StandardModel.RadixWords
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.Algebra.PolynomialWords.PolyOps
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

/-!
# Coefficient arithmetic of bounded polynomial words

The natural digits of the long-division words are coefficients
over the residue ring of their radix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicArithmeticReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_inst2 eval_sumF eval_rem eval_succ eval_add eval_mul
  eval_monus holds_lt holds_le)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num eval_one)
open LeanProofs.IPRA.Foundations.RadixWords (eval_digit)
open Polynomial (monomial coeff_monomial coeff_mul)
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ}

theorem eval_coef (q A j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (coef q A j) e = (termValue A e / (termValue q e)^termValue j e) % termValue q e :=
  eval_digit q A j e hq

theorem eval_one_le (q : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    naturalTerms.Holds (le one q) e :=
  (holds_le one q e).2 (by rw [eval_one]; exact hq)

/-- A live coefficient equation modulo the radix gives equality in its residue ring. -/
private theorem read_coefficient_mod {q N j x y : PTm k} (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e)
    (proof : [lt j N, le one q] ⊢[PRAAx] x ≐ rem y q) :
    (termValue x e : ZMod (termValue q e)) = (termValue y e : ZMod (termValue q e)) := by
  have eq : termValue x e = termValue (rem y q) e :=
    naturalTerms_sound proof e (by simp [(holds_lt j N e).2 hj, eval_one_le q e hq])
  rw [eq, eval_rem _ _ e hq, ZMod.natCast_mod]

private theorem eval_convolution (q A B j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (conv q A B j) e =
      ∑ i ∈ Finset.range (termValue j e + 1),
        ((termValue A e / (termValue q e)^i) % termValue q e) *
          ((termValue B e / (termValue q e)^(termValue j e-i)) % termValue q e) := by
  unfold conv
  rw [eval_sumF, eval_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← eval_num i e, ← eval_inst2, StandardArithmetic.eval_eq e (conv_term (Γ := []) q A B j (num i))]
  rw [eval_mul, eval_coef _ _ _ e hq, eval_coef _ _ _ e hq, eval_monus, eval_num]

/-- Reading the coded product at a live coefficient gives the
convolution of residues in the same base ring. -/
theorem read_product_coefficient (q N A B j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e) :
    (termValue (coef q (pmul q N A B) j) e : ZMod (termValue q e)) =
      ∑ i ∈ Finset.range (termValue j e+1),
        (((termValue A e / (termValue q e)^i) % termValue q e : ℕ) : ZMod (termValue q e)) *
         (((termValue B e / (termValue q e)^(termValue j e-i)) % termValue q e : ℕ) : ZMod (termValue q e)) := by
  rw [read_coefficient_mod e hq hj
    (pmul_coef (Γ := [lt j N, le one q]) q N A B Prf.hyp0.wk Prf.hyp0),
    eval_convolution _ _ _ _ e hq]
  simp only [Nat.cast_sum, Nat.cast_mul]

/-- Reading the coded sum at a live coefficient gives addition
in the same base ring. -/
theorem read_sum_coefficient (q N A B j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e) :
    (termValue (coef q (padd q N A B) j) e : ZMod (termValue q e)) =
      (termValue (coef q A j) e : ZMod (termValue q e)) + (termValue (coef q B j) e : ZMod (termValue q e)) := by
  rw [read_coefficient_mod e hq hj
    (padd_coef (Γ := [lt j N, le one q]) q N A B Prf.hyp0.wk Prf.hyp0), eval_add, Nat.cast_add]

/-- Interpret a bounded base word as a polynomial over the finite
scalar ring, in the native least-significant-coefficient order. -/
noncomputable def residueWordPolynomial (q N A : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range N, monomial i (((A / q^i) % q : ℕ) : ZMod q)

theorem residue_word_polynomial_coeff (q N A i : ℕ) :
    (residueWordPolynomial q N A).coeff i = if i < N then ((A / q^i) % q : ℕ) else 0 := by
  classical
  simp [residueWordPolynomial, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']

theorem residue_word_polynomial_coeff_of_bound (q N A i : ℕ)
    (hq : 0 < q) (hA : A < q^N) :
    (residueWordPolynomial q N A).coeff i = ((A / q^i) % q : ℕ) := by
  rw [residue_word_polynomial_coeff]
  split_ifs with hi
  · rfl
  · have hd : A < q^i :=
      hA.trans_le (Nat.pow_le_pow_right hq (Nat.le_of_not_gt hi))
    rw [Nat.div_eq_of_lt hd, Nat.zero_mod, Nat.cast_zero]

/-- The read-back coefficient is zero beyond the finite word. -/
theorem residue_word_polynomial_coeff_ge (q N A i : ℕ) (hi : N ≤ i) :
    (residueWordPolynomial q N A).coeff i = 0 := by
  rw [residue_word_polynomial_coeff, ite_eq_right (not_lt_of_ge hi), Nat.cast_zero]

/-- Both sides of the coded convolution are exact at the live
coefficient when the source operands are bounded words. -/
theorem read_product_word_polynomial_at (q N A B j : PTm k) (aWidth bWidth : ℕ) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e)
    (hA : termValue A e < (termValue q e)^aWidth) (hB : termValue B e < (termValue q e)^bWidth) :
    (termValue (coef q (pmul q N A B) j) e : ZMod (termValue q e)) =
      (residueWordPolynomial (termValue q e) aWidth (termValue A e) *
        residueWordPolynomial (termValue q e) bWidth (termValue B e)).coeff (termValue j e) := by
  rw [read_product_coefficient q N A B j e hq hj, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [residue_word_polynomial_coeff_of_bound _ _ _ _ hq hA,
    residue_word_polynomial_coeff_of_bound _ _ _ _ hq hB]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicArithmeticReading
