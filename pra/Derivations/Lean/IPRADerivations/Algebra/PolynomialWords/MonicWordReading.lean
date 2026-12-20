import IPRADerivations.Algebra.PolynomialWords.MonicArithmeticReading
import IPRADerivations.Algebra.PolynomialWords.PolyMonomial

/-!
# The polynomial represented by appending a leading one

Appending a digit in the next free position adds a single monomial.
This reads both monic divisor words and the powers used as dividends.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.RadixWords (add_pow_lt digit_add_pow)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num eval_one)
open StandardArithmetic (eval_add eval_mul eval_pw)
open HeckeColengthMonicArithmeticReading (eval_coef residueWordPolynomial residue_word_polynomial_coeff_of_bound)
open Polynomial (coeff_add coeff_X_pow)
open scoped Polynomial

set_option autoImplicit false

variable {k : ℕ}

/-- The monic polynomial described by the lower coefficient word. -/
noncomputable def residueMonicPolynomial (q d F : ℕ) : (ZMod q)[X] :=
  Polynomial.X^d + residueWordPolynomial q d F

theorem residue_word_polynomial_add_pow (q d N W : ℕ) (hq : 1 < q) (hW : W < q^d) (hd : d < N) :
    residueWordPolynomial q N (W + q^d) = residueMonicPolynomial q d W := by
  have pos := Nat.zero_lt_of_lt hq
  have bound : W + q^d < q^N := (add_pow_lt hq hW).trans_le (Nat.pow_le_pow_right pos hd)
  ext i
  rw [residue_word_polynomial_coeff_of_bound _ _ _ _ pos bound, residueMonicPolynomial,
    coeff_add, coeff_X_pow, residue_word_polynomial_coeff_of_bound _ _ _ _ pos hW,
    digit_add_pow hq hW, Nat.cast_add]
  split_ifs <;> simp

private theorem eval_full_word (p d W : PTm k) (e : Fin k → ℕ) :
    termValue (fullWord p d W) e = termValue W e + (termValue p e)^termValue d e := by
  change termValue (W + one * pw p d) e = _
  rw [eval_add, eval_mul, eval_one, eval_pw, Nat.one_mul]

theorem full_word_bound (p d W : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hW : termValue W e < (termValue p e)^termValue d e) :
    termValue (fullWord p d W) e < (termValue p e)^(termValue d e+1) := by
  rw [eval_full_word]
  exact add_pow_lt hp hW

theorem full_word_polynomial (p d W : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hW : termValue W e < (termValue p e)^termValue d e) :
    residueWordPolynomial (termValue p e) (termValue d e+1) (termValue (fullWord p d W) e) =
      residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e) := by
  rw [eval_full_word]
  exact residue_word_polynomial_add_pow _ _ _ _ hp hW (Nat.lt_succ_self _)

theorem read_full_monic_coefficient (q d F : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue q e) (hF : termValue F e < termValue (pw q d) e) (j : ℕ) :
    (termValue (coef q (fullWord q d F) (num j)) e : ZMod (termValue q e)) =
      (residueMonicPolynomial (termValue q e) (termValue d e) (termValue F e)).coeff j := by
  have pos := Nat.zero_lt_of_lt hq
  rw [eval_pw] at hF
  rw [eval_coef _ _ _ e pos, eval_num, ← full_word_polynomial q d F e hq hF,
    residue_word_polynomial_coeff_of_bound _ _ _ _ pos (full_word_bound q d F e hq hF)]

theorem power_word_polynomial (q d a : ℕ) (hq : 1 < q) (ha : a < d) :
    residueWordPolynomial q d (q^a) = Polynomial.X^a := by
  have h := residue_word_polynomial_add_pow q a d 0 hq (Nat.pow_pos (Nat.zero_lt_of_lt hq)) ha
  simpa [residueMonicPolynomial, residueWordPolynomial] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading
