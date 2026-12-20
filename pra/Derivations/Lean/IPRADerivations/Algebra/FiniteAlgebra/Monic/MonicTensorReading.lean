import IPRADerivations.Algebra.PolynomialWords.MonicWordReading
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicTensor

/-!
# Read the generated tensor in a realized power basis

Read the actual quotient and remainder words as a polynomial
decomposition. Evaluating at the generator of the same monic
relation identifies every product used by the determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueAlgebra (readResidueVector)
open StandardEuclideanReading (eval_eqb)
open StandardArithmetic (eval_add eval_pw eval_zero holds_lt holds_le)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open HeckeColengthPackedMinor (modulus width read_digit)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthMonicTensor (monicPowerWord monicProductWord monic_product_table_at)
open HeckeColengthMonicArithmeticReading (residueWordPolynomial residue_word_polynomial_coeff_ge
  residue_word_polynomial_coeff_of_bound read_sum_coefficient read_product_word_polynomial_at
  eval_coef eval_one_le)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open Polynomial (coeff_X_pow coeff_add coeff_mul)
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 610000

variable {k : ℕ}

/-- Semantic polynomial decomposition of the exact coded long
division used to compute one product row. -/
theorem monic_power_word_decomposition (q d F : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue q e) (hF : termValue F e < (termValue q e)^termValue d e)
    (i j : Fin (termValue d e)) :
    let qv := termValue q e
    let dv := termValue d e
    let A := pw q (num i.val + num j.val)
    let Q := divQuot q d d F A
    let R := monicPowerWord q d F (num i.val) (num j.val)
    residueWordPolynomial qv dv (termValue R e) +
      residueWordPolynomial qv dv (termValue Q e) * residueMonicPolynomial qv dv (termValue F e) =
      Polynomial.X^(i.val+j.val) := by
  dsimp only
  let qv := termValue q e
  let dv := termValue d e
  let A := pw q (num i.val + num j.val)
  let Q := divQuot q d d F A
  let R := monicPowerWord q d F (num i.val) (num j.val)
  let B := fullWord q d F
  have qPos : 0 < qv := by omega
  have hi := i.isLt
  have hj := j.isLt
  have hI := (holds_lt (num i.val) d e).2 (by simpa only [eval_num] using i.isLt)
  have hJ := (holds_lt (num j.val) d e).2 (by simpa only [eval_num] using j.isLt)
  have hTwo : naturalTerms.Holds (le (num 2) q) e := (holds_le _ _ e).2 (by
    rw [eval_num]
    exact hq)
  have hF' : termValue F e < termValue (pw q d) e := by rwa [eval_pw]
  have hA : termValue A e < termValue (pw q (d+d)) e := by
    unfold A
    simp only [eval_pw, eval_add, eval_num]
    exact Nat.pow_lt_pow_right hq (by omega)
  have hnA : naturalTerms.Holds (lt A (pw q (d+d))) e := (holds_lt _ _ e).2 hA
  have hAread := (power_word_polynomial qv (dv+dv) (i.val+j.val) hq (by omega))
  have readA : residueWordPolynomial qv (dv+dv) (termValue A e) = Polynomial.X^(i.val+j.val) := by
    simpa only [A, eval_pw, eval_add, eval_num] using hAread
  have bA : termValue A e < qv^(dv+dv) := by simpa only [eval_pw, eval_add] using hA
  have bQ : termValue Q e < qv^dv := by
    have h := naturalTerms_sound
      (quot_lt (Γ := [le one q]) q d d F A Prf.hyp0) e (by simp [eval_one_le q e qPos])
    simpa only [eval_pw] using (holds_lt Q (pw q d) e).1 h
  have bR : termValue R e < qv^dv := by
    let Δ := [lt (num j.val) d, lt (num i.val) d, le (num 2) q]
    have h := naturalTerms_sound
      (HeckeColengthMonicTensor.monic_power_word_lt (Γ := Δ) q d F (num i.val) (num j.val)
        Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, hI, hJ, hTwo])
    simpa only [eval_pw] using (holds_lt R (pw q d) e).1 h
  have div : termValue (padd q (d+d) R (pmul q (d+d) Q B)) e = termValue A e := by
    let Δ := [lt A (pw q (d+d)), lt F (pw q d), le (num 2) q]
    exact naturalTerms_sound
      (long_division (Γ := Δ) q d d F A Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e
      (by simp [Δ, hTwo, hnA, (holds_lt _ _ e).2 hF'])
  rw [← readA]
  ext n
  rw [coeff_add]
  by_cases hn : n < dv+dv
  · have hN : termValue (num n : PTm k) e < termValue (d+d) e := by
      simpa only [eval_num, eval_add] using hn
    have same := read_sum_coefficient q (d+d) R (pmul q (d+d) Q B) (num n) e qPos hN
    rw [eval_coef _ _ _ e qPos, div, eval_coef _ _ _ e qPos, eval_num] at same
    rw [residue_word_polynomial_coeff_of_bound _ _ _ _ qPos bA,
      residue_word_polynomial_coeff_of_bound _ _ _ _ qPos bR]
    have product : (termValue (coef q (pmul q (d+d) Q B) (num n)) e : ZMod qv) =
        (residueWordPolynomial qv dv (termValue Q e) * residueMonicPolynomial qv dv (termValue F e)).coeff n := by
      simpa only [B, dv, full_word_polynomial q d F e hq hF, eval_num] using
        read_product_word_polynomial_at q (d+d) Q B (num n) dv (dv+1) e qPos hN bQ
          (full_word_bound q d F e hq hF)
    rw [product] at same
    exact same.symm
  · have hR0 : dv ≤ n := by omega
    rw [residue_word_polynomial_coeff_ge _ _ _ _ hR0,
      residue_word_polynomial_coeff_ge _ _ _ _ (by omega), _root_.zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    by_cases hlt : t < dv
    · have hHi : dv < n-t := by simp only [Finset.mem_range] at ht; omega
      rw [residueMonicPolynomial, coeff_add, coeff_X_pow, ite_eq_right (ne_of_gt hHi),
        residue_word_polynomial_coeff_ge _ _ _ _ hHi.le]
      simp
    · rw [residue_word_polynomial_coeff_ge _ _ _ _ (Nat.le_of_not_gt hlt)]
      simp

/-- The literal generated tensor gives the correct products of powers
of the shared generator in the realized residue algebra. -/
theorem monic_product_table_reads_powers {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (F : PTm k) (a : K)
    (hq : 1 < termValue (modulus P) e)
    (hF : termValue F e < (termValue (modulus P) e)^termValue (width P) e)
    (hRoot : Polynomial.eval₂ φ a
      (residueMonicPolynomial (termValue (modulus P) e) (termValue (width P) e) (termValue F e)) = 0)
    (i j : Fin (termValue (width P) e)) :
    let C := monicProductWord (modulus P) (width P) F
    a^i.val * a^j.val = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * a^l.val := by
  dsimp only
  let q := modulus P
  let d := width P
  let C := monicProductWord q d F
  let R := monicPowerWord q d F (num i.val) (num j.val)
  let f := residueMonicPolynomial (termValue q e) (termValue d e) (termValue F e)
  have split := monic_power_word_decomposition q d F e hq hF i j
  dsimp only at split
  have evaluated := congrArg (Polynomial.eval₂ φ a) split
  have hEval : Polynomial.eval₂ φ a
      (residueWordPolynomial (termValue q e) (termValue d e) (termValue R e)) = a^(i.val+j.val) := by
    change Polynomial.eval₂ φ a
      (residueWordPolynomial (termValue q e) (termValue d e) (termValue R e) + _ * f) = _ at evaluated
    have root : Polynomial.eval₂ φ a f = 0 := hRoot
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, root,
      Polynomial.eval₂_pow] using evaluated
  rw [← pow_add, ← hEval, residueWordPolynomial, Polynomial.eval₂_finsetSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval₂_monomial]
  have hi := (holds_lt (num i.val) d e).2 (by simpa only [eval_num] using i.isLt)
  have hj := (holds_lt (num j.val) d e).2 (by simpa only [eval_num] using j.isLt)
  have hl := (holds_lt (num l.val) d e).2 (by simpa only [eval_num] using l.isLt)
  have hQ : 0 < termValue q e := Nat.zero_lt_of_lt hq
  have hD : 0 < termValue d e := Nat.zero_lt_of_lt l.isLt
  let Δ := [lt (num l.val) d, lt (num j.val) d, lt (num i.val) d, le one d, le one q]
  have digitEq := naturalTerms_sound
    (monic_product_table_at (Γ := Δ) P F (num i.val) (num j.val) (num l.val)
      Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e
    (by simp [Δ, hi, hj, hl, eval_one_le q e hQ, eval_one_le d e hD])
  change termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e =
    termValue (digit q R (num l.val)) e at digitEq
  rw [digitEq, read_digit _ _ _ e hQ, eval_num]

variable {K : Type*} [CommRing K] {Γ : List (Fm PTm k)}

/-- Equal tensor codes give identical product expansions in any realized basis. -/
theorem read_product_table_congr (P : PTm k) {C C' : PTm k} (e : Fin k → ℕ)
    (h : Γ ⊢[PRAAx] C ≐ C') (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f e)
    (φ : ZMod (termValue (modulus P) e) →+* K) (basis : Fin (termValue (width P) e) → K)
    (i j : Fin (termValue (width P) e)) :
    (∑ l, φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) =
      ∑ l, φ (termValue (basisProductEntry (productTable P C') (num i.val) (num j.val) (num l.val)) e) * basis l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have eq : Γ ⊢[PRAAx]
      basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val) ≐
      basisProductEntry (productTable P C') (num i.val) (num j.val) (num l.val) := by
    ipra_congr (basisProductEntry (productTable (var 0) (var 1)) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl P, h, .eqRefl _, .eqRefl _, .eqRefl _]
  exact congrArg (fun n : ℕ => φ (n : ZMod (termValue (modulus P) e)) * basis l)
    (naturalTerms_sound eq e trueΓ)

/-- The vector with a single one in its constant position reads as one in every power basis. -/
theorem read_unit_in_power_basis {q : PTm k} (e : Fin k → ℕ) (φ : ZMod (termValue q e) →+* K)
    (U d : PTm k) (a : K) (hd : 0 < termValue d e) (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f e)
    (digits : ∀ i, lt i d :: Γ ⊢[PRAAx] entry U i ≐ eqb i zero) :
    readResidueVector φ U d (fun i => a^i.val) = 1 := by
  have read (l : Fin (termValue d e)) : termValue (entry U (num l.val)) e =
      if l.val = 0 then 1 else 0 := by
    have h : termValue (entry U (num l.val)) e = termValue (eqb (num l.val) zero) e :=
      naturalTerms_sound (digits (num l.val)) e (by
        simp only [List.forall_mem_cons, holds_lt, eval_num]
        exact ⟨l.isLt, trueΓ⟩)
    rw [h, eval_eqb, eval_num, eval_zero]
  unfold readResidueVector
  simp_rw [read]
  let i₀ : Fin (termValue d e) := ⟨0, hd⟩
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro l _ different
    have ne : l.val ≠ 0 := fun h => different (Fin.ext h)
    simp [ne]
  · simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading
