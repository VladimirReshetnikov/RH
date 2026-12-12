import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Standard interpretation of the actual root weights

The standard natural-number model reads the two object-theory root tests
as the endpoints of a dyadic enclosure for `n ^ (−a/b)`. The same real
power occurs in the terms of Mathlib's Dirichlet L-series at `a/b`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RootWeightReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open StandardArithmetic (holds_le eval_pw eval_mul eval_succ eval_var eval_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm BigOperators Topology

/-- The ordinary natural-number evaluation of the original root-weight term. -/
def weight (K a b n : Nat) : Nat :=
  termValue (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) ![K, a, b, n]

private theorem weight_spec (K a b n : Nat) (hb : 0 < b) :
    let w := weight K a b n
    w ≤ 2 ^ K ∧ w ^ b * n ^ a ≤ 2 ^ (K * b) ∧
      (w < 2 ^ K → 2 ^ (K * b) < (w + 1) ^ b * n ^ a) := by
  let e : Fin 4 → Nat := ![K, a, b, n]
  let T := rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)
  have cap := (holds_le _ _ e).1 (naturalTerms_sound (rw_le (Γ := []) (var 0) (var 1) (var 2) (var 3)) e (by simp))
  have lower := (holds_le _ _ e).1 (naturalTerms_sound
    (rw_spec_le (var 0) (var 1) (var 2) (var 3) (Prf.hyp0 : [le one (var 2)] ⊢[PRAAx] _)) e
    (fun _ hx => by simp only [List.mem_singleton] at hx; subst hx; exact (holds_le _ _ e).2 hb))
  have upper := naturalTerms_sound (.impI (rw_spec_gt (Γ := [lt T (pw two (var 0))])
    (var 0) (var 1) (var 2) (var 3) Prf.hyp0)) e (by simp)
  change naturalTerms.Holds (le (succ T) (pw two (var 0))) e →
    naturalTerms.Holds (le (succ (pw two (var 0 * var 2))) (pw (succ T) (var 2) * pw (var 3) (var 1))) e at upper
  refine ⟨by rw [eval_pw, eval_two, eval_var] at cap; exact cap,
    by simp only [eval_mul, eval_pw, eval_two, eval_var] at lower; exact lower, fun h => ?_⟩
  have bound := (holds_le _ _ e).1 (upper ((holds_le _ _ e).2 (by rw [eval_succ, eval_pw, eval_two, eval_var]; exact h)))
  simp only [eval_pw, eval_mul, eval_succ, eval_var] at bound
  exact bound

private theorem power_test (K a b n j : Nat) (hb : 0 < b) :
    let x := (n : ℝ) ^ ((a : ℝ) / (b : ℝ))
    ((j : ℝ) * x) ^ b ≤ ((2 : ℝ) ^ K) ^ b ↔ j ^ b * n ^ a ≤ 2 ^ (K * b) := by
  intro x
  have hx : x ^ b = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n),
      div_mul_cancel₀ _ (by exact_mod_cast hb.ne'), Real.rpow_natCast]
  rw [mul_pow, hx, ← pow_mul]
  exact_mod_cast Iff.rfl

/-- The actual root term divided by `2^K` is the lower dyadic endpoint for `n^(-a/b)`. -/
theorem rootWeight_encloses (K a b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    let s := (a : ℝ) / (b : ℝ)
    let w := (weight K a b n : ℝ)
    let D := (2 : ℝ) ^ K
    w / D ≤ (n : ℝ) ^ (-s) ∧ (n : ℝ) ^ (-s) < (w + 1) / D := by
  intro s w D
  let x := (n : ℝ) ^ s
  let w := weight K a b n
  have hx : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hD : 0 < D := by positivity
  have hspec := weight_spec K a b n hb
  change (w : ℝ) / D ≤ (n : ℝ)^(-s) ∧ (n : ℝ)^(-s) < ((w : ℝ) + 1) / D
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  constructor
  · refine (div_le_iff₀ hD).2 ?_
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hx).2
      ((pow_le_pow_iff_left₀ (by positivity) hD.le hb.ne').1 ((power_test K a b n w hb).2 hspec.2.1))
  · refine (lt_div_iff₀ hD).2 ?_
    rw [inv_mul_eq_div]
    refine (div_lt_iff₀ hx).2 ?_
    rcases _root_.lt_or_eq_of_le hspec.1 with hlt | heq
    · refine (pow_lt_pow_iff_left₀ hD.le (by positivity) hb.ne').1 (lt_of_not_ge fun h => ?_)
      exact not_le_of_gt (hspec.2.2 hlt) ((power_test K a b n (w + 1) hb).1 (by simpa only [Nat.cast_add, Nat.cast_one] using h))
    · rw [show (w : ℝ) = D from by change (w : ℝ) = (2 : ℝ) ^ K; exact_mod_cast heq]
      exact _root_.lt_of_lt_of_le (by linarith)
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) (by positivity : 0 ≤ s)))

/-- Each literal Mathlib L-series term at the positive rational exponent is approximated by the actual root weight. -/
theorem lSeries_term_error (f : Nat → ℂ) (K a b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    let s := (a : ℝ) / (b : ℝ)
    ‖LSeries.term f (s : ℂ) n - f n * (((weight K a b n : ℝ) / (2 : ℝ) ^ K : ℝ) : ℂ)‖ ≤
      ‖f n‖ / (2 : ℝ) ^ K := by
  intro s
  have key : (↑((n : ℝ) ^ (-s)) : ℂ) = ((n : ℂ) ^ (s : ℂ))⁻¹ := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    simp
  have h := rootWeight_encloses K a b n hb hn
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← key, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1), div_eq_mul_inv ‖f n‖]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (by simpa only [add_div, one_div] using h.2.le)) (norm_nonneg _)

/-- The finite Dirichlet sum using the normalized outputs of the actual root-weight term. -/
noncomputable def roundedPrefix (f : Nat → ℂ) (N K a b : Nat) : ℂ :=
  ∑ i ∈ Finset.range N, f (i + 1) * (((weight K a b (i + 1) : ℝ) / (2 : ℝ)^K : ℝ) : ℂ)

/-- The rounding cost for a finite sum with coefficients of norm at most one. -/
theorem prefix_error (f : Nat → ℂ) (N K a b : Nat) (hb : 0 < b) (hf : ∀ n, ‖f n‖ ≤ 1) :
    let s := (a : ℝ) / (b : ℝ)
    ‖(∑ i ∈ Finset.range N, LSeries.term f (s : ℂ) (i + 1)) - roundedPrefix f N K a b‖ ≤
      (N : ℝ) / (2 : ℝ)^K := by
  intro s
  rw [roundedPrefix, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (lSeries_term_error f K a b (i + 1) hb (Nat.succ_pos i)).trans
      (div_le_div_of_nonneg_right (hf _) (by positivity))).trans_eq ?_)
  simp [div_eq_mul_inv]

open Filter in
/-- Rounding the Dirichlet terms and using the dyadic cutoff preserves the ordered limit. -/
theorem roundedPrefix_tendsto_of_ordered (f : Nat → ℂ) (a b : Nat) (hb : 0 < b)
    (hf : ∀ n, ‖f n‖ ≤ 1) {l : ℂ}
    (hseries : Tendsto (fun n => ∑ i ∈ Finset.range n,
      LSeries.term f (Complex.ofReal ((a : ℝ) / (b : ℝ))) (i + 1)) atTop (𝓝 l)) :
    Tendsto (fun t : Nat => roundedPrefix f (2^(b*t)) (b*t+t) a b) atTop (𝓝 l) := by
  let cutoff (t : Nat) := 2^(b*t)
  let exactPrefix (t : Nat) :=
    ∑ i ∈ Finset.range (cutoff t), LSeries.term f (Complex.ofReal ((a : ℝ) / (b : ℝ))) (i + 1)
  have hcut : Tendsto cutoff atTop atTop :=
    tendsto_atTop_mono (fun t => (Nat.le_mul_of_pos_left t hb).trans Nat.lt_two_pow_self.le) tendsto_id
  have hround (t : Nat) : ‖exactPrefix t - roundedPrefix f (cutoff t) (b*t+t) a b‖ ≤ (1 : ℝ) / (2 : ℝ)^t := by
    refine (prefix_error f (cutoff t) (b*t+t) a b hb hf).trans_eq ?_
    simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, pow_add]; field_simp
  have herror : Tendsto (fun t => exactPrefix t - roundedPrefix f (cutoff t) (b*t+t) a b) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hround
      (by simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)))
  simpa only [exactPrefix, Function.comp_apply, sub_sub_cancel, sub_zero, cutoff] using (hseries.comp hcut).sub herror

open Filter in
/-- In the absolute-convergence region, the dyadic root-weight prefixes converge to the original L-function. -/
theorem roundedPrefix_tendsto_LFunction {q : Nat} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : Nat) (hb : 0 < b) (hs : 1 < (a : ℝ) / (b : ℝ)) :
    let u := (a : ℝ) / (b : ℝ)
    Tendsto (fun t : Nat => roundedPrefix (χ ·) (2^(b*t)) (b*t+t) a b) atTop
      (𝓝 (χ.LFunction (u : ℂ))) := by
  intro u
  have hr : 1 < (u : ℂ).re := by simpa [u] using hs
  refine roundedPrefix_tendsto_of_ordered (χ ·) a b hb (fun n => χ.norm_le_one n) ?_
  rw [χ.LFunction_eq_LSeries hr]
  exact ((χ.LSeriesSummable_of_one_lt_re hr).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
    rw [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, _root_.add_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RootWeightReading
