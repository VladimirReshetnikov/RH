import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrincipalPole
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The imprimitive principal factors on the Euler line
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerFactors

open Complex DirichletCharacter Filter Set
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open scoped BigOperators Topology

/-- An Euler factor removed by a principal character of conductor one. -/
noncomputable def principalEulerFactor (p : ℕ) (z : ℂ) : ℂ := 1-(p : ℂ)^(-z)

/-- The removable principal normalization retains the exact product at
every point, including its value at the pole. -/
theorem regularized_principal_euler_factors (q : ℕ) [NeZero q] (z : ℂ) :
    LFunctionTrivChar₁ q z = (∏ p ∈ q.primeFactors, principalEulerFactor p z)*LFunctionTrivChar₁ 1 z := by
  by_cases hz : z = 1
  · subst z; simp [LFunctionTrivChar₁, principalEulerFactor, Complex.cpow_neg_one]
  · rw [LFunctionTrivChar₁, Function.update_of_ne hz, LFunctionTrivChar₁, Function.update_of_ne hz,
      LFunctionTrivChar_eq_mul_riemannZeta (N := q) hz, LFunctionTrivChar_eq_mul_riemannZeta (N := 1) hz]
    simp [principalEulerFactor]; ring

theorem principalEulerFactor_ne_zero {p : ℕ} (hp : 1 < p) {z : ℂ} (hz : 0 < z.re) :
    principalEulerFactor p z ≠ 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hnorm : ‖(p : ℂ)^(-z)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp'),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_lt_zero.mpr hz)
  intro h
  rw [(sub_eq_zero.1 h).symm, norm_one] at hnorm
  exact hnorm.false

private theorem hasDerivAt_principalEulerFactor {p : ℕ} (hp : 1 < p) (z : ℂ) :
    HasDerivAt (principalEulerFactor p) ((p : ℂ)^(-z)*Complex.log (p : ℂ)) z := by
  have h := (hasDerivAt_const z (1 : ℂ)).fun_sub
    ((hasDerivAt_id z).neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (zero_lt_one.trans hp).ne')))
  simp only [Pi.neg_apply, id_eq, mul_neg, mul_one, zero_sub, neg_neg] at h
  exact h

/-- Exact imprimitive correction to the logarithmic derivative from the
finite list of primes dividing the modulus. -/
theorem logDeriv_principal_euler_factors (q : ℕ) [NeZero q] {z : ℂ} (hz : 1 < z.re) :
    logDeriv (LFunctionTrivChar q) z = logDeriv riemannZeta z+
      ∑ p ∈ q.primeFactors, ((p : ℂ)^(-z)*Complex.log (p : ℂ))/principalEulerFactor p z := by
  let E := fun w : ℂ => ∏ p ∈ q.primeFactors, principalEulerFactor p w
  have hne : z ≠ 1 := by rintro rfl; simp at hz
  have hR : LFunctionTrivChar q =ᶠ[nhds z] fun w => E w * riemannZeta w :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hne) fun w hw =>
      LFunctionTrivChar_eq_mul_riemannZeta (N := q) hw
  have hP (p : ℕ) (hp : p ∈ q.primeFactors) := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hzero (p : ℕ) (hp : p ∈ q.primeFactors) : principalEulerFactor p z ≠ 0 :=
    principalEulerFactor_ne_zero (hP p hp) (zero_lt_one.trans hz)
  have hdiff (p : ℕ) (hp : p ∈ q.primeFactors) : DifferentiableAt ℂ (principalEulerFactor p) z :=
    (hasDerivAt_principalEulerFactor (hP p hp) z).differentiableAt
  conv_lhs => rw [logDeriv_apply, hR.deriv_eq, hR.eq_of_nhds]
  rw [← logDeriv_apply, OneSidedSplitPolynomial.logDeriv_pointwise_mul z
    (Finset.prod_ne_zero_iff.mpr hzero) (riemannZeta_ne_zero_of_one_le_re hz.le)
    (.fun_finsetProd hdiff) (differentiableAt_riemannZeta hne),
    OneSidedSplitPolynomial.logDeriv_pointwise_prod hzero hdiff, _root_.add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun p hp => by
    rw [logDeriv_apply, (hasDerivAt_principalEulerFactor (hP p hp) z).deriv])

/-- Specialization of the imprimitive correction to the report's Euler line. -/
theorem logDeriv_principal_euler_line_factors (q : ℕ) [NeZero q] (t : ℝ) :
    logDeriv (LFunctionTrivChar q) (eulerPoint t) = logDeriv riemannZeta (eulerPoint t)+
      ∑ p ∈ q.primeFactors, ((p : ℂ)^(-eulerPoint t)*Complex.log (p : ℂ))/
        principalEulerFactor p (eulerPoint t) :=
  logDeriv_principal_euler_factors q (by simp [eulerPoint_re])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerFactors
