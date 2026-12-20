import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.LogSqrtBound
import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPerronInversion
import IPRADerivations.Analysis.Series.PowerTail
import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Uniform Euler-line logarithmic derivative bound

The Dirichlet-series expansion is dominated by the elementary integral
comparison for the exponent (-3/2).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedEulerLine

open MeasureTheory Metric Set OneSidedHorizontalError OneSidedLocalMajorant
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im continuous_eulerPoint)
open OneSidedSplitPolynomial (splitPolynomial)
open scoped Interval

private theorem power_tsum_le_two :
    (∑' n : ℕ, ((n+2 : ℕ) : ℝ)^(-3/2 : ℝ)) ≤ 2 := by
  refine (LeanProofs.IPRA.Analysis.tsum_nat_rpow_tail_le Nat.one_pos
    (by norm_num : (-3/2 : ℝ) < -1)).trans_eq ?_
  norm_num

open scoped LSeries.notation ArithmeticFunction.vonMangoldt in
set_option maxHeartbeats 800000 in
/-- The uniform bound on the actual (negative) logarithmic derivative
required by both Euler-line tails in the report. -/
theorem norm_neg_logDeriv_LFunction_le_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) :
    ‖-deriv χ.LFunction z / χ.LFunction z‖ ≤ 2 := by
  have hRe : 1 < z.re := by rw [hz]; norm_num
  rw [χ.deriv_LFunction_eq_deriv_LSeries hRe,χ.LFunction_eq_LSeries hRe,
    ← χ.LSeries_twist_vonMangoldt_eq hRe]
  let f : ℕ → ℂ := ↗χ * ↗Λ
  have hs := χ.LSeriesSummable_twist_vonMangoldt hRe
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hshift : Summable (fun n : ℕ => ‖LSeries.term f z (n+1)‖) :=
    (summable_nat_add_iff 1).2 hs.norm
  have hshift2 : Summable (fun n : ℕ => ‖LSeries.term f z (n+2)‖) :=
    (summable_nat_add_iff 2).2 hs.norm
  have h0 : ‖LSeries.term f z 0‖ = 0 := by simp
  have h1 : ‖LSeries.term f z 1‖ = 0 := by
    rw [LSeries.term_of_ne_zero (by norm_num)]
    change ‖(χ ((1 : ℕ) : ZMod q) * ((Λ 1 : ℝ) : ℂ)) / (((1 : ℕ) : ℂ)^z)‖ = 0
    simp
  rw [hs.norm.tsum_eq_zero_add,hshift.tsum_eq_zero_add,h0,h1,_root_.zero_add,_root_.zero_add]
  have hpow : Summable (fun n : ℕ => ((n+2 : ℕ) : ℝ)^(-3/2 : ℝ)) :=
    (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.2 (by norm_num : (-3/2 : ℝ) < -1))
  refine (Summable.tsum_le_tsum ?_ hshift2 hpow).trans power_tsum_le_two
  intro n
  let k := n+2
  have hk : 0 < (k : ℝ) := by positivity
  rw [LSeries.norm_term_eq,ite_eq_right (by omega),hz,Real.rpow_two]
  have ha : ‖f k‖ ≤ Real.log k := by
    change ‖χ k * ((Λ k : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
      ArithmeticFunction.vonMangoldt_le_log
  refine (div_le_div_of_nonneg_right (ha.trans (LeanProofs.IPRA.Analysis.log_le_sqrt_of_pos hk))
    (sq_nonneg (k : ℝ))).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_sub hk]
  norm_num [k]

/-- Every Dirichlet L-function is holomorphic and nonvanishing on the open
Euler half-plane, including the principal one. -/
theorem continuousOn_negLogDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (fun z => -deriv χ.LFunction z / χ.LFunction z) {z : ℂ | 1 < z.re} := by
  have hne (z : ℂ) (hz : z ∈ {w : ℂ | 1 < w.re}) : z ≠ 1 := by
    intro he
    change 1 < z.re at hz
    rw [he, Complex.one_re] at hz
    exact (_root_.lt_irrefl (1 : ℝ)) hz
  have hd : DifferentiableOn ℂ χ.LFunction {z : ℂ | 1 < z.re} :=
    fun z hz => (χ.differentiableAt_LFunction z (Or.inl (hne z hz))).differentiableWithinAt
  have hd' := hd.deriv (isOpen_lt continuous_const Complex.continuous_re)
  exact hd'.continuousOn.neg.div hd.continuousOn
    (fun z hz => χ.LFunction_ne_zero_of_one_le_re (Or.inr (hne z hz)) (LT.lt.le hz))

/-- The logarithmic derivative preserves integrability of any weight on the Euler line. -/
theorem integrable_euler_negLogDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : ℝ → ℂ} (hK : Integrable K) :
    Integrable (fun t => K t * (-deriv χ.LFunction (eulerPoint t) / χ.LFunction (eulerPoint t))) := by
  have hF : Continuous (fun t => -deriv χ.LFunction (eulerPoint t) / χ.LFunction (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (continuousOn_negLogDeriv χ).comp continuous_eulerPoint.continuousOn
      (fun t _ => by change 1 < (eulerPoint t).re; simp)
  exact hK.mul_bdd (c := 2) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => norm_neg_logDeriv_LFunction_le_two χ (eulerPoint_re t))

/-- On a finite Euler segment avoiding the polynomial zeros, the corrected
logarithmic derivative preserves interval integrability of the weight. -/
theorem intervalIntegrable_euler_phi {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead δ : ℂ) {K : ℝ → ℂ} {a b : ℝ} (hK : IntervalIntegrable K volume a b) (hab : a ≤ b)
    (hP : ∀ t ∈ Icc a b, (splitPolynomial s α lead).eval (eulerPoint t) ≠ 0) :
    IntervalIntegrable (fun t => phi s α lead δ (eulerPoint t) * K t) volume a b := by
  let P := splitPolynomial s α lead
  have hrec : Continuous (fun t : ℝ => δ / (eulerPoint t - 1)) := by
    refine continuous_const.div (continuous_eulerPoint.sub continuous_const)
      (fun t => sub_ne_zero.mpr ?_)
    intro he
    have ht := congrArg Complex.re he
    norm_num at ht
  have hp : ContinuousOn (fun t : ℝ =>
      -(P.derivative.eval (eulerPoint t) / P.eval (eulerPoint t))) (Icc a b) :=
    ((P.derivative.continuous.comp continuous_eulerPoint).continuousOn.div
      (P.continuous.comp continuous_eulerPoint).continuousOn hP).neg
  refine hK.continuousOn_mul (g := fun t => phi s α lead δ (eulerPoint t)) ?_
  rw [uIcc_of_le hab]
  simp only [phi, logDeriv_apply, Polynomial.deriv]
  exact hp.add hrec.continuousOn

/-- Either Euler-line tail has the same bound for all Dirichlet characters. -/
theorem actual_euler_tail_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {y Y h T : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hT : 0 < T) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,sgn*t⟩ *
      (-deriv χ.LFunction ⟨2,sgn*t⟩ / χ.LFunction ⟨2,sgn*t⟩)‖ ≤ 4*Y^3/(h*T) := by
  let w := fun t : ℝ => (⟨2,sgn*t⟩ : ℂ)
  let F := fun t : ℝ => -deriv χ.LFunction (w t) / χ.LFunction (w t)
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hF : ContinuousOn F (Ioi T) :=
    (continuousOn_negLogDeriv χ).comp hw.continuousOn
      (fun t _ => by change 1 < (2 : ℝ); norm_num)
  exact euler_tail_le hy hyY hh hT sgn hsgn F hF (fun t _ => norm_neg_logDeriv_LFunction_le_two χ rfl)

/-- Bound the two horizontal errors and both Euler-line tails together.
The parameter δ records the pole correction in the horizontal integrands. -/
theorem split_horizontal_with_euler_tails {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ : ℂ)
    {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ) (hL : leading ≠ 0)
    {J T y Y h c : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α leading δ ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α leading δ ⟨x,-T⟩‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,t⟩ *
        (-deriv χ.LFunction ⟨2,t⟩ / χ.LFunction ⟨2,t⟩)‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,-t⟩ *
        (-deriv χ.LFunction ⟨2,-t⟩ / χ.LFunction ⟨2,-t⟩)‖ < 1 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hJ0 : 0 < J := by linarith
  have hT0 := hJ0.trans_le hT
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hplus := actual_euler_tail_le χ hy hyY hh0 hT0 1 (by norm_num)
  have hminus := actual_euler_tail_le χ hy hyY hh0 hT0 (-1) (by norm_num)
  simp only [_root_.one_mul] at hplus
  simp only [_root_.neg_mul,_root_.one_mul] at hminus
  have hcompare : 4*Y^3/(h*T) ≤ 4*Y^3/(h*J) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hT hh0.le)
  have hEdges := split_horizontal_error s α leading δ hL hq hJ hT hy hyY hh hclo hchi
    hheight hsep hnorm
  have hdouble : 4*Y^3/(h*J)+4*Y^3/(h*J) = 8*Y^3/(h*J) := by ring
  linarith only [hEdges,hplus.trans hcompare,hminus.trans hcompare,hdouble]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedEulerLine
