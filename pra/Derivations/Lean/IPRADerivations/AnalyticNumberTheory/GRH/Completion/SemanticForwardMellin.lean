import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardDirichlet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardDyadic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Exclusion of zeros in `1/2 < re s < 1` from a dyadic square-root bound

Ordinary complex analysis in Mathlib terms. Nothing here refers to the arithmetic sentence, and no
statement about the zeros of `L`-functions is assumed.

* `ne_zero_of_multiplier_identity`: let `Z`, `H`, `M` be holomorphic on an open connected set `U`, let
  `Z` be nonzero at one point of `U`, and suppose `M z * Z' z + z * H z * Z z = 0` near that point.
  Then `Z` has no zero in `U` at which `M` is nonzero. (At a zero of order `h ≥ 1` the first summand
  has order `h - 1` and the second has order at least `h`.)
* `lProduct_ne_zero_of_dyadic_isBigO`: for `1 ≤ m`, if the summatory function `A` of the coefficients
  `gcd(m, n - 1) * Λ(n)` satisfies `A(K) - 2 * A(K / 2) = O(K^r)` for every `r > 1/2`, then the product
  of the Dirichlet `L`-functions of all characters modulo all divisors of `m` has no zero with
  `1/2 < re s < 1`; `LFunction_ne_zero_of_dyadic_isBigO` is the same for each factor.

The identity used is `(1 - 2^(1 - s)) * L(a, s) = s * ∫_{t > 0} t^(-s - 1) (A(⌊t⌋) - 2 A(⌊t⌋ / 2)) dt` for
`1 < re s`, with `L(a, s) = -Z'(s)/Z(s)`; the right side continues holomorphically to `1/2 < re s`, and
the multiplier `1 - 2^(1 - s)` has no zero with `re s < 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardMellin

open_ipra
open Finset Filter Asymptotics
open scoped Topology
open DirichletCharacter
open SemanticForwardDirichlet SemanticForwardDyadic

/-- Let `Z`, `H`, `M` be holomorphic on an open connected set `U`, with `Z z₀ ≠ 0` at a point `z₀` of
`U` near which `M z * Z' z + z * H z * Z z = 0`. Then `Z ρ ≠ 0` at every point `ρ` of `U` with
`M ρ ≠ 0`. -/
theorem ne_zero_of_multiplier_identity {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {Z H M : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z U) (hH : DifferentiableOn ℂ H U)
    (hM : DifferentiableOn ℂ M U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hZz₀ : Z z₀ ≠ 0)
    (hid : ∀ᶠ z in 𝓝 z₀, M z * deriv Z z + z * H z * Z z = 0)
    {ρ : ℂ} (hρ : ρ ∈ U) (hMρ : M ρ ≠ 0) : Z ρ ≠ 0 := by
  have hZa : AnalyticOnNhd ℂ Z U := hZ.analyticOnNhd hUo
  have hHa : AnalyticOnNhd ℂ H U := hH.analyticOnNhd hUo
  have hMa : AnalyticOnNhd ℂ M U := hM.analyticOnNhd hUo
  have hdZa : AnalyticOnNhd ℂ (deriv Z) U := hZa.deriv
  have hKa : AnalyticOnNhd ℂ (fun z => z * H z) U := analyticOnNhd_id.mul hHa
  have hG : AnalyticOnNhd ℂ (fun z => M z * deriv Z z + z * H z * Z z) U :=
    (hMa.mul hdZa).add (hKa.mul hZa)
  have hG0 : Set.EqOn (fun z => M z * deriv Z z + z * H z * Z z) 0 U :=
    hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ hid
  intro hZρ
  have hZρa : AnalyticAt ℂ Z ρ := hZa ρ hρ
  have hfin : analyticOrderAt Z ρ ≠ ⊤ := by
    intro htop
    have hloc : Z =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.1 htop
    exact hZz₀ (hZa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hρ hloc hz₀)
  have hpos : analyticOrderAt Z ρ ≠ 0 := hZρa.analyticOrderAt_ne_zero.2 hZρ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderAt Z ρ = (n : ℕ∞) + 1 := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd hk.symm hpos
    · refine ⟨k - 1, ?_⟩
      rw [← hk]
      have hk1 : k = k - 1 + 1 := by omega
      conv_lhs => rw [hk1]
      push_cast
      rfl
  have hderiv : analyticOrderAt (deriv Z) ρ = n := analyticOrderAt_deriv_of_pos hZρa hn
  have hM0 : analyticOrderAt M ρ = 0 := (hMa ρ hρ).analyticOrderAt_eq_zero.2 hMρ
  have h1 : analyticOrderAt (M * deriv Z) ρ = n := by
    rw [analyticOrderAt_mul (hMa ρ hρ) (hdZa ρ hρ), hM0, hderiv, _root_.zero_add]
  have h2 : (M * deriv Z) =ᶠ[𝓝 ρ] (fun z => -(z * H z)) * Z := by
    filter_upwards [hUo.mem_nhds hρ] with z hz
    have h := hG0 hz
    simp only [Pi.mul_apply, Pi.zero_apply] at h ⊢
    linear_combination h
  have h3 : analyticOrderAt ((fun z => -(z * H z)) * Z) ρ =
      analyticOrderAt (fun z => -(z * H z)) ρ + ((n : ℕ∞) + 1) := by
    have hK' : AnalyticAt ℂ (fun z => -(z * H z)) ρ := (hKa ρ hρ).neg
    rw [analyticOrderAt_mul hK' hZρa, hn]
  have h4 : (n : ℕ∞) = analyticOrderAt (fun z => -(z * H z)) ρ + ((n : ℕ∞) + 1) :=
    h1.symm.trans ((analyticOrderAt_congr h2).trans h3)
  have h5 : (n : ℕ∞) + 1 ≤ n := by
    conv_rhs => rw [h4]
    exact le_add_self
  have h6 : n + 1 ≤ n := by exact_mod_cast h5
  omega

/-- The multiplier `1 - 2^(1 - s)` has no zero with `re s < 1`. -/
theorem multiplier_ne_zero {ρ : ℂ} (h : ρ.re < 1) : 1 - (2 : ℂ) ^ (1 - ρ) ≠ 0 := by
  intro h0
  have h1 : (2 : ℂ) ^ (1 - ρ) = 1 := (sub_eq_zero.1 h0).symm
  have hnorm : ‖(2 : ℂ) ^ (1 - ρ)‖ = (2 : ℝ) ^ (1 - ρ.re) := by
    have h2 := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - ρ)
    simpa using h2
  rw [h1, norm_one] at hnorm
  have hlt : (1 : ℝ) < (2 : ℝ) ^ (1 - ρ.re) := Real.one_lt_rpow (by norm_num) (by linarith)
  linarith

/-- The domain of the continuation: the open strip `1/2 < re s < 1` together with the open quarter
plane `1/2 < re s`, `0 < im s`. It is connected, contains the strip and points with `1 < re s`, and
does not contain `s = 1`. -/
def domain : Set ℂ :=
  ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | z.re < 1}) ∪ ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < z.im})

theorem isOpen_domain : IsOpen domain := by
  have h1 : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (h1.inter h2).union (h1.inter h3)

theorem isPreconnected_domain : IsPreconnected domain := by
  have c1 : Convex ℝ ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    (convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_re_lt 1)
  have c2 : Convex ℝ ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    (convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 0)
  refine IsPreconnected.union (3 / 4 + Complex.I) ?_ ?_ c1.isPreconnected c2.isPreconnected
  · constructor <;> (simp; norm_num)
  · exact ⟨by simp; norm_num, by simp⟩

theorem re_of_mem_domain {z : ℂ} (hz : z ∈ domain) : 1 / 2 < z.re := by
  rcases hz with h | h <;> exact h.1

theorem ne_one_of_mem_domain {z : ℂ} (hz : z ∈ domain) : z ≠ 1 := by
  rintro rfl
  rcases hz with h | h
  · have h' : (1 : ℂ).re < 1 := h.2
    simp at h'
  · have h' : 0 < (1 : ℂ).im := h.2
    simp at h'

/-- **Exclusion of zeros of the character product.** For `1 ≤ m`, if the summatory function `A` of
the coefficients `gcd(m, n - 1) * Λ(n)` satisfies `A(K) - 2 * A(K / 2) = O(K^r)` for every `r > 1/2`,
then the product of the Dirichlet `L`-functions of all characters modulo all divisors of `m` has no
zero with `1/2 < re ρ < 1`. -/
theorem lProduct_ne_zero_of_dyadic_isBigO {m : ℕ} (hm : 1 ≤ m)
    (hO : ∀ r : ℝ, 1 / 2 < r →
      (fun K : ℕ => ∑ n ∈ Icc 1 K, coeff m n - 2 * ∑ n ∈ Icc 1 (K / 2), coeff m n) =O[atTop]
        fun K : ℕ => (K : ℝ) ^ r)
    {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) : lProduct m ρ ≠ 0 := by
  have hOb : ∀ r : ℝ, 1 / 2 < r →
      (fun K : ℕ => ∑ k ∈ Icc 1 K, dyadic (coeff m) k) =O[atTop] fun K : ℕ => (K : ℝ) ^ r := by
    intro r hr
    exact (hO r hr).congr_left fun K => (sum_dyadic (coeff m) K).symm
  have hb1 : dyadic (coeff m) 1 = 0 := by
    simp [dyadic, coeff]
  have hz₀ : (2 + Complex.I : ℂ) ∈ domain := by
    right
    exact ⟨by simp; norm_num, by simp⟩
  have hz₀re : 1 < (2 + Complex.I : ℂ).re := by simp
  refine ne_zero_of_multiplier_identity (U := domain) (Z := lProduct m)
    (H := transform (dyadic (coeff m))) (M := fun z => 1 - (2 : ℂ) ^ (1 - z))
    isOpen_domain isPreconnected_domain ?_ ?_ ?_ hz₀ (lProduct_ne_zero m hz₀re) ?_
    (Or.inl ⟨h1, h2⟩) (multiplier_ne_zero h2)
  · exact fun z hz => (differentiableAt_lProduct m (ne_one_of_mem_domain hz)).differentiableWithinAt
  · exact fun z hz => (differentiableAt_transform hOb (re_of_mem_domain hz)).differentiableWithinAt
  · intro z _
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).sub
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero))
  · have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz₀re] with z hz
    have hz' : 1 < z.re := hz
    have hS := LSeriesSummable_coeff hm hz'
    have e1 := LSeries_dyadic hS
    have e2 := LSeries_eq_mul_transform hb1 (r := 3 / 4) (by norm_num) (by linarith)
      (LSeriesSummable_dyadic hS) (hOb (3 / 4) (by norm_num))
    have e3 := LSeries_coeff hm hz'
    have hne := lProduct_ne_zero m hz'
    rw [e2, e3] at e1
    rw [e1]
    field_simp
    ring

/-- **Exclusion of zeros of each character.** Under the hypothesis of
`lProduct_ne_zero_of_dyadic_isBigO`, no Dirichlet `L`-function of a character modulo a divisor
`k + 1` of `m` has a zero with `1/2 < re ρ < 1`. -/
theorem LFunction_ne_zero_of_dyadic_isBigO {m : ℕ} (hm : 1 ≤ m)
    (hO : ∀ r : ℝ, 1 / 2 < r →
      (fun K : ℕ => ∑ n ∈ Icc 1 K, coeff m n - 2 * ∑ n ∈ Icc 1 (K / 2), coeff m n) =O[atTop]
        fun K : ℕ => (K : ℝ) ^ r)
    {k : ℕ} (hk : k ∈ divisorIndex m) (χ : DirichletCharacter ℂ (k + 1))
    {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) : LFunction χ ρ ≠ 0 :=
  fun h => lProduct_ne_zero_of_dyadic_isBigO hm hO h1 h2 (lProduct_eq_zero hk χ h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardMellin
