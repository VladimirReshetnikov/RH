import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.OneSidedCharacterTransfer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The finite prime-power correction for an induced Dirichlet character

The one-sided report directly uses the character at its supplied modulus.
This file gives the exact arithmetic adjustment if an estimate at the
primitive conductor is used instead.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedConductorCorrection

open DirichletCharacter OneSidedCharacterTransfer
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators

/-- Primes dividing the raised modulus but absent at the inducing modulus. -/
def deletedPrimes (d q : ℕ) : Finset ℕ := q.primeFactors \ d.primeFactors

theorem mem_deletedPrimes {d q p : ℕ} [NeZero d] [NeZero q] (hp : p.Prime) :
    p ∈ deletedPrimes d q ↔ p ∣ q ∧ ¬ p ∣ d := by
  simp [deletedPrimes,Nat.mem_primeFactors_of_ne_zero (NeZero.ne d),
    Nat.mem_primeFactors_of_ne_zero (NeZero.ne q),hp]

private theorem prime_of_mem_deletedPrimes {d q p : ℕ} (hp : p ∈ deletedPrimes d q) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1

/-- The exact finite contribution omitted after raising the modulus. -/
noncomputable def correction {d : ℕ} (ψ : DirichletCharacter ℂ d) (q y : ℕ) : ℂ :=
  ∑ p ∈ deletedPrimes d q, ∑ k ∈ Finset.range (Nat.log p y),
    ψ ((p^(k+1) : ℕ) : ZMod d)*(Real.log (p : ℝ) : ℂ)

private theorem correction_eq_filtered_sum {d : ℕ} (ψ : DirichletCharacter ℂ d) (q y : ℕ) :
    correction ψ q y =
      ∑ a ∈ (Finset.range (y+1)).filter (fun a => IsPrimePow a ∧ a.minFac ∈ deletedPrimes d q),
        ψ (a : ZMod d)*(vonMangoldt a : ℂ) := by
  classical
  unfold correction
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun pk _ => pk.1^(pk.2+1)) ?_ ?_ ?_ ?_
  · intro pk hpk
    obtain ⟨hp,hk⟩ := Finset.mem_sigma.1 hpk
    have hprime := prime_of_mem_deletedPrimes hp
    have hpos : 0 < y := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.pow_le_of_le_log hpos.ne' (Nat.succ_le_of_lt (Finset.mem_range.1 hk)))),
      (isPrimePow_nat_iff _).2 ⟨_,_,hprime,Nat.succ_pos _,rfl⟩,
      by rw [hprime.pow_minFac (Nat.succ_ne_zero _)]; exact hp⟩
  · intro pk hpk uv huv he
    obtain ⟨hp,hk⟩ := Nat.Prime.pow_inj
      (prime_of_mem_deletedPrimes (Finset.mem_sigma.1 hpk).1)
      (prime_of_mem_deletedPrimes (Finset.mem_sigma.1 huv).1) he
    exact Sigma.ext hp (heq_of_eq hk)
  · intro a ha
    obtain ⟨hay,hpow,hm⟩ := Finset.mem_filter.1 ha
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff a).1 hpow
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨⟨p,j⟩,Finset.mem_sigma.2 ⟨by rwa [← he,hp.pow_minFac (Nat.succ_ne_zero _)] at hm,
      Finset.mem_range.2 (Nat.lt_of_succ_le (Nat.le_log_of_pow_le hp.one_lt (he ▸ Nat.le_of_lt_succ (Finset.mem_range.1 hay))))⟩,he⟩
  · intro pk hpk
    have hp := prime_of_mem_deletedPrimes (Finset.mem_sigma.1 hpk).1
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp]

private theorem apply_prime_of_dvd {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (h : p ∣ q) : χ (p : ZMod q) = 0 :=
  χ.map_nonunit fun hu => hp.coprime_iff_not_dvd.1 ((ZMod.isUnit_iff_coprime p q).1 hu) h

/-- The finite character sum at the raised level plus the deleted local
contribution is exactly the sum at the inducing level. -/
theorem primePowerSum_changeLevel_add_correction {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (ψ : DirichletCharacter ℂ d) (y : ℕ) :
    primePowerSum (changeLevel hdq ψ) y + correction ψ q y = primePowerSum ψ y := by
  classical
  rw [correction_eq_filtered_sum]
  simp only [primePowerSum,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : IsPrimePow a
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff a).1 ha
    simp only [ha,true_and,hp.pow_minFac hk.ne',mem_deletedPrimes hp]
    by_cases hpq : p ∣ q
    · rw [Nat.cast_pow, map_pow, apply_prime_of_dvd _ hp hpq, zero_pow hk.ne',
        MulZeroClass.zero_mul, AddZeroClass.zero_add]
      by_cases hpd : p ∣ d
      · rw [ite_eq_right (by simp [hpd]), Nat.cast_pow, map_pow, apply_prime_of_dvd ψ hp hpd,
          zero_pow hk.ne', MulZeroClass.zero_mul]
      · exact ite_eq_left ⟨hpq,hpd⟩
    · have hcop := (Nat.coprime_pow_left_iff hk p q).2 (hp.coprime_iff_not_dvd.2 hpq)
      have hcl := changeLevel_eq_cast_of_dvd' ψ hdq hcop.isCoprime
      simp only [Int.cast_natCast] at hcl
      rw [hcl,ite_eq_right (by simp [hpq]),_root_.add_zero]
  · simp [ha,ArithmeticFunction.vonMangoldt_eq_zero_iff.2 ha]

/-- At its primitive conductor, `χ` differs by precisely the deleted prime powers. -/
theorem primePowerSum_add_primitive_correction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    primePowerSum χ y + correction χ.primitiveCharacter q y =
      primePowerSum χ.primitiveCharacter y := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  simpa only [changeLevel_primitiveCharacter] using
    primePowerSum_changeLevel_add_correction χ.conductor_dvd_level χ.primitiveCharacter y

private theorem log_mul_log_le {p y : ℕ} (hp : 0 < p) (hy : 0 < y) :
    (Nat.log p y : ℝ)*Real.log p ≤ Real.log y := by
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hp) _) (by exact_mod_cast Nat.pow_log_le_self p hy.ne')

/-- Each removed prime costs at most one `log y`, including all its powers. -/
theorem norm_correction_le_card_log {d : ℕ} (ψ : DirichletCharacter ℂ d) (q y : ℕ)
    (hy : 0 < y) :
    ‖correction ψ q y‖ ≤ ((deletedPrimes d q).card : ℝ)*Real.log (y : ℝ) := by
  unfold correction
  rw [← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_)
  have hp' := prime_of_mem_deletedPrimes hp
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_lt.le)
  refine (norm_sum_le_of_le _ (n := fun _ => Real.log (p : ℝ)) fun k _ => ?_).trans ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact mul_le_of_le_one_left hlog (ψ.norm_le_one _)
  · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using log_mul_log_le hp'.pos hy

private theorem quotient_pos {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q) : 0 < q/d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) (NeZero.pos d)

/-- The product of the distinct deleted primes divides the modulus
quotient and each of those primes is at least two. -/
theorem two_pow_deletedPrimes_card_le_quotient {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q) :
    2^(deletedPrimes d q).card ≤ q/d := by
  have hpos := quotient_pos hdq
  have hsub : deletedPrimes d q ⊆ (q/d).primeFactors := by
    have h : q.primeFactors = d.primeFactors ∪ (q/d).primeFactors := by
      rw [← Nat.primeFactors_mul (NeZero.ne d) hpos.ne', Nat.mul_div_cancel' hdq]
    rw [deletedPrimes, h, Finset.union_sdiff_left]
    exact Finset.sdiff_subset
  calc
    _ ≤ ∏ p ∈ deletedPrimes d q, p := Finset.pow_card_le_prod _ _ _ fun _ hp =>
      (prime_of_mem_deletedPrimes hp).two_le
    _ ≤ q/d := Nat.le_of_dvd hpos
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))

theorem deletedPrimes_card_le_log {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q) :
    (deletedPrimes d q).card ≤ Nat.log 2 (q/d) :=
  Nat.le_log_of_pow_le Nat.one_lt_two (two_pow_deletedPrimes_card_le_quotient hdq)

/-- The inducing estimate transfers with a charge depending only on the
modulus quotient and the cutoff. -/
theorem norm_correction_le_log {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (ψ : DirichletCharacter ℂ d) (y : ℕ) (hy : 0 < y) :
    ‖correction ψ q y‖ ≤ (Nat.log 2 (q/d) : ℝ)*Real.log (y : ℝ) :=
  (norm_correction_le_card_log ψ q y hy).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast deletedPrimes_card_le_log hdq)
      (Real.log_nonneg (by exact_mod_cast hy)))

theorem norm_primePowerSum_le_primitive_add {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) (hy : 0 < y) :
    ‖primePowerSum χ y‖ ≤ ‖primePowerSum χ.primitiveCharacter y‖+
      (Nat.log 2 (q/χ.conductor) : ℝ)*Real.log (y : ℝ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [eq_sub_iff_add_eq.2 (primePowerSum_add_primitive_correction χ y)]
  exact (norm_sub_le _ _).trans
    (_root_.add_le_add le_rfl (norm_correction_le_log χ.conductor_dvd_level χ.primitiveCharacter y hy))

/-- Taking the primitive character preserves the nonprincipal branch. -/
theorem primitiveCharacter_ne_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter ≠ 1 ↔ χ ≠ 1 :=
  not_congr (by
    simpa only [changeLevel_primitiveCharacter] using
      (changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level).symm)

/-- At the report scale the finite deletion costs at most one unit of
the coefficient multiplying the square-root budget. -/
theorem norm_primePowerSum_le_primitive_add_report_scale {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) (hy : 100 ≤ y) (hq : q ≤ y)
    {L : ℝ} (hL : Real.log (y : ℝ) ≤ L) :
    ‖primePowerSum χ y‖ ≤ ‖primePowerSum χ.primitiveCharacter y‖+
      Real.sqrt y*L^2 := by
  have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hp := log_mul_log_le Nat.zero_lt_two (show 0 < y by omega)
  rw [Nat.cast_ofNat] at hp
  have hm := mul_le_mul_of_nonneg_left
    ((by norm_num : (1/2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 y))
  have hlog₂ : (Nat.log 2 (q/χ.conductor) : ℝ) ≤ (Nat.log 2 y : ℝ) := by
    exact_mod_cast Nat.log_mono_right (b := 2) ((Nat.div_le_self q χ.conductor).trans hq)
  have hd : (Nat.log 2 (q/χ.conductor) : ℝ) ≤ 2*L := by linarith only [hlog₂,hp,hm,hL]
  have hs : (2 : ℝ) ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 4 ≤ y by omega)
  refine (norm_primePowerSum_le_primitive_add χ y (by omega)).trans (_root_.add_le_add le_rfl ?_)
  calc
    _ ≤ (2*L)*L := mul_le_mul hd hL (Real.log_nonneg hy₁) (by linarith [Real.log_nonneg hy₁, hL])
    _ = 2*L^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The Euler factors removed by increasing the modulus are indexed by
exactly the same prime set as the finite prime-power correction. -/
theorem LFunction_changeLevel_eq_deletedPrimes {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (ψ : DirichletCharacter ℂ d) {z : ℂ} (hz : ψ ≠ 1 ∨ z ≠ 1) :
    LFunction (changeLevel hdq ψ) z =
      LFunction ψ z*∏ p ∈ deletedPrimes d q, (1-ψ (p : ZMod d)*(p : ℂ)^(-z)) := by
  rw [DirichletCharacter.LFunction_changeLevel hdq ψ hz]
  congr 1
  refine (Finset.prod_subset Finset.sdiff_subset fun p hp hdel => ?_).symm
  have hpd : p ∈ d.primeFactors := Classical.byContradiction fun hn =>
    hdel (Finset.mem_sdiff.2 ⟨hp,hn⟩)
  simp [apply_prime_of_dvd ψ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpd)]

/-- A pointwise lower margin at an inflated level transfers to the
original L-function, with the explicit modulus quotient as the cost. -/
theorem lower_margin_of_changeLevel {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (ψ : DirichletCharacter ℂ d) {z : ℂ} (hz : ψ ≠ 1 ∨ z ≠ 1) (hre : 0 ≤ z.re)
    {μ : ℝ} (hμ : μ ≤ ‖LFunction (changeLevel hdq ψ) z‖) :
    μ/(q/d : ℕ) ≤ ‖LFunction ψ z‖ := by
  have hprod :
      ‖∏ p ∈ deletedPrimes d q, (1-ψ (p : ZMod d)*(p : ℂ)^(-z))‖ ≤ (q/d : ℕ) := calc
    _ ≤ ∏ _p ∈ deletedPrimes d q, (2 : ℝ) := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hp' := prime_of_mem_deletedPrimes hp
      have hpow : ‖(p : ℂ)^(-z)‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hp'.pos,Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_lt.le)
          (neg_nonpos.2 hre)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_one]
      exact (_root_.add_le_add le_rfl
        (mul_le_mul (ψ.norm_le_one _) hpow (norm_nonneg _) zero_le_one)).trans_eq (by norm_num)
    _ = (2 : ℝ)^(deletedPrimes d q).card := by simp
    _ ≤ _ := by exact_mod_cast two_pow_deletedPrimes_card_le_quotient hdq
  refine (div_le_iff₀ (show (0 : ℝ) < (q/d : ℕ) by exact_mod_cast quotient_pos hdq)).2 ?_
  rw [LFunction_changeLevel_eq_deletedPrimes hdq ψ hz,norm_mul] at hμ
  exact hμ.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedConductorCorrection
