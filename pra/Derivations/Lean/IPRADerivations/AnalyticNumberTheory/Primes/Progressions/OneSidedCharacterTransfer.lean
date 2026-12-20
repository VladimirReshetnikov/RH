import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# From the individual character bounds to the original gcd comparator

Index the comparator product by the prime-power integers. Each such
integer contributes exactly one factor with prime base given by its
least prime factor. Orthogonality over all divisor moduli reads the
same weight, including the principal term at modulus one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedCharacterTransfer

open ArithmeticFunction
open scoped BigOperators

/-- The original gcd product, indexed by distinct prime-power integers. -/
def comparator (m y : ℕ) : ℕ :=
  ∏ a ∈ (Finset.range (y+1)).filter IsPrimePow, a.minFac ^ m.gcd (a-1)

/-- The original prime and positive exponent pairs at the cutoff. -/
def primePowerIndices (y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (y+1)).product (Finset.range (y+1))).filter
    (fun pk => pk.1.Prime ∧ 0 < pk.2 ∧ pk.1 ^ pk.2 ≤ y)

/-- Membership in the prime and positive exponent table at a given cutoff. -/
theorem mem_primePowerIndices {y : ℕ} {pk : ℕ × ℕ} :
    pk ∈ primePowerIndices y ↔ pk.1 ≤ y ∧ pk.2 ≤ y ∧ pk.1.Prime ∧ 0 < pk.2 ∧ pk.1 ^ pk.2 ≤ y := by
  simp only [primePowerIndices, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff, and_assoc]

/-- Reindex a product of prime-power weights by the prime and positive exponent. -/
@[to_additive sum_primePowers /-- Reindex a sum of prime-power weights by the prime and positive exponent. -/]
theorem prod_primePowers {M : Type*} [CommMonoid M] (y : ℕ) (w : ℕ → ℕ → M) :
    (∏ pk ∈ primePowerIndices y, w pk.1 (pk.1 ^ pk.2)) =
      ∏ a ∈ (Finset.range (y+1)).filter IsPrimePow, w a.minFac a := by
  classical
  refine Finset.prod_bij (fun pk _ => pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · intro pk hp
    obtain ⟨_,_,prime,hk,hy⟩ := mem_primePowerIndices.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy),
      (isPrimePow_nat_iff _).2 ⟨_,_,prime,hk,rfl⟩⟩
  · intro pk hp uv huv he
    obtain ⟨_,_,pp,hk,_⟩ := mem_primePowerIndices.mp hp
    obtain ⟨_,_,pu,hv,_⟩ := mem_primePowerIndices.mp huv
    exact Prod.ext_iff.mpr (pp.pow_inj' pu hk.ne' hv.ne' he)
  · intro a ha
    obtain ⟨hav, hyp⟩ := Finset.mem_filter.mp ha
    have hay := Nat.le_of_lt_succ (Finset.mem_range.mp hav)
    obtain ⟨p,hp,k,hk,pp,hpositive,hpow⟩ := (isPrimePow_nat_iff_bounded a).1 hyp
    exact ⟨(p,k), mem_primePowerIndices.mpr
      ⟨hp.trans hay, hk.trans hay, pp, hpositive, hpow ▸ hay⟩, hpow⟩
  · intro pk hp
    obtain ⟨_,_,prime,hk,_⟩ := mem_primePowerIndices.mp hp
    rw [prime.pow_minFac hk.ne']

/-- Reindex the source prime-power product without duplicating any factors. -/
theorem comparator_eq_primePowerProduct (m y : ℕ) :
    comparator m y = ∏ pk ∈ primePowerIndices y, pk.1 ^ m.gcd (pk.1 ^ pk.2-1) :=
  (prod_primePowers y fun p a => p ^ m.gcd (a-1)).symm

/-- The von Mangoldt step at an integral cutoff. -/
noncomputable def primePowerSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (y+1), χ (a : ZMod q) * (vonMangoldt a : ℂ)

/-- A positive integer is one in the residue ring exactly when its predecessor is divisible. -/
theorem cast_eq_one_iff_dvd (a q : ℕ) (ha : 1 ≤ a) :
    (a : ZMod q) = 1 ↔ q ∣ a-1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => (Nat.modEq_iff_dvd' ha).1 h.symm, fun h => ((Nat.modEq_iff_dvd' ha).2 h).symm⟩

/-- Orthogonality at each divisor modulus and the totient divisor sum give
the original gcd weight. -/
theorem sum_character_values (m a : ℕ) (hm : 0 < m) (ha : 1 ≤ a) :
    ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) = (m.gcd (a-1) : ℂ) := by
  classical
  calc
    _ = ∑ q ∈ m.divisors, if q ∣ a-1 then (q.totient : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      let : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
      simp only [DirichletCharacter.sum_characters_eq, cast_eq_one_iff_dvd a q ha]
    _ = ∑ q ∈ (m.gcd (a-1)).divisors, (q.totient : ℂ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      have hg : (m.gcd (a-1)) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm).ne'
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hm.ne', hg]
    _ = _ := by exact_mod_cast Nat.sum_totient (m.gcd (a-1))

/-- The comparator is positive even at an empty cutoff. -/
theorem comparator_positive (m y : ℕ) : 0 < comparator m y :=
  Finset.prod_pos fun a _ => pow_pos (Nat.minFac_pos a) _

/-- The exact logarithm of the original gcd comparator is the sum of
the prime-power steps over every character of every divisor modulus. -/
theorem log_comparator_eq_sum (m y : ℕ) (hm : 0 < m) :
    (Real.log (comparator m y : ℝ) : ℂ) =
      ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, primePowerSum χ y := by
  classical
  have fac (a : ℕ) : ((a.minFac : ℝ) ^ m.gcd (a-1)) ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.minFac_pos a).ne')
  unfold comparator primePowerSum
  push_cast
  rw [Real.log_prod (fun a _ => fac a)]
  simp only [Real.log_pow, Complex.ofReal_sum, Complex.ofReal_mul]
  conv_rhs =>
    arg 2
    intro q
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [← Finset.sum_mul, Complex.ofReal_natCast]
  by_cases hp : IsPrimePow a
  · rw [ite_eq_left hp, sum_character_values m a hm hp.one_lt.le, vonMangoldt_apply, ite_eq_left hp]
  · rw [ite_eq_right hp, vonMangoldt_eq_zero_iff.mpr hp, Complex.ofReal_zero]
    simp

/-- The principal contribution in the report’s normalization. -/
noncomputable def principalCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

/-- Centered character estimates at the two cutoffs for a single modulus. -/
def HasModulusCharacterBounds (q n : ℕ) (C L : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ q) (y : ℕ), y = n ∨ y = 2*n →
    ‖primePowerSum χ y - principalCoefficient χ * (y : ℂ)‖ ≤ C * Real.sqrt y * L^2

/-- The centered character hypothesis at all divisor moduli. -/
def HasCharacterBounds (m n : ℕ) (C L : ℝ) : Prop :=
  ∀ q ∈ m.divisors, HasModulusCharacterBounds q n C L

/-- The principal terms cancel in the signed difference for an individual character. -/
theorem character_difference_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (C L : ℝ)
    (h₁ : ‖primePowerSum χ n - principalCoefficient χ * (n : ℂ)‖ ≤ C * Real.sqrt n * L^2)
    (h₂ : ‖primePowerSum χ (2*n) - principalCoefficient χ * ((2*n : ℕ) : ℂ)‖ ≤
      C * Real.sqrt (2*n : ℕ) * L^2) :
    ‖primePowerSum χ (2*n) - 2*primePowerSum χ n‖ ≤ C*(2+Real.sqrt 2)*Real.sqrt n*L^2 := by
  have eq : primePowerSum χ (2*n) - 2*primePowerSum χ n =
      (primePowerSum χ (2*n) - principalCoefficient χ * ((2*n : ℕ) : ℂ)) -
          2*(primePowerSum χ n - principalCoefficient χ * (n : ℂ)) := by
    push_cast
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  push_cast at h₂ ⊢
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h₂
  linear_combination 2*h₁ + h₂

/-- Sum the centered differences over all characters at a single positive modulus. -/
theorem norm_character_difference_sum_le (n q : ℕ) (C L : ℝ) (hq : 0 < q)
    (h : HasModulusCharacterBounds q n C L) :
    ‖∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n)‖ ≤
      (q.totient : ℝ)*(C*(2+Real.sqrt 2)*Real.sqrt n*L^2) := by
  let : NeZero q := ⟨hq.ne'⟩
  refine (norm_sum_le_of_le _ (n := fun _ => C*(2+Real.sqrt 2)*Real.sqrt n*L^2)
    (fun χ _ => character_difference_le χ n C L (h χ n (.inl rfl)) (h χ (2*n) (.inr rfl)))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

/-- The linear principal terms cancel before taking the absolute value.
The remaining fixed sum has exactly m character terms. -/
theorem log_comparator_difference_le (m n : ℕ) (C L : ℝ) (hm : 0 < m)
    (h : HasCharacterBounds m n C L) :
    |Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ)| ≤
      C*(2+Real.sqrt 2)*(m : ℝ)*Real.sqrt n*L^2 := by
  classical
  let r : ℝ := C*(2+Real.sqrt 2)*Real.sqrt n*L^2
  have expand : ((Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ) : ℝ) : ℂ) =
      ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [log_comparator_eq_sum _ _ hm, log_comparator_eq_sum _ _ hm]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  change ‖Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ)‖ ≤ _
  rw [← Complex.norm_real, expand]
  calc
    _ ≤ ∑ q ∈ m.divisors, (q.totient : ℝ)*r :=
      norm_sum_le_of_le _ fun q hq =>
        norm_character_difference_sum_le n q C L (Nat.pos_of_mem_divisors hq) (h q hq)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
      unfold r
      ring

/-- The real Chebyshev sum over prime powers in the selected residue. -/
noncomputable def logarithmicProgression (y r : ℕ) : ℝ :=
  ∑ pk ∈ primePowerIndices y,
    if (pk.1^pk.2-1) % r = 0 then Real.log (pk.1 : ℝ) else 0

/-- The full character sum at one modulus is the totient times the actual
Chebyshev column, with the residue test used by the comparator. -/
theorem character_sum_eq_progression (q y : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, primePowerSum χ y) =
      (q.totient : ℂ) * (logarithmicProgression y q : ℂ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ a ∈ (Finset.range (y+1)).filter IsPrimePow,
          if (a-1)%q = 0 then (q.totient : ℂ) * (Real.log (a.minFac : ℝ) : ℂ) else 0 := by
      unfold primePowerSum
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul]
      by_cases ha : IsPrimePow a
      · rw [ite_eq_left ha, DirichletCharacter.sum_characters_eq, vonMangoldt_apply, ite_eq_left ha]
        simp only [cast_eq_one_iff_dvd a q ha.one_lt.le, Nat.dvd_iff_mod_eq_zero]
        split <;> simp
      · simp [ha, vonMangoldt_eq_zero_iff.mpr ha]
    _ = ∑ pk ∈ primePowerIndices y,
          if (pk.1^pk.2-1)%q = 0 then (q.totient : ℂ) * (Real.log (pk.1 : ℝ) : ℂ) else 0 :=
      (sum_primePowers y fun p a =>
        if (a-1)%q = 0 then (q.totient : ℂ) * (Real.log (p : ℝ) : ℂ) else 0).symm
    _ = _ := by
      unfold logarithmicProgression
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pk _
      split <;> simp_all

/-- Dividing by the positive totient gives a bound for one progression
with the same constant as for an individual character difference. -/
theorem logarithmic_progression_difference_le (n q : ℕ) (C L : ℝ)
    (hqpos : 0 < q) (h : HasModulusCharacterBounds q n C L) :
    |logarithmicProgression (2*n) q - 2 * logarithmicProgression n q| ≤
      C*(2+Real.sqrt 2)*Real.sqrt n*L^2 := by
  classical
  have hsum := norm_character_difference_sum_le n q C L hqpos h
  have heq : (∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n)) =
      (q.totient : ℂ) * ((logarithmicProgression (2*n) q - 2*logarithmicProgression n q : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, character_sum_eq_progression _ _ hqpos,
      character_sum_eq_progression _ _ hqpos]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast Nat.totient_pos.mpr hqpos)

/-- Allow one additional unit for rounding at any scale at least one. -/
theorem logarithmic_progression_budget (n q : ℕ) (hq : 0 < q) {L : ℝ} (hL : 1 ≤ L)
    (h : HasModulusCharacterBounds q n 6500 L) :
    |logarithmicProgression (2*n) q - 2*logarithmicProgression n q| + 1 ≤
      45500*((n.sqrt : ℝ)+1)*L^2/2 := by
  have hT : 1 ≤ ((n.sqrt : ℝ)+1)*L^2 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (one_le_pow₀ hL)
  have h₂ : Real.sqrt 2 ≤ (29 : ℝ)/20 := (Real.sqrt_le_iff).2 (by norm_num)
  have hCoef : (6500 : ℝ)*(2+Real.sqrt 2) ≤ 22425 := by linarith only [h₂]
  calc
    _ ≤ 6500*(2+Real.sqrt 2)*Real.sqrt n*L^2+1 :=
      add_le_add_left (logarithmic_progression_difference_le n q 6500 L hq h) _
    _ ≤ 22425*((n.sqrt : ℝ)+1)*L^2+1 := by
      have hRoot := Real.real_sqrt_le_nat_sqrt_succ (a := n)
      gcongr
    _ ≤ _ := by linarith only [hT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedCharacterTransfer
