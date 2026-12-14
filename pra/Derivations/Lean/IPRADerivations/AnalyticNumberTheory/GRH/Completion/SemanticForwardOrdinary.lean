import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardCharacters

/-!
# The standard truth of `RiemannIPRA.RH` implies the Riemann hypothesis

`SemanticForward.dirichlet_grh_of_literal_grh` shows that the truth of the sentence
`RiemannIPRA.GRH` in the standard natural numbers implies the usual Dirichlet GRH. Its proof uses the
sentence at one place only (`SemanticForwardProgram.literal_gap_bound`), and there it uses the
vanishing of the compiled excess at a single degree offset `d = m - 1`. This module states the
argument with that single hypothesis, so that it applies to the sentence `RiemannIPRA.RH`, which is
the case `d = 0`.

* `VanishesAt d`: the compiled excess vanishes at degree offset `d` and every cutoff offset.
* `gap_of_value`, `log_gap_bound`, `dyadic_gap_bound`, `dyadic_isBigO`: the three estimates of
  `SemanticForwardLogGaps`, `SemanticForwardChebyshev` and `SemanticForwardCharacters`, from
  `VanishesAt (m - 1)` in place of the truth of the whole sentence. The proofs are those of the
  cited modules with the hypothesis localized.
* `LFunction_ne_zero_of_vanishing`: if the excess vanishes at degree offset `k`, every Dirichlet
  `L`-function of a character modulo `k + 1` is nonzero for `1/2 < re s < 1`.
* `riemannZeta_ne_zero_of_literal_rh`: if `RiemannIPRA.RH` is true in the standard natural numbers,
  the Riemann zeta function has no zero with `1/2 < re s`.
* `riemannHypothesis_of_zeroFreeRight`: nonvanishing to the right of the critical line implies
  Mathlib's `RiemannHypothesis`, by the functional equation.
* `riemannHypothesis_of_literal_rh`, `riemannHypothesis_of_derivation`: the truth of the sentence,
  and hence the existence of a derivation `[] ⊢[PRAAx] RiemannIPRA.RH`, implies `RiemannHypothesis`.

Nothing here proves the Riemann hypothesis or the sentence. The statements say what a derivation
of the sentence would mean.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardOrdinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (naturalTerms naturalTerms_sound packetArgs rh_reading)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.Discrete (Data delta read_test)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open Finset Filter Asymptotics
open DirichletCharacter
open SemanticForwardProgram SemanticForwardLogGaps SemanticForwardChebyshev
open SemanticForwardDirichlet SemanticForwardMellin
open SemanticForwardCharacters (sum_coeff)

open private log2_le_two_mul_log assemble abs_chebyshev_sub_even_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardChebyshev

/-- The compiled excess of the arithmetic sentences vanishes at degree offset `d` and at every
cutoff offset. For `d = 0` this is the truth of `RiemannIPRA.RH` in the standard natural numbers;
for all `d` together it is the truth of `RiemannIPRA.GRH`. -/
def VanishesAt (d : ℕ) : Prop :=
  ∀ t : ℕ, value RiemannIPRA.excess (packetArgs d 0 0 1 t) = 0

/-- The content of the vanishing of the excess at one pair of offsets. -/
theorem gap_of_value {d t : ℕ} (hv : value RiemannIPRA.excess (packetArgs d 0 0 1 t) = 0) :
    delta (Nat.log2 (productValue (d + 1) (2 * (t + 100))))
        (2 * Nat.log2 (productValue (d + 1) (t + 100))) ^ 2 ≤
      (t + 100) * (4000 * (d + 1 + 1) ^ 4 * (1 + Nat.log2 (2 * (t + 100))) ^ 2) ^ 2 := by
  have h1 := (read_test ⟨d, 0, 0, 1⟩ t).1 hv
  simpa only [Data.test, Data.gap, Data.cost, Data.logP, logProduct_value, allowance_value] using h1

/-- `SemanticForwardLogGaps.log_gap_bound` from the vanishing at the one degree offset `m - 1`. -/
theorem log_gap_bound {m n : ℕ} (hm : 1 ≤ m) (hv : VanishesAt (m - 1)) (hn : 100 ≤ n) :
    |logProduct m (2 * n) - 2 * logProduct m n| ≤
      Real.log 2 * (√(n : ℝ) * (4000 * ((m : ℝ) + 1) ^ 4 * (1 + (Nat.log2 (2 * n) : ℝ)) ^ 2) + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 100 := ⟨n - 100, by omega⟩
  have hv' : VanishesAt d := by simpa using hv
  set L₂ := Nat.log2 (productValue (d + 1) (2 * (t + 100)))
  set L₁ := Nat.log2 (productValue (d + 1) (t + 100))
  set D := delta L₂ (2 * L₁)
  set B : ℕ := 4000 * (d + 1 + 1) ^ 4 * (1 + Nat.log2 (2 * (t + 100))) ^ 2
  have hD₁ : (L₂ : ℝ) ≤ 2 * L₁ + D := by exact_mod_cast (by unfold D delta; omega : L₂ ≤ 2 * L₁ + D)
  have hD₂ : (2 : ℝ) * L₁ ≤ L₂ + D := by exact_mod_cast (by unfold D delta; omega : 2 * L₁ ≤ L₂ + D)
  have hDle : (D : ℝ) ≤ √((t + 100 : ℕ) : ℝ) *
      (4000 * (((d + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 + (Nat.log2 (2 * (t + 100)) : ℝ)) ^ 2) := by
    have h1 := Real.le_sqrt_of_sq_le (by exact_mod_cast gap_of_value (hv' t) :
      (D : ℝ) ^ 2 ≤ ((t + 100 : ℕ) : ℝ) * (B : ℝ) ^ 2)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h1
    exact h1.trans_eq (by unfold B; push_cast; ring)
  obtain ⟨b₂l, b₂u⟩ := log2_bounds (productValue_pos (d + 1) (2 * (t + 100)))
  obtain ⟨b₁l, b₁u⟩ := log2_bounds (productValue_pos (d + 1) (t + 100))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : |logProduct (d + 1) (2 * (t + 100)) - 2 * logProduct (d + 1) (t + 100)| ≤
      Real.log 2 * ((D : ℝ) + 2) := by
    rw [logProduct, logProduct, abs_le]; constructor <;> nlinarith
  exact key.trans (by gcongr)

/-- `SemanticForwardChebyshev.dyadic_gap_bound` from the vanishing at the degree offset `m - 1`. -/
theorem dyadic_gap_bound {m : ℕ} (hm : 1 ≤ m) (hv : VanishesAt (m - 1)) {K : ℕ} (hK : 200 ≤ K) :
    |chebyshev m K - 2 * chebyshev m (K / 2)| ≤
      40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * Real.log K ^ 2 := by
  set N := K / 2
  have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (200 : ℝ) ≤ K := by exact_mod_cast hK
  have hs1 : 1 ≤ √(K : ℝ) := (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hℓ1 : 1 ≤ Real.log (K : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans (by linarith))
  have hsqrtN : √(N : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ K))
  have hsq1 : (Nat.sqrt N : ℝ) ≤ √(K : ℝ) := Real.nat_sqrt_le_real_sqrt.trans hsqrtN
  have hsq2 : (Nat.sqrt (2 * N) : ℝ) ≤ √(K : ℝ) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 * N ≤ K)))
  have hlog1 : Real.log (N : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast (by omega : N ≤ K))
  have hlog2 : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * N)) (by exact_mod_cast (by omega : 2 * N ≤ K))
  have hb1 : (Nat.log2 N : ℝ) ≤ 2 * Real.log (K : ℝ) :=
    (log2_le_two_mul_log (by omega : 0 < N)).trans (by linarith)
  have hb2 : (Nat.log2 (2 * N) : ℝ) ≤ 2 * Real.log (K : ℝ) :=
    (log2_le_two_mul_log (by omega : 0 < 2 * N)).trans (by linarith)
  have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have F1 := log_gap_bound hm hv (by omega : 100 ≤ N)
  have F2 := abs_logProduct_sub_chebyshev_le hm (2 * N)
  have F3 : 2 * |logProduct m N - chebyshev m N| ≤
      2 * ((m : ℝ) * (Nat.sqrt N : ℝ) * (Nat.log2 N : ℝ) * Real.log N) := by
    linarith [abs_logProduct_sub_chebyshev_le hm N]
  have F4 := abs_chebyshev_sub_even_le hm K
  have habs : |chebyshev m K - 2 * chebyshev m N| ≤
      |chebyshev m K - chebyshev m (2 * N)| + |logProduct m (2 * N) - chebyshev m (2 * N)| +
        |logProduct m (2 * N) - 2 * logProduct m N| + 2 * |logProduct m N - chebyshev m N| := by
    rw [show chebyshev m K - 2 * chebyshev m N =
      (chebyshev m K - chebyshev m (2 * N)) - (logProduct m (2 * N) - chebyshev m (2 * N)) +
        (logProduct m (2 * N) - 2 * logProduct m N) + 2 * (logProduct m N - chebyshev m N) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl
  have hA := assemble hM1 hs1 hℓ1 hl2
    (Real.sqrt_nonneg (N : ℝ)) hsqrtN (Nat.cast_nonneg (Nat.log2 (2 * N))) hb2
    (Nat.cast_nonneg (Nat.log2 N)) hb1 hsq2 hsq1 (Real.log_natCast_nonneg (2 * N)) hlog2
    (Real.log_natCast_nonneg N) hlog1
  exact habs.trans ((add_le_add (add_le_add (add_le_add F4 F2) F1) F3).trans hA)

/-- `SemanticForwardCharacters.dyadic_isBigO` from the vanishing at the degree offset `m - 1`. -/
theorem dyadic_isBigO {m : ℕ} (hm : 1 ≤ m) (hv : VanishesAt (m - 1)) {r : ℝ} (hr : 1 / 2 < r) :
    (fun K : ℕ => ∑ n ∈ Icc 1 K, coeff m n - 2 * ∑ n ∈ Icc 1 (K / 2), coeff m n) =O[atTop]
      fun K : ℕ => (K : ℝ) ^ r := by
  set ε : ℝ := (r - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine IsBigO.of_bound (40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2) ?_
  filter_upwards [eventually_ge_atTop 200] with K hK
  rw [sum_coeff, sum_coeff, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) r)]
  refine (dyadic_gap_bound hm hv hK).trans ?_
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog : Real.log K ≤ (K : ℝ) ^ ε / ε := Real.log_le_rpow_div hKpos.le hε0
  have hlog0 : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have hpow : √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 = (K : ℝ) ^ r / ε ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le, ← mul_div_assoc,
      Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]
    congr 2; push_cast; rw [hε]; ring
  calc 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * Real.log K ^ 2
      ≤ 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 := by gcongr
    _ = 40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2 * (K : ℝ) ^ r := by rw [_root_.mul_assoc, hpow]; ring

/-- **One modulus.** If the compiled excess vanishes at degree offset `k`, then every Dirichlet
`L`-function of a character modulo `k + 1` is nonzero in the open right half of the critical
strip. -/
theorem LFunction_ne_zero_of_vanishing {k : ℕ} (hv : VanishesAt k)
    (χ : DirichletCharacter ℂ (k + 1)) {s : ℂ} (h1 : 1 / 2 < s.re) (h2 : s.re < 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_dyadic_isBigO (by omega : 1 ≤ k + 1)
    (fun r hr => dyadic_isBigO (by omega) (by simpa using hv) hr)
    (Nat.add_sub_cancel k 1 ▸ pred_mem_divisorIndex (by omega : 1 ≤ k + 1)) χ h1 h2

/-- The truth of `RiemannIPRA.RH` in the standard natural numbers is the vanishing at offset zero. -/
theorem vanishesAt_zero_iff : naturalTerms.Holds RiemannIPRA.RH Fin.elim0 ↔ VanishesAt 0 :=
  rh_reading

/-- **The zeta function.** If the sentence `RiemannIPRA.RH` is true in the standard natural numbers,
the Riemann zeta function has no zero to the right of the critical line. -/
theorem riemannZeta_ne_zero_of_literal_rh (h : naturalTerms.Holds RiemannIPRA.RH Fin.elim0)
    {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h2 | h2
  · have key := LFunction_ne_zero_of_vanishing (k := 0) (vanishesAt_zero_iff.1 h)
      (1 : DirichletCharacter ℂ (0 + 1)) hs h2
    have e : LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta := LFunction_modOne_eq
    exact e ▸ key
  · exact riemannZeta_ne_zero_of_one_le_re h2

/-- Nonvanishing of the zeta function to the right of the critical line implies Mathlib's
`RiemannHypothesis`: a zero to the left that is not a trivial zero is reflected to the right by the
functional equation. -/
theorem riemannHypothesis_of_zeroFreeRight
    (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hs0 htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set t : ℂ := 1 - s with ht
    have htre : 1 / 2 < t.re := by
      have : t.re = 1 - s.re := by simp [ht]
      linarith
    have hts : ∀ n : ℕ, t ≠ -(n : ℂ) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have ht1 : t ≠ 1 := by
      intro h1
      have hs : s = 0 := by
        have : s = 1 - t := by rw [ht]; ring
        rw [this, h1]; ring
      rw [hs, riemannZeta_zero] at hs0
      norm_num at hs0
    have fe := riemannZeta_one_sub hts ht1
    have e : 1 - t = s := by rw [ht]; ring
    rw [e, hs0] at fe
    have hz : riemannZeta t ≠ 0 := h t htre
    have hG : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero hts
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpow : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun hc => (mul_ne_zero two_ne_zero hpi) hc.1
    have hcos : Complex.cos (Real.pi * t / 2) = 0 := by
      have h0 := fe.symm
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · rcases mul_eq_zero.1 h0 with h0 | h0
          · rcases mul_eq_zero.1 h0 with h0 | h0
            · exact absurd h0 two_ne_zero
            · exact absurd h0 hpow
          · exact absurd h0 hG
        · exact h0
      · exact absurd h0 hz
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
    have htk : t = 2 * (k : ℂ) + 1 := by
      have h2 : (Real.pi : ℂ) * t = (2 * (k : ℂ) + 1) * Real.pi := by
        have := congrArg (fun z : ℂ => z * 2) hk
        simpa [div_mul_cancel₀] using this
      have h3 : (Real.pi : ℂ) * t = Real.pi * (2 * (k : ℂ) + 1) := by rw [h2]; ring
      exact mul_left_cancel₀ hpi h3
    have hre : t.re = 2 * (k : ℝ) + 1 := by
      rw [htk]; simp
    have hk0 : 0 ≤ k := by
      by_contra hneg
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith
    have hk1 : 1 ≤ k := by
      rcases eq_or_lt_of_le hk0 with h0 | hpos
      · exact absurd (by rw [htk, ← h0]; simp) ht1
      · omega
    apply htriv
    refine ⟨(k - 1).toNat, ?_⟩
    have hcast : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
      have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hs' : s = 1 - t := by rw [ht]; ring
    rw [hs', htk, hcast]; ring
  · exact h s hgt hs0

/-- **The truth of the sentence implies the Riemann hypothesis.** -/
theorem riemannHypothesis_of_literal_rh (h : naturalTerms.Holds RiemannIPRA.RH Fin.elim0) :
    RiemannHypothesis :=
  riemannHypothesis_of_zeroFreeRight fun _ hs => riemannZeta_ne_zero_of_literal_rh h hs

/-- **A derivation implies the Riemann hypothesis.** If the sentence `RiemannIPRA.RH` has a
derivation in iPRA, then Mathlib's `RiemannHypothesis` holds: iPRA is sound for the standard
natural numbers, and there the sentence implies the hypothesis. -/
theorem riemannHypothesis_of_derivation
    (d : ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) : RiemannHypothesis :=
  riemannHypothesis_of_literal_rh (naturalTerms_sound d Fin.elim0 (fun _ hB => nomatch hB))

#print axioms LFunction_ne_zero_of_vanishing
#print axioms riemannZeta_ne_zero_of_literal_rh
#print axioms riemannHypothesis_of_zeroFreeRight
#print axioms riemannHypothesis_of_derivation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardOrdinary
