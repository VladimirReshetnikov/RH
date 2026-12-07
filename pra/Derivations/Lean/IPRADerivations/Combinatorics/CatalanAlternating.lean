import IPRADerivations.Combinatorics.CatalanTouchard
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The alternating binomial transform of `C(k, ⌊k/2⌋)`

Packet: `combinatorics/catalan_numbers_ipra_2026-11-16` (theorem "Alternating binomial transform",
(2.17)): `Cat_n = ∑_k (−1)^k 2^{n − k} C(n, k) C(k, ⌊k/2⌋)`. Separating even `k = 2j` and odd
`k = 2j + 1`, in natural numbers this is

  `E(n) = Cat_n + O(n)`,  `E(n) = ∑_j C(n, 2j) 2^{n − 2j} C(2j, j)`,
                          `O(n) = ∑_j C(n, 2j + 1) 2^{n − 2j − 1} C(2j + 1, j)`.

The packet proves (2.17) by generating functions. Here both halves are evaluated by creative
telescoping, as for `Combinatorics/CatalanTouchard`:

* `E(n) = C(2n, n)` (`even_sum`), from the certificate `V(j) = 4j² e(n + 1, j)` for
  `(n + 1) E(n + 1) = 2(2n + 1) E(n)`;
* `O(n) = n Cat_n = C(2n, n + 1)` (`odd_sum`), from the certificate `V(j) = 4j(j + 1) o(n + 1, j)`
  for `n(n + 2) O(n + 1) = 2(n + 1)(2n + 1) O(n)`;
* `alternating`: `E(n) = Cat_n + O(n)`, since `C(2n, n) = (n + 1) Cat_n`.

The ratio lemmas: `r1` (any index `i`): `(n + 1 − i) t(n + 1) = 2(n + 1) t(n)` for
`t(N) = C(N, i) 2^{N − i} w`; `r2e`, `r2o`: the step `j → j + 1` (two binomial ratios and the
ratio of `C(2j, j)`, resp. `(2j + 1) Cat_j`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Combinatorics.CatalanAlternating

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb gb_zero gb_self gb_above)
open LeanProofs.IPRA.Combinatorics.Catalan (cb cb_zero cb_rec cat cat_rec cat_zero cat_spec cat_odd_binom succ_pos)
open LeanProofs.IPRA.Combinatorics.CatalanConvolution (cat_one)
open LeanProofs.IPRA.Combinatorics.CatalanTouchard (t1aux t1aux0)
open LeanProofs.IPRA.DiophantineNumberTheory.AperyRecurrence (gr gl uv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-! ## The first ratio, for any index -/

/-- `(N + 1 − i) C(N + 1, i) 2^{N + 1 − i} w = 2(N + 1) C(N, i) 2^{N − i} w`. -/
theorem r1 (N i W : PTm n) :
    Γ ⊢[PRAAx] monus (succ N) i * (gb (succ N) i * pw two (monus (succ N) i) * W) ≐
      two * succ N * (gb N i * pw two (monus N i) * W) := by
  ipra_cases (lt_or_le N i) as [hlt, hle] with [L := gl N i]
  · exact t1aux0 L (gb_above hlt)
  · exact t1aux L ((congrAp2 powF (Common.monus_succ_of_le hle) (.eqRefl two)).eqTrans (pw_succ two _))

/-- `2^{N − i} = 2^{N − (i + 2)} · 2 · 2` for `i + 2 ≤ N`. -/
theorem pw_two_step {N i : PTm n} (h : Γ ⊢[PRAAx] le (succ (succ i)) N) :
    Γ ⊢[PRAAx] pw two (monus N i) ≐ pw two (monus N (succ (succ i))) * two * two := by
  have e := (Common.monus_succ_of_lt (lt_of_le_of_lt (le_succ_self i) h)).eqTrans
    (congrSucc (Common.monus_succ_of_lt h))
  ipra_rw! [e, pw_succ two (succ (monus N (succ (succ i)))), pw_succ two (monus N (succ (succ i)))]

/-! ## The even terms `e(N, j) = C(N, 2j) 2^{N − 2j} C(2j, j)` -/

abbrev et {n : ℕ} (N k : PTm n) : PTm n := gb N (k + k) * pw two (monus N (k + k)) * cb k

theorem et_zero {N k : PTm n} (h : Γ ⊢[PRAAx] le (succ N) (k + k)) : Γ ⊢[PRAAx] et N k ≐ zero := by
  dsimp only [et]
  ipra_rw! [gb_above h]

theorem e2aux {G0 Ga Gb Gb' Pb P0 C Cs K U V : PTm n} (E : Γ ⊢[PRAAx] Gb' ≐ Gb)
    (r₁ : Γ ⊢[PRAAx] succ (K + K) * Ga ≐ U * G0) (r₂ : Γ ⊢[PRAAx] succ (succ (K + K)) * Gb ≐ V * Ga)
    (cr : Γ ⊢[PRAAx] succ K * Cs ≐ two * succ (two * K) * C) (hp : Γ ⊢[PRAAx] P0 ≐ Pb * two * two) :
    Γ ⊢[PRAAx] num 4 * (succ K * succ K) * (Gb' * Pb * Cs) ≐ U * V * (G0 * P0 * C) := by
  refine mul_cancel (succ_pos (K + K)) ?_
  ipra_lc (2 * 𝔞 K + 1) * 4 * (𝔞 K + 1) ^ 2 * 𝔞 Pb * 𝔞 Cs * natEq E +
    2 * (2 * 𝔞 K + 1) * 𝔞 Pb * (𝔞 K + 1) * 𝔞 Cs * natEq r₂ + 2 * (2 * 𝔞 K + 1) * 𝔞 Pb * 𝔞 V * 𝔞 Ga * natEq cr +
    4 * (2 * 𝔞 K + 1) * 𝔞 Pb * 𝔞 V * 𝔞 C * natEq r₁ - (2 * 𝔞 K + 1) * 𝔞 U * 𝔞 V * 𝔞 G0 * 𝔞 C * natEq hp

/-- `4(k + 1)² e(N, k + 1) = (N − 2k)(N − 2k − 1) e(N, k)`. -/
theorem r2e (N k : PTm n) :
    Γ ⊢[PRAAx] num 4 * (succ k * succ k) * et N (succ k) ≐ monus N (k + k) * monus N (succ (k + k)) * et N k := by
  have hi : Γ ⊢[PRAAx] (succ k + succ k) ≐ (succ (succ (k + k))) := by ipra_ring
  have E := congrGb (.eqRefl N) hi
  have Ep := congrAp2 powF (congrMonus (.eqRefl N) hi) (.eqRefl two)
  ipra_cases (lt_or_le (succ (k + k)) N) as [hlt, hl] with [hi, E, Ep]
  · have hp := (pw_two_step hlt).eqTrans (congrMul (congrMul Ep.eqSymm (.eqRefl _)) (.eqRefl _))
    exact e2aux E (gr N (k + k)) (gr N (succ (k + k))) (cb_rec k) hp
  · have tz := et_zero (le_congr (.eqRefl _) hi.eqSymm (Common.succ_le_succ hl))
    have hm : _ ⊢[PRAAx] monus N (succ (k + k)) ≐ zero := hl
    ipra_rw! [tz, hm]

theorem eaux {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ K) * tp ≐ u * v * T)
    (hu : Γ ⊢[PRAAx] succ N ≐ (K + K) + u) (hv : Γ ⊢[PRAAx] v * u + u ≐ u * u) :
    Γ ⊢[PRAAx] succ N * succ N * T + num 4 * (succ K * succ K) * tp ≐
      two * succ N * (two * N + one) * t0 + num 4 * (K * K) * T := by
  have r₁ := natEq hR1; have r₂ := natEq hR2; have e := natEq hu; have f := natEq hv
  apply deriveNat; ipra_simps
  have eN : Groth.ι (Q.mk Γ N) = 2 * Groth.ι (Q.mk Γ K) + Groth.ι (Q.mk Γ u) - 1 := by linear_combination e
  rw [eN] at r₁ ⊢
  linear_combination r₂ + (2 * (2 * 𝔞 K + 𝔞 u - 1) + 1) * r₁ + 𝔞 T * f

theorem eaux0 {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ K) * tp ≐ u * v * T) (hT : Γ ⊢[PRAAx] T ≐ zero) :
    Γ ⊢[PRAAx] succ N * succ N * T + num 4 * (succ K * succ K) * tp ≐
      two * succ N * (two * N + one) * t0 + num 4 * (K * K) * T := by
  ipra_lc natEq hR2 + (2 * 𝔞 N + 1) * natEq hR1 +
    ((𝔞 N + 1) ^ 2 + 𝔞 u * 𝔞 v - (2 * 𝔞 N + 1) * 𝔞 u - 4 * 𝔞 K ^ 2) * natEq hT

/-- `(n + 1)² e(n + 1, k) + V(k + 1) = 2(n + 1)(2n + 1) e(n, k) + V(k)`, `V(k) = 4k² e(n + 1, k)`. -/
theorem ept (N k : PTm n) :
    Γ ⊢[PRAAx] succ N * succ N * et (succ N) k + num 4 * (succ k * succ k) * et (succ N) (succ k) ≐
      two * succ N * (two * N + one) * et N k + num 4 * (k * k) * et (succ N) k := by
  have hR1 := r1 (Γ := Γ) N (k + k) (cb k)
  have hR2 := (r2e (Γ := Γ) (succ N) k).eqTrans (congrMul (congrMul (.eqRefl _) (succ_monus_succ _ _)) (.eqRefl _))
  ipra_cases (lt_or_le (succ N) (k + k)) as [hlt, hle] with [hR1, hR2]
  · exact eaux0 hR1 hR2 (et_zero hlt)
  · exact eaux hR1 hR2 (eq_add_of_le hle) (uv N (k + k))

/-! ## The odd terms `o(N, j) = C(N, 2j + 1) 2^{N − 2j − 1} (2j + 1) Cat_j` -/

abbrev ot {n : ℕ} (N k : PTm n) : PTm n :=
  gb N (succ (k + k)) * pw two (monus N (succ (k + k))) * (succ (two * k) * cat k)

theorem ot_zero {N k : PTm n} (h : Γ ⊢[PRAAx] le (succ N) (succ (k + k))) : Γ ⊢[PRAAx] ot N k ≐ zero := by
  dsimp only [ot]
  ipra_rw! [gb_above h]

theorem o2aux {G0 Ga Gb Gb' Pb P0 C Cs K U V : PTm n} (E : Γ ⊢[PRAAx] Gb' ≐ Gb)
    (r₁ : Γ ⊢[PRAAx] succ (succ (K + K)) * Ga ≐ U * G0)
    (r₂ : Γ ⊢[PRAAx] succ (succ (succ (K + K))) * Gb ≐ V * Ga)
    (cr : Γ ⊢[PRAAx] succ (succ K) * Cs ≐ two * succ (two * K) * C) (hp : Γ ⊢[PRAAx] P0 ≐ Pb * two * two) :
    Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * (Gb' * Pb * (succ (two * succ K) * Cs)) ≐
      U * V * (G0 * P0 * (succ (two * K) * C)) := by
  refine mul_cancel (succ_pos (succ (succ (K + K)))) ?_
  ipra_lc (2 * 𝔞 K + 3) * 4 * (𝔞 K + 1) * (𝔞 K + 2) * 𝔞 Pb * (2 * 𝔞 K + 3) * 𝔞 Cs * natEq E +
    4 * (𝔞 K + 1) * (𝔞 K + 2) * (2 * 𝔞 K + 3) * 𝔞 Pb * 𝔞 Cs * natEq r₂ +
    4 * (𝔞 K + 1) * (2 * 𝔞 K + 3) * 𝔞 Pb * 𝔞 V * 𝔞 Ga * natEq cr +
    4 * (2 * 𝔞 K + 3) * (2 * 𝔞 K + 1) * 𝔞 Pb * 𝔞 V * 𝔞 C * natEq r₁ -
    (2 * 𝔞 K + 3) * (2 * 𝔞 K + 1) * 𝔞 U * 𝔞 V * 𝔞 G0 * 𝔞 C * natEq hp

/-- `4(k + 1)(k + 2) o(N, k + 1) = (N − 2k − 1)(N − 2k − 2) o(N, k)`. -/
theorem r2o (N k : PTm n) :
    Γ ⊢[PRAAx] num 4 * (succ k * succ (succ k)) * ot N (succ k) ≐
      monus N (succ (k + k)) * monus N (succ (succ (k + k))) * ot N k := by
  have hi : Γ ⊢[PRAAx] (succ (succ k + succ k)) ≐ (succ (succ (succ (k + k)))) := by ipra_ring
  have E := congrGb (.eqRefl N) hi
  have Ep := congrAp2 powF (congrMonus (.eqRefl N) hi) (.eqRefl two)
  ipra_cases (lt_or_le (succ (succ (k + k))) N) as [hlt, hl] with [hi, E, Ep]
  · have hp := (pw_two_step hlt).eqTrans (congrMul (congrMul Ep.eqSymm (.eqRefl _)) (.eqRefl _))
    exact o2aux E (gr N (succ (k + k))) (gr N (succ (succ (k + k)))) (cat_rec k) hp
  · have tz := ot_zero (le_congr (.eqRefl _) hi.eqSymm (Common.succ_le_succ hl))
    have hm : _ ⊢[PRAAx] monus N (succ (succ (k + k))) ≐ zero := hl
    ipra_rw! [tz, hm]

theorem oaux {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * tp ≐ u * v * T)
    (hu : Γ ⊢[PRAAx] succ N ≐ succ (K + K) + u) (hv : Γ ⊢[PRAAx] v * u + u ≐ u * u) :
    Γ ⊢[PRAAx] N * (N + two) * T + num 4 * (succ K * succ (succ K)) * tp ≐
      two * succ N * (two * N + one) * t0 + num 4 * (K * succ K) * T := by
  have r₁ := natEq hR1; have r₂ := natEq hR2; have e := natEq hu; have f := natEq hv
  apply deriveNat; ipra_simps
  have eN : Groth.ι (Q.mk Γ N) = 2 * Groth.ι (Q.mk Γ K) + Groth.ι (Q.mk Γ u) := by linear_combination e
  rw [eN] at r₁ ⊢
  linear_combination r₂ + (2 * (2 * 𝔞 K + 𝔞 u) + 1) * r₁ + 𝔞 T * f

theorem oaux0 {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * tp ≐ u * v * T) (hT : Γ ⊢[PRAAx] T ≐ zero) :
    Γ ⊢[PRAAx] N * (N + two) * T + num 4 * (succ K * succ (succ K)) * tp ≐
      two * succ N * (two * N + one) * t0 + num 4 * (K * succ K) * T := by
  ipra_lc natEq hR2 + (2 * 𝔞 N + 1) * natEq hR1 +
    (𝔞 N * (𝔞 N + 2) + 𝔞 u * 𝔞 v - (2 * 𝔞 N + 1) * 𝔞 u - 4 * 𝔞 K * (𝔞 K + 1)) * natEq hT

/-- `n(n + 2) o(n + 1, k) + V(k + 1) = 2(n + 1)(2n + 1) o(n, k) + V(k)`, `V(k) = 4k(k + 1) o(n + 1, k)`. -/
theorem opt (N k : PTm n) :
    Γ ⊢[PRAAx] N * (N + two) * ot (succ N) k + num 4 * (succ k * succ (succ k)) * ot (succ N) (succ k) ≐
      two * succ N * (two * N + one) * ot N k + num 4 * (k * succ k) * ot (succ N) k := by
  have hR1 := r1 (Γ := Γ) N (succ (k + k)) (succ (two * k) * cat k)
  have hR2 := (r2o (Γ := Γ) (succ N) k).eqTrans (congrMul (congrMul (.eqRefl _) (succ_monus_succ _ _)) (.eqRefl _))
  ipra_cases (lt_or_le (succ N) (succ (k + k))) as [hlt, hle] with [hR1, hR2]
  · exact oaux0 hR1 hR2 (ot_zero hlt)
  · exact oaux hR1 hR2 (eq_add_of_le hle) (uv N (succ (k + k)))

/-! ## Telescoping -/

abbrev eB : PTm 2 := et (var 1) (var 0)
abbrev oB : PTm 2 := ot (var 1) (var 0)

theorem inst2_e (k x : PTm n) : inst2 eB k x = et x k := by simp [inst2]
theorem inst2_o (k x : PTm n) : inst2 oB k x = ot x k := by simp [inst2]

abbrev phiLe {n : ℕ} (N K : PTm n) : PTm n :=
  succ N * succ N * ap2 (sumF eB) K (succ N) + num 4 * (K * K) * et (succ N) K
abbrev phiRe {n : ℕ} (N K : PTm n) : PTm n := two * succ N * (two * N + one) * ap2 (sumF eB) K N

abbrev phiLo {n : ℕ} (N K : PTm n) : PTm n :=
  N * (N + two) * ap2 (sumF oB) K (succ N) + num 4 * (K * succ K) * ot (succ N) K
abbrev phiRo {n : ℕ} (N K : PTm n) : PTm n := two * succ N * (two * N + one) * ap2 (sumF oB) K N

theorem phie_base (N : PTm n) : Γ ⊢[PRAAx] phiLe N zero ≐ phiRe N zero := by
  ipra_lc (𝔞 N + 1) ^ 2 * natEq (sum_zero (Γ := Γ) eB (succ N)) -
    2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq (sum_zero (Γ := Γ) eB N)

theorem phie_step {N K : PTm n} (ih : Γ ⊢[PRAAx] phiLe N K ≐ phiRe N K) :
    Γ ⊢[PRAAx] phiLe N (succ K) ≐ phiRe N (succ K) := by
  have s₁ := sum_succ' (Γ := Γ) eB K (succ N); have s₂ := sum_succ' (Γ := Γ) eB K N
  rw [inst2_e] at s₁ s₂
  ipra_lc natEq ih + (𝔞 N + 1) ^ 2 * natEq s₁ - 2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq s₂ + natEq (ept (Γ := Γ) N K)

theorem phio_base (N : PTm n) : Γ ⊢[PRAAx] phiLo N zero ≐ phiRo N zero := by
  ipra_lc 𝔞 N * (𝔞 N + 2) * natEq (sum_zero (Γ := Γ) oB (succ N)) -
    2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq (sum_zero (Γ := Γ) oB N)

theorem phio_step {N K : PTm n} (ih : Γ ⊢[PRAAx] phiLo N K ≐ phiRo N K) :
    Γ ⊢[PRAAx] phiLo N (succ K) ≐ phiRo N (succ K) := by
  have s₁ := sum_succ' (Γ := Γ) oB K (succ N); have s₂ := sum_succ' (Γ := Γ) oB K N
  rw [inst2_o] at s₁ s₂
  ipra_lc natEq ih + 𝔞 N * (𝔞 N + 2) * natEq s₁ - 2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq s₂ + natEq (opt (Γ := Γ) N K)

theorem phie (N K : PTm n) : Γ ⊢[PRAAx] phiLe N K ≐ phiRe N K := by
  ipra_induct K
  · exact phie_base N
  · ipra_step [ih]
    exact phie_step ih

theorem phio (N K : PTm n) : Γ ⊢[PRAAx] phiLo N K ≐ phiRo N K := by
  ipra_induct K
  · exact phio_base N
  · ipra_step [ih]
    exact phio_step ih

/-! ## The even sum -/

/-- `E(n) = ∑_{j ≤ n} C(n, 2j) 2^{n − 2j} C(2j, j)`. -/
abbrev Es {n : ℕ} (N : PTm n) : PTm n := ap2 (sumF eB) (succ N) N
/-- `O(n) = ∑_{j ≤ n} C(n, 2j + 1) 2^{n − 2j − 1} (2j + 1) Cat_j`. -/
abbrev Os {n : ℕ} (N : PTm n) : PTm n := ap2 (sumF oB) (succ N) N

/-- `(n + 1) E(n + 1) = 2(2n + 1) E(n)`. -/
theorem even_rec (N : PTm n) : Γ ⊢[PRAAx] succ N * Es (succ N) ≐ two * succ (two * N) * Es N := by
  refine mul_cancel (succ_pos N) ?_
  have s := sum_succ' (Γ := Γ) eB (succ N) N
  rw [inst2_e] at s
  ipra_lc natEq (phie (Γ := Γ) N (succ (succ N))) -
    4 * (𝔞 N + 2) ^ 2 * natEq (et_zero (Γ := Γ) (le_add_right (succ (succ N)) (succ (succ N)))) +
    2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq s +
    2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq (et_zero (Γ := Γ) (le_add_right (succ N) (succ N)))

theorem Es_zero : Γ ⊢[PRAAx] Es (zero : PTm n) ≐ cb zero := by
  have g : Γ ⊢[PRAAx] _ := (congrGb (.eqRefl (zero : PTm n)) (add_zero zero)).eqTrans (gb_zero zero)
  have p : Γ ⊢[PRAAx] _ := (congrAp2 powF (zero_monus (zero + zero)) (.eqRefl two)).eqTrans (pw_zero two)
  refine (sum_singleton eB zero).eqTrans ?_
  rw [inst2_e]
  dsimp only [et]
  ipra_rw! [g, p, cb_zero]

theorem Es_step {N : PTm n} (ih : Γ ⊢[PRAAx] Es N ≐ cb N) : Γ ⊢[PRAAx] Es (succ N) ≐ cb (succ N) := by
  refine mul_cancel (succ_pos N) ?_
  ipra_lc natEq (even_rec (Γ := Γ) N) - natEq (cb_rec (Γ := Γ) N) + 2 * (2 * 𝔞 N + 1) * natEq ih

/-- `∑_j C(n, 2j) 2^{n − 2j} C(2j, j) = C(2n, n)`. -/
theorem even_sum (N : PTm n) : Γ ⊢[PRAAx] Es N ≐ cb N := by
  ipra_induct N
  · exact Es_zero
  · ipra_step [ih]
    exact Es_step ih

/-! ## The odd sum -/

/-- `n(n + 2) O(n + 1) = 2(n + 1)(2n + 1) O(n)`. -/
theorem odd_rec (N : PTm n) : Γ ⊢[PRAAx] N * (N + two) * Os (succ N) ≐ two * succ N * (two * N + one) * Os N := by
  have z := natEq (ot_zero (Γ := Γ) (le_trans (le_add_right (succ (succ N)) (succ (succ N))) (le_succ_self _)))
  have s := sum_succ' (Γ := Γ) oB (succ N) N
  rw [inst2_o] at s
  have z' := natEq (ot_zero (Γ := Γ) (le_trans (le_add_right (succ N) (succ N)) (le_succ_self _)))
  ipra_lc natEq (phio (Γ := Γ) N (succ (succ N))) - 4 * (𝔞 N + 2) * (𝔞 N + 3) * z +
    2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * natEq s + 2 * (𝔞 N + 1) * (2 * 𝔞 N + 1) * z'

theorem ot_00 : Γ ⊢[PRAAx] ot (zero : PTm n) zero ≐ zero :=
  ot_zero (le_congr (.eqRefl _) (congrSucc (add_zero _)).eqSymm (le_refl _))

theorem Os_zero : Γ ⊢[PRAAx] Os (zero : PTm n) ≐ zero := by
  have s := sum_succ' (Γ := Γ) oB zero (zero : PTm n)
  rw [inst2_o] at s
  ipra_rw! [s, sum_zero oB zero, ot_00]

theorem Os_one : Γ ⊢[PRAAx] Os (succ (zero : PTm n)) ≐ succ zero * cat (succ zero) := by
  have s₁ := sum_succ' (Γ := Γ) oB (succ zero) (succ (zero : PTm n))
  have s₀ := sum_succ' (Γ := Γ) oB zero (succ (zero : PTm n))
  rw [inst2_o] at s₁ s₀
  have z₁ : Γ ⊢[PRAAx] ot (succ (zero : PTm n)) (succ zero) ≐ zero :=
    ot_zero (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (succ (succ (zero : PTm n))) one))
  have g : Γ ⊢[PRAAx] _ := (congrGb (.eqRefl (succ (zero : PTm n))) (congrSucc (add_zero zero))).eqTrans (gb_self one)
  have p : Γ ⊢[PRAAx] _ := (congrAp2 powF ((congrMonus (.eqRefl (succ (zero : PTm n))) (congrSucc (add_zero zero))).eqTrans (monus_self _)) (.eqRefl two)).eqTrans (pw_zero two)
  ipra_lc natEq s₁ + natEq s₀ + natEq (sum_zero (Γ := Γ) oB (succ (zero : PTm n))) + natEq z₁ +
    𝔞 (pw two (monus (succ (zero : PTm n)) (succ (zero + zero)))) * 𝔞 (cat (zero : PTm n)) * natEq g +
    𝔞 (cat (zero : PTm n)) * natEq p + natEq (cat_zero (Γ := Γ)) - natEq (cat_one (Γ := Γ))

theorem Os_step {N : PTm n} (ih : Γ ⊢[PRAAx] Os (succ N) ≐ succ N * cat (succ N)) :
    Γ ⊢[PRAAx] Os (succ (succ N)) ≐ succ (succ N) * cat (succ (succ N)) := by
  have hD : Γ ⊢[PRAAx] succ N * (succ N + two) ≐ succ (pred (succ N * (succ N + two))) :=
    pos_mul' (succ_pos N) (pos_of_eq_succ (c := succ (succ N)) (by ipra_ring))
  refine mul_cancel hD ?_
  ipra_lc natEq (odd_rec (Γ := Γ) (succ N)) + 2 * (𝔞 N + 2) * (2 * 𝔞 N + 3) * natEq ih -
    (𝔞 N + 1) * (𝔞 N + 2) * natEq (cat_rec (Γ := Γ) (succ N))

theorem odd_succ (N : PTm n) : Γ ⊢[PRAAx] Os (succ N) ≐ succ N * cat (succ N) := by
  ipra_induct N
  · exact Os_one
  · ipra_step [ih]
    exact Os_step ih

/-- `O(n)`, as a body over `0 = n`. -/
abbrev oddB : PTm 2 := Os (var 0)
/-- `n Cat_n`, as a body over `0 = n`. -/
abbrev ncB : PTm 2 := var 0 * cat (var 0)

/-- `∑_j C(n, 2j + 1) 2^{n − 2j − 1} (2j + 1) Cat_j = n Cat_n`. -/
theorem odd_sum (N : PTm n) : Γ ⊢[PRAAx] Os N ≐ N * cat N := by
  ipra_cases (zero_or_succ N) as h
  · exact ((congrAp2 (sumF oB) (congrSucc h) h).eqTrans Os_zero).eqTrans
      ((congrMul h (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
  · exact ((congrAp2 (sumF oB) (congrSucc h) h).eqTrans (odd_succ (pred N))).eqTrans
      (congrMul h.eqSymm (by dsimp only [cat, cb, binom, Binomial.bden]; ipra_rw [h.eqSymm]))

/-! ## (2.17) -/

/-- The odd terms with `C(2j + 1, j)` in place of `(2j + 1) Cat_j`. -/
abbrev obB : PTm 2 :=
  gb (var 1) (succ (var 0 + var 0)) * pw two (monus (var 1) (succ (var 0 + var 0))) *
    binom (succ (two * var 0)) (var 0)

theorem odd_binom (N : PTm n) : Γ ⊢[PRAAx] ap2 (sumF oB) (succ N) N ≐ ap2 (sumF obB) (succ N) N := by
  ipra_sum_congr
  rw [inst2_o, show inst2 obB (var 0) (Syn.subst (fun i => var i.succ) N) =
    gb (Syn.subst (fun i => var i.succ) N) (succ (var 0 + var 0)) *
      pw two (monus (Syn.subst (fun i => var i.succ) N) (succ (var 0 + var 0))) *
      binom (succ (two * var 0)) (var 0) by simp [inst2]]
  exact congrMul (.eqRefl _) (cat_odd_binom _)

/-- (2.17), even and odd `k` separated: with `a_k = C(k, ⌊k/2⌋)`,
`∑_{k even} 2^{n − k} C(n, k) a_k = Cat_n + ∑_{k odd} 2^{n − k} C(n, k) a_k`. -/
theorem alternating (N : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF eB) (succ N) N ≐ cat N + ap2 (sumF obB) (succ N) N := by
  ipra_lc natEq (even_sum (Γ := Γ) N : Γ ⊢[PRAAx] ap2 (sumF eB) (succ N) N ≐ cb N) -
    natEq ((odd_binom (Γ := Γ) N).eqSymm.eqTrans (odd_sum N)) - natEq (cat_spec (Γ := Γ) N)

end LeanProofs.IPRA.Combinatorics.CatalanAlternating
