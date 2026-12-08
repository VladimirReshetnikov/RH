import IPRADerivations.DiophantineNumberTheory.AperyRecurrence
import IPRADerivations.Combinatorics.CatalanConvolution
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.OrderTactics

/-!
# The two-colored Motzkin sum (Touchard's identity)

Packet: `combinatorics/catalan_numbers_ipra_2026-11-16` (theorem "Two-colored Motzkin sum",
(2.15)): for `n ≥ 1`, `Cat_n = ∑_k Cat_k 2^{n − 2k − 1} C(n − 1, 2k)`, i.e. with `M(n) =
∑_{k ≤ n} C(n, 2k) 2^{n − 2k} Cat_k`,

  `M(n) = Cat_{n + 1}`  for every `n`.

The packet proves this by a bijection with Dyck paths. Here the proof is by creative
telescoping. With `t(n, k) = C(n, 2k) 2^{n − 2k} Cat_k` (guarded, zero for `2k > n`):

* `t1`, `t2`: `(n + 1 − 2k) t(n + 1, k) = 2(n + 1) t(n, k)` and
  `4(k + 1)(k + 2) t(N, k + 1) = (N − 2k)(N − 2k − 1) t(N, k)` for every `k`, from the guarded
  binomial ratios of `DiophantineNumberTheory/AperyRecurrence` and the Catalan ratio recurrence;
* `tpt`: the certificate identity `(n + 1)(n + 3) t(n + 1, k) + V(k + 1) = 2(n + 1)(2n + 3) t(n, k)
  + V(k)` with `V(k) = 4k(k + 1) t(n + 1, k)`, i.e. `G(n, k) = −V(k)/(n + 1)` is a certificate for
  `(n + 3) M(n + 1) = 2(2n + 3) M(n)`;
* `phi`: summing `tpt` over `k < K` telescopes `V`;
* `touch_rec`: at `K = n + 2`, `V(K) = 0`, so `(n + 3) M(n + 1) = 2(2n + 3) M(n)`;
* `touchard`: `M(0) = 1 = Cat_1`, and `(n + 3) Cat_{n + 2} = 2(2n + 3) Cat_{n + 1}` gives
  `M(n) = Cat_{n + 1}` by induction.
-/

namespace LeanProofs.IPRA.Combinatorics.CatalanTouchard

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb gb_zero gb_above)
open LeanProofs.IPRA.Combinatorics.Catalan (cat cat_rec cat_zero succ_pos)
open LeanProofs.IPRA.Combinatorics.CatalanConvolution (cat_one)
open LeanProofs.IPRA.DiophantineNumberTheory.AperyRecurrence (gr gl uv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `t(N, k) = C(N, 2k) 2^{N − 2k} Cat_k`. -/
abbrev mt {n : ℕ} (N k : PTm n) : PTm n := gb N (k + k) * pw two (monus N (k + k)) * cat k

theorem mt_zero {N k : PTm n} (h : Γ ⊢[PRAAx] le (succ N) (k + k)) : Γ ⊢[PRAAx] mt N k ≐ zero :=
  (congrMul (congrMul (gb_above h) (.eqRefl _)) (.eqRefl _)).eqTrans
    ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))

/-! ## The two ratios -/

theorem t1aux {U G1 G0 P1 P0 C S : PTm n} (L : Γ ⊢[PRAAx] U * G1 ≐ S * G0) (hp : Γ ⊢[PRAAx] P1 ≐ P0 * two) :
    Γ ⊢[PRAAx] U * (G1 * P1 * C) ≐ two * S * (G0 * P0 * C) := by
  ipra_alg with [L, hp]

theorem t1aux0 {U G1 G0 P1 P0 C S : PTm n} (L : Γ ⊢[PRAAx] U * G1 ≐ S * G0) (hz : Γ ⊢[PRAAx] G0 ≐ zero) :
    Γ ⊢[PRAAx] U * (G1 * P1 * C) ≐ two * S * (G0 * P0 * C) := by
  ipra_alg with [L, hz]

/-- `(n + 1 − 2k) t(n + 1, k) = 2(n + 1) t(n, k)`. -/
theorem t1 (N k : PTm n) : Γ ⊢[PRAAx] monus (succ N) (k + k) * mt (succ N) k ≐ two * succ N * mt N k := by
  have L := gl (Γ := Γ) N (k + k)
  ipra_cases (lt_or_le N (k + k)) as hl with [L]
  · exact t1aux0 L (gb_above hl)
  · exact t1aux L ((congrAp2 powF (Common.monus_succ_of_le hl) (.eqRefl two)).eqTrans (pw_succ two _))

theorem t2aux {G0 Ga Gb Gb' Pb P0 C Cs K U V : PTm n} (E : Γ ⊢[PRAAx] Gb' ≐ Gb)
    (r1 : Γ ⊢[PRAAx] succ (K + K) * Ga ≐ U * G0) (r2 : Γ ⊢[PRAAx] succ (succ (K + K)) * Gb ≐ V * Ga)
    (cr : Γ ⊢[PRAAx] succ (succ K) * Cs ≐ two * succ (two * K) * C) (hp : Γ ⊢[PRAAx] P0 ≐ Pb * two * two) :
    Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * (Gb' * Pb * Cs) ≐ U * V * (G0 * P0 * C) := by
  ipra_alg with [E, r1, r2, cr, hp]

/-- `4(k + 1)(k + 2) t(N, k + 1) = (N − 2k)(N − 2k − 1) t(N, k)`. -/
theorem t2 (N k : PTm n) :
    Γ ⊢[PRAAx] num 4 * (succ k * succ (succ k)) * mt N (succ k) ≐
      monus N (k + k) * monus N (succ (k + k)) * mt N k := by
  have hi : Γ ⊢[PRAAx] succ k + succ k ≐ succ (succ (k + k)) := by ipra_ring
  have E := congrGb (.eqRefl N) hi
  ipra_cases (lt_or_le (succ (k + k)) N) as hl with [hi, E]
  · have d₁ := Common.monus_succ_of_lt (lt_of_le_of_lt (le_succ_self (k + k)) hl)
    have d₂ := (Common.monus_succ_of_lt hl).eqTrans (congrSucc (congrMonus (.eqRefl N) hi.eqSymm))
    have hp := (congrAp2 powF (d₁.eqTrans (congrSucc d₂)) (.eqRefl two)).eqTrans
      ((pw_succ two _).eqTrans (congrMul (pw_succ two _) (.eqRefl _)))
    exact t2aux E (gr N (k + k)) (gr N (succ (k + k))) (cat_rec k) hp
  · have tz := mt_zero (le_congr (.eqRefl _) hi.eqSymm (Common.succ_le_succ hl))
    ipra_alg with [tz, hl]

/-! ## The certificate -/

theorem ptaux {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * tp ≐ u * v * T)
    (hu : Γ ⊢[PRAAx] succ N ≐ (K + K) + u) (hv : Γ ⊢[PRAAx] v * u + u ≐ u * u) :
    Γ ⊢[PRAAx] succ N * (N + num 3) * T + num 4 * (succ K * succ (succ K)) * tp ≐
      two * succ N * (two * N + num 3) * t0 + num 4 * (K * succ K) * T := by
  ipra_alg with [hR1, hR2, hu, hv]

theorem ptaux0 {N K T tp t0 u v : PTm n} (hR1 : Γ ⊢[PRAAx] u * T ≐ two * succ N * t0)
    (hR2 : Γ ⊢[PRAAx] num 4 * (succ K * succ (succ K)) * tp ≐ u * v * T) (hT : Γ ⊢[PRAAx] T ≐ zero) :
    Γ ⊢[PRAAx] succ N * (N + num 3) * T + num 4 * (succ K * succ (succ K)) * tp ≐
      two * succ N * (two * N + num 3) * t0 + num 4 * (K * succ K) * T := by
  ipra_alg with [hR1, hR2, hT]

/-- `(n + 1)(n + 3) t(n + 1, k) + V(k + 1) = 2(n + 1)(2n + 3) t(n, k) + V(k)`, `V(k) = 4k(k + 1) t(n + 1, k)`. -/
theorem tpt (N k : PTm n) :
    Γ ⊢[PRAAx] succ N * (N + num 3) * mt (succ N) k + num 4 * (succ k * succ (succ k)) * mt (succ N) (succ k) ≐
      two * succ N * (two * N + num 3) * mt N k + num 4 * (k * succ k) * mt (succ N) k := by
  have hR1 := t1 (Γ := Γ) N k
  have hR2 := (t2 (Γ := Γ) (succ N) k).eqTrans (congrMul (congrMul (.eqRefl _) (succ_monus_succ _ _)) (.eqRefl _))
  ipra_cases (lt_or_le (succ N) (k + k)) as hl with [hR1, hR2]
  · exact ptaux0 hR1 hR2 (mt_zero hl)
  · exact ptaux hR1 hR2 (eq_add_of_le hl) (uv N (k + k))

/-! ## Telescoping -/

/-- `t(x, k)`, over `0 = k`, `1 = x`. -/
abbrev mtB : PTm 2 := mt (var 1) (var 0)

theorem inst2_mt (k x : PTm n) : inst2 mtB k x = mt x k := by simp [inst2]

/-- `∑_{k < K} t(x, k)`. -/
abbrev Sx {n : ℕ} (K x : PTm n) : PTm n := ap2 (sumF mtB) K x

abbrev phiL {n : ℕ} (N K : PTm n) : PTm n :=
  succ N * (N + num 3) * Sx K (succ N) + num 4 * (K * succ K) * mt (succ N) K
abbrev phiR {n : ℕ} (N K : PTm n) : PTm n := two * succ N * (two * N + num 3) * Sx K N

theorem phi_base (N : PTm n) : Γ ⊢[PRAAx] phiL N zero ≐ phiR N zero := by
  dsimp only [phiL, phiR, Sx]
  ipra_sum_unfold
  ipra_ring

theorem phi_step {N K : PTm n} (ih : Γ ⊢[PRAAx] phiL N K ≐ phiR N K) :
    Γ ⊢[PRAAx] phiL N (succ K) ≐ phiR N (succ K) := by
  dsimp only [phiL, phiR, Sx] at ih ⊢
  ipra_sum_unfold
  simp only [inst2_mt]
  ipra_alg with [ih, tpt N K]

theorem phi (N K : PTm n) : Γ ⊢[PRAAx] phiL N K ≐ phiR N K := by
  ipra_induct K
  · exact phi_base N
  · ipra_step [ih]
    exact phi_step ih

/-! ## The recurrence and the identity -/

/-- `M(n) = ∑_{k ≤ n} C(n, 2k) 2^{n − 2k} Cat_k`. -/
abbrev M {n : ℕ} (N : PTm n) : PTm n := Sx (succ N) N

/-- `(n + 3) M(n + 1) = 2(2n + 3) M(n)`. -/
theorem touch_rec (N : PTm n) :
    Γ ⊢[PRAAx] succ (succ (succ N)) * M (succ N) ≐ two * (two * N + num 3) * M N := by
  refine mul_cancel (succ_pos N) ?_
  have s := sum_succ' (Γ := Γ) mtB (succ N) N
  rw [inst2_mt] at s
  ipra_alg with [phi N (succ (succ N)), mt_zero (le_add_right (succ (succ N)) (succ (succ N))), s,
    mt_zero (le_add_right (succ N) (succ N))]

theorem M_zero : Γ ⊢[PRAAx] M (zero : PTm n) ≐ cat (succ zero) := by
  have g : Γ ⊢[PRAAx] gb (zero : PTm n) (zero + zero) ≐ one := (congrGb (.eqRefl _) (add_zero _)).eqTrans (gb_zero _)
  have p : Γ ⊢[PRAAx] pw two (monus (zero : PTm n) (zero + zero)) ≐ one :=
    (congrAp2 powF (zero_monus _) (.eqRefl two)).eqTrans (pw_zero two)
  have t : Γ ⊢[PRAAx] mt (zero : PTm n) zero ≐ one :=
    (congrMul (congrMul g p) cat_zero).eqTrans ((congrMul (one_mul _) (.eqRefl _)).eqTrans (one_mul _))
  refine (sum_singleton mtB zero).eqTrans ?_
  rw [inst2_mt]
  exact t.eqTrans cat_one.eqSymm

theorem M_step {N : PTm n} (ih : Γ ⊢[PRAAx] M N ≐ cat (succ N)) : Γ ⊢[PRAAx] M (succ N) ≐ cat (succ (succ N)) := by
  refine mul_cancel (succ_pos (succ (succ N))) ?_
  ipra_alg with [touch_rec N, cat_rec (succ N), ih]

/-- (2.15): `∑_{k ≤ n} C(n, 2k) 2^{n − 2k} Cat_k = Cat_{n + 1}`. -/
theorem touchard (N : PTm n) : Γ ⊢[PRAAx] M N ≐ cat (succ N) := by
  ipra_induct N
  · exact M_zero
  · ipra_step [ih]
    exact M_step ih

end LeanProofs.IPRA.Combinatorics.CatalanTouchard
