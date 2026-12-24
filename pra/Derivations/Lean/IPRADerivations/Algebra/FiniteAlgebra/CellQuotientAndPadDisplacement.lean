import IPRADerivations.Algebra.FiniteAlgebra.PadSplitClockAndKeepElimination

/-!
# Cell Quotient Directness, Pad Displacement Bounds, and Short-Interval Primes

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 17.7–17.8 (`The correction leaves the increment unchanged`, `main.tex`
lines 11205–11425, Lemma `\ref{a:padslow}` and Theorem `\ref{a:upgrade}`) and Appendix A
(`Primes in short intervals`, `main.tex` lines 11501–11639, Corollary `\ref{cor:short}`):

1. **Section 1 — Profile `join`/`meet` Algebra & Local Cell Directness (`main.tex` §17.7.2)**:
   - `join`, `join_left`, `join_right`, `le_join_left`, `le_join_right`, `join_le`.
   - `letter_profile_dominates_H0_off_sector`.
   - `cell_direct_sum_local_dominance`.

2. **Section 2 — Pad Profile Dominance & Pad Displacement Vanishing (`main.tex` Lemma `\ref{a:padslow}`)**:
   - `pad_profile_dominates_everywhere`.
   - `pad_convolution_small_step_bound`.
   - `pad_confinement_forces_open_cell`.
   - `pad_displacement_contradiction`.

3. **Section 3 — Free Correction on `s_+` (`Theorem \ref{a:upgrade}`) & Short-Interval Primes (`Corollary \ref{cor:short}`)**:
   - `end_cell_H0_dominates_s_plus`.
   - `beta_over_gamma_pow_integral_exponent`.
   - `permutation_support_dominates_s_plus`.
   - `short_interval_prime_count_lower`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Profile `join`/`meet` Algebra & Local Cell Directness -/

/-- Pointwise maximum `max(a, b) = a + (b ∸ a)`. -/
def join (a b : PTm n) : PTm n :=
  a + monus b a

/-- If `b ≤ a`, then `join a b = a`. -/
theorem join_left {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] join a b ≐ a :=
  (congrAdd (.eqRefl a) h).eqTrans (add_zero a)

/-- If `a ≤ b`, then `join a b = b`. -/
theorem join_right {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] join a b ≐ b :=
  (eq_add_of_le h).eqSymm

/-- Left inclusion `a ≤ join a b`. -/
theorem le_join_left (a b : PTm n) : Γ ⊢[PRAAx] le a (join a b) :=
  le_add_right a (monus b a)

/-- Right inclusion `b ≤ join a b`. -/
theorem le_join_right (a b : PTm n) : Γ ⊢[PRAAx] le b (join a b) :=
  .orE (le_total b a)
    (le_congr (.eqRefl b) (join_left Prf.hyp0).eqSymm Prf.hyp0)
    (le_congr (.eqRefl b) (join_right Prf.hyp0).eqSymm (le_refl b))

/-- Universal property: `a ≤ c` and `b ≤ c` imply `join a b ≤ c`. -/
theorem join_le {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] le a c) (hb : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (join a b) c :=
  .orE (le_total b a)
    (le_congr (join_left Prf.hyp0).eqSymm (.eqRefl c) ha.wk)
    (le_congr (join_right Prf.hyp0).eqSymm (.eqRefl c) hb.wk)

/-- Off the open `I_x` sector, every integral letter profile dominates `H_0`
(`main.tex` lines 11275–11276). -/
theorem letter_profile_dominates_H0_off_sector {Z norm_P h_U H₀ : PTm n}
    (hZ : Γ ⊢[PRAAx] le (Z * norm_P) h_U) (hH : Γ ⊢[PRAAx] le H₀ (Z * norm_P)) :
    Γ ⊢[PRAAx] le H₀ h_U :=
  le_trans hH hZ

/-- Local cell directness (`main.tex` lines 11294–11302):
if either `H_0 ≤ f_other` (inside open cell `C`) or `H_0 ≤ f_C` (outside open cell `C`),
then `H_0 ≤ max(min(H_0, f_other), f_C)`. -/
theorem cell_direct_sum_local_dominance {H₀ f_other f_C : PTm n}
    (h : Γ ⊢[PRAAx] le H₀ f_other ⋎ le H₀ f_C) :
    Γ ⊢[PRAAx] le H₀ (join (meet H₀ f_other) f_C) :=
  .orE h
    (le_trans (le_congr (.eqRefl H₀) (meet_left Prf.hyp0).eqSymm (le_refl H₀))
      (le_join_left (meet H₀ f_other) f_C))
    (le_trans Prf.hyp0 (le_join_right (meet H₀ f_other) f_C))

/-! ## Section 2: Pad Profile Dominance & Pad Displacement Vanishing -/

/-- Pad profile dominance (`main.tex` lines 11357–11360):
`f_A = max(h_U, V s)` dominates `B ‖P‖` everywhere whenever `h_U` dominates it off the sector
and `V s` dominates it on the sector. -/
theorem pad_profile_dominates_everywhere {B norm_P h_U V s : PTm n}
    (h : Γ ⊢[PRAAx] le (B * norm_P) h_U ⋎ le (B * norm_P) (V * s)) :
    Γ ⊢[PRAAx] le (B * norm_P) (join h_U (V * s)) :=
  .orE h
    (le_trans Prf.hyp0 (le_join_left h_U (V * s)))
    (le_trans Prf.hyp0 (le_join_right h_U (V * s)))

/-- Small-step bound from a failed convolution check (`main.tex` lines 11369–11375):
if `B ‖Q‖ ≤ f_A`, `H_0 ≤ 10 ‖ℓ‖ ‖P‖`, and `f_C + f_A < H_0`, then `B ‖Q‖ < 10 ‖ℓ‖ ‖P‖`. -/
theorem pad_convolution_small_step_bound {B norm_Q f_A f_C H₀ norm_ell norm_P : PTm n}
    (hA : Γ ⊢[PRAAx] le (B * norm_Q) f_A)
    (hH : Γ ⊢[PRAAx] le H₀ (num 10 * norm_ell * norm_P))
    (hfail : Γ ⊢[PRAAx] lt (f_C + f_A) H₀) :
    Γ ⊢[PRAAx] lt (B * norm_Q) (num 10 * norm_ell * norm_P) :=
  lt_of_le_of_lt (le_trans hA (le_add_left f_A f_C)) (lt_of_lt_of_le hfail hH)

/-- Confinement forces `P'` into the open cell `C` (`main.tex` lines 11376–11378):
with `(D - ε) ‖P‖ ≤ D ‖P'‖`, `D H_0 < Z (D - ε) ‖P‖`, `f_C + f_A < H_0`, and `Z ‖P'‖ ≤ f_C`,
we reach a contradiction. -/
theorem pad_confinement_forces_open_cell {D eps_num norm_P norm_P' H₀ Z f_C f_A : PTm n}
    (hP' : Γ ⊢[PRAAx] le (monus D eps_num * norm_P) (D * norm_P'))
    (hZ : Γ ⊢[PRAAx] lt (D * H₀) (Z * monus D eps_num * norm_P))
    (hfail : Γ ⊢[PRAAx] lt (f_C + f_A) H₀)
    (hconf : Γ ⊢[PRAAx] le (Z * norm_P') f_C) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h1a : Γ ⊢[PRAAx] le (Z * (monus D eps_num * norm_P)) (Z * (D * norm_P')) :=
    mul_le_mul_left Z hP'
  have h1b : Γ ⊢[PRAAx] le (D * (Z * norm_P')) (D * f_C) :=
    mul_le_mul_left D hconf
  have h1 : Γ ⊢[PRAAx] le (Z * monus D eps_num * norm_P) (D * f_C) :=
    le_trans
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] Z * (monus D eps_num * norm_P) ≐ Z * monus D eps_num * norm_P)
        (by ipra_ring : Γ ⊢[PRAAx] Z * (D * norm_P') ≐ D * (Z * norm_P')) h1a)
      h1b
  have h2 : Γ ⊢[PRAAx] le (D * f_C) (D * H₀) :=
    mul_le_mul_left D (le_trans (le_add_right f_C f_A) (le_trans (le_congr (.eqRefl _)
      ((add_succ _ zero).eqTrans (congrSucc (add_zero _))) (le_add_right _ one)) hfail))
  exact lt_irrefl _ _ (lt_of_lt_of_le hZ (le_trans h1 h2))

/-- A displacement bound strictly below `v_0` contradicts `|t(C') - t(C)| ≥ v_0`
(`main.tex` lines 11382–11385). -/
theorem pad_displacement_contradiction {v₀ disp samp_err lip_err : PTm n}
    (hge : Γ ⊢[PRAAx] le v₀ disp)
    (hbd : Γ ⊢[PRAAx] le disp (two * samp_err + lip_err))
    (hlt : Γ ⊢[PRAAx] lt (two * samp_err + lip_err) v₀) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl _ _ (lt_of_le_of_lt (le_trans hge hbd) hlt)

/-! ## Section 3: Free Correction on `s_+` (`Theorem \ref{a:upgrade}`) & Short-Interval Primes (`Corollary \ref{cor:short}`) -/

/-- On every end cell away from the origin, `H_0 = 10 ℓ_+ ≥ s_+` whenever `q ≥ 3` and
`ℓ / s ≥ 1 - 2 / q` (`main.tex` lines 11409–11411). -/
theorem end_cell_H0_dominates_s_plus {q s ℓ : PTm n}
    (hq : Γ ⊢[PRAAx] le (num 3) q)
    (hslope : Γ ⊢[PRAAx] le (q * s) (q * ℓ + two * s)) :
    Γ ⊢[PRAAx] le s (num 10 * ℓ) := by
  have h20 : Γ ⊢[PRAAx] le (num 20 * s) (num 9 * q * s) :=
    le_trans
      (mul_le_mul_right s
        (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 20 + num 7 ≐ num 27)
          (le_add_right (num 20) (num 7))))
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 9) (mul_le_mul_right s hq)))
  have h10 : Γ ⊢[PRAAx] le (q * s + num 20 * s) (q * (num 10 * ℓ) + num 20 * s) :=
    le_trans (add_le_add_left (q * s) h20)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 10) hslope))
  have hqs : Γ ⊢[PRAAx] le (q * s) (q * (num 10 * ℓ)) :=
    le_of_add_le_add_right (c := num 20 * s) h10
  have hq1 : Γ ⊢[PRAAx] le one q :=
    le_trans (le_congr (.eqRefl one) ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
      (le_add_right one two)) hq
  exact mul_le_cancel_at (Common.pos_of_one_le hq1) hqs

/-- Exact integrality decomposition of the exponent `j - r_0 d_e` in `β_j / γ^{d_e}`
(`main.tex` line 11416). -/
theorem beta_over_gamma_pow_integral_exponent {r₀ d_e j : PTm n}
    (h : Γ ⊢[PRAAx] le (r₀ * d_e) j) :
    Γ ⊢[PRAAx] j ≐ r₀ * d_e + monus j (r₀ * d_e) :=
  eq_add_of_le h

/-- On the holding polytope of every permutation entry (`±1000 D`), the support function
dominates `s_+` (`main.tex` lines 11418–11419). -/
theorem permutation_support_dominates_s_plus (s : PTm n) :
    Γ ⊢[PRAAx] le s (num 1000 * s) :=
  le_congr (one_mul s) (.eqRefl _)
    (mul_le_mul_right s
      (le_congr (.eqRefl one) ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
        (le_add_right one (num 999))))

/-- Short-interval prime-count lower bound (`main.tex` Corollary `\ref{cor:short}`, lines
11634–11639): if `h ≤ K + err` and `2 err ≤ h`, then `h ≤ 2 K`. -/
theorem short_interval_prime_count_lower {h K err : PTm n}
    (hmain : Γ ⊢[PRAAx] le h (K + err))
    (herr : Γ ⊢[PRAAx] le (two * err) h) :
    Γ ⊢[PRAAx] le h (two * K) :=
  le_of_add_le_add_right (c := h)
    (le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two hmain))
      (add_le_add_left (two * K) herr))

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
