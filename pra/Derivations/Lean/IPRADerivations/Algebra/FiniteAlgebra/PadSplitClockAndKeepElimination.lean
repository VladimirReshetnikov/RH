import IPRADerivations.Algebra.FiniteAlgebra.DigitAssemblyAndCarryCancellation
import IPRADerivations.Combinatorics.HermiteBitSharpeningAndWindowCircuits
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-!
# Pad-Split Dual Reduction, Angular-Clock Bounds, and Keep-Term Elimination

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 17.1–17.6 (`An integral circuit for the high digits`, `main.tex` lines
10430–11204, eqs. `(a:band)`, `(a:path-displacement)`, Lemma `\ref{a:programcompare}`, and
Lemma `\ref{a:keeptag}`):

1. **Section 1 — Pad-Split Dual Reduction, Dyadic Band Inclusion, and Keep/Correction Counts**:
   - `padLowSignal`, `padLowSignal_sub_pad`, `padLowSignal_mod_gamma_recovers_pad`,
     `padLowSignal_quo_gamma_recovers_bit`, `padLowSignal_mod_divisor_recovers_pad`,
     `padLowSignal_prime_diff_congr`.
   - `dyadic_band_lower_inclusion`, `dyadic_band_upper_inclusion` (`main.tex` eq. `(a:band)`).
   - `keep_term_low_signal_count`, `correction_term_pad_count`.

2. **Section 2 — Program Comparison Discrepancy & Angular-Clock Displacement / Speed Sandwich**:
   - `program_compare_discrepancy_step`, `program_compare_endpoint_excluded`
     (`main.tex` Lemma `\ref{a:programcompare}`).
   - `clock_anchor_to_endpoint_lower`, `clock_slow_path_excluded`
     (`main.tex` eq. `(a:path-displacement)`).
   - `clock_step_numerator_identity`, `clock_step_speed_lower`, `clock_step_speed_upper`.

3. **Section 3 — Keep-Term Side-Piece Exclusion & `tagStep` Cap Saturation**:
   - `keep_low_piece_excluded`, `keep_high_piece_excluded` (`main.tex` Lemma `\ref{a:keeptag}`).
   - `tagStep`, `tagStep_assoc_meet`, `tag_cap_saturated_of_designated`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.PadSplitClockAndKeepElimination

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one b :=
  have h1 : Γ ⊢[PRAAx] le (succ zero) (succ a) :=
    le_congr ((add_succ zero zero).eqTrans (congrSucc (add_zero zero)))
      ((add_succ a zero).eqTrans (congrSucc (add_zero a)))
      (add_le_add_right one (zero_le a))
  le_trans h1 h

private theorem one_le_of_lt_clean {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one b :=
  one_le_of_lt h

private theorem succ_le_succ {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (succ a) (succ b) :=
  le_congr ((add_succ a zero).eqTrans (congrSucc (add_zero a)))
    ((add_succ b zero).eqTrans (congrSucc (add_zero b)))
    (add_le_add_right one h)

private theorem allE_shift {φ : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] φ.all) :
    Γ.map Fm.shift ⊢[PRAAx] φ := by
  have h1 := Prf.allE (var 0) (Prf.shift h)
  have hid : (fun i : Fin (n + 1) =>
      Syn.subst (Syn.inst (var 0 : PTm (n + 1)))
        (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.inst]
    | succ j => simp [Syn.up, Syn.inst]
  have heq : (φ.subst (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))))).subst
      (Syn.inst (var 0 : PTm (n + 1))) = φ := by
    rw [Fm.subst_subst, hid, Fm.subst_id]
  exact heq ▸ h1

/-! ## Section 1: Pad-Split Dual Reduction, Dyadic Band Inclusion, and Keep/Correction Counts -/

/-- Low signal `L_A = γ · b + A` combining a scaled bit `γ · b` with a bounded pad `A`
(`main.tex` line 10458). -/
def padLowSignal (γ b A : PTm n) : PTm n :=
  γ * b + A

/-- Subtracting the pad recovers `γ · b` exactly. -/
theorem padLowSignal_sub_pad (γ b A : PTm n) :
    Γ ⊢[PRAAx] monus (padLowSignal γ b A) A ≐ γ * b :=
  add_monus (γ * b) A

/-- Reducing `L_A` modulo `γ` recovers the pad `A` whenever `A < γ`. -/
theorem padLowSignal_mod_gamma_recovers_pad {γ b A : PTm n} (hA : Γ ⊢[PRAAx] lt A γ) :
    Γ ⊢[PRAAx] rem (padLowSignal γ b A) γ ≐ A :=
  (div_mod_unique_at (Common.pos_of_one_le (one_le_of_lt_clean hA))
    (.eqRefl (padLowSignal γ b A)) hA).andE₂

/-- Dividing `L_A` by `γ` recovers the bit `b` whenever `A < γ`. -/
theorem padLowSignal_quo_gamma_recovers_bit {γ b A : PTm n} (hA : Γ ⊢[PRAAx] lt A γ) :
    Γ ⊢[PRAAx] quo (padLowSignal γ b A) γ ≐ b :=
  (div_mod_unique_at (Common.pos_of_one_le (one_le_of_lt_clean hA))
    (.eqRefl (padLowSignal γ b A)) hA).andE₁

/-- Reducing `L_A` modulo any divisor `α ∣ γ` recovers the full pad `A` whenever `A < α`
(`main.tex` lines 10473–10476). -/
theorem padLowSignal_mod_divisor_recovers_pad {γ α d b A : PTm n}
    (hγ : Γ ⊢[PRAAx] γ ≐ α * d) (hA : Γ ⊢[PRAAx] lt A α) :
    Γ ⊢[PRAAx] rem (padLowSignal γ b A) α ≐ A := by
  have heq : Γ ⊢[PRAAx] padLowSignal γ b A ≐ α * (d * b) + A :=
    (congrAdd (congrMul hγ (.eqRefl b)) (.eqRefl A)).eqTrans (by ipra_ring)
  exact (div_mod_unique_at (Common.pos_of_one_le (one_le_of_lt_clean hA)) heq hA).andE₂

/-- At any test prime modulus `p`, removing the pad leaves `γ · b` modulo `p`
(`main.tex` line 10472). -/
theorem padLowSignal_prime_diff_congr (γ b A p : PTm n) :
    Γ ⊢[PRAAx] rem (monus (padLowSignal γ b A) A) p ≐ rem (γ * b) p :=
  rem_of_eq (padLowSignal_sub_pad γ b A)

/-- Lower dyadic band inclusion (`main.tex` eq. `(a:band)`):
if `8 s_i = d_0 v`, `d_0 ≤ l`, and `v ≤ 4 u`, then `2 s_i ≤ l u`. -/
theorem dyadic_band_lower_inclusion {sᵢ d₀ v l u : PTm n}
    (hsi : Γ ⊢[PRAAx] num 8 * sᵢ ≐ d₀ * v)
    (hdl : Γ ⊢[PRAAx] le d₀ l)
    (hvu : Γ ⊢[PRAAx] le v (num 4 * u)) :
    Γ ⊢[PRAAx] le (two * sᵢ) (l * u) := by
  have h1 : Γ ⊢[PRAAx] le (num 4 * (two * sᵢ)) (num 4 * (l * u)) :=
    le_congr (hsi.eqSymm.eqTrans (by ipra_ring)) (by ipra_ring)
      (Common.mul_le_mul hdl hvu)
  exact mul_le_cancel (d' := num 3) h1

/-- Upper dyadic band inclusion (`main.tex` eq. `(a:band)`):
if `8 s_i = d_0 v`, `l ≤ 2 d_0`, `u ≤ 8 v`, `129 ≤ q`, and `1 ≤ s_i`,
then `l u ≤ 128 s_i` and `l u < q s_i`. -/
theorem dyadic_band_upper_inclusion {sᵢ d₀ v l u q : PTm n}
    (hsi : Γ ⊢[PRAAx] num 8 * sᵢ ≐ d₀ * v)
    (hld : Γ ⊢[PRAAx] le l (two * d₀))
    (huv : Γ ⊢[PRAAx] le u (num 8 * v))
    (hq : Γ ⊢[PRAAx] le (num 129) q)
    (hs : Γ ⊢[PRAAx] le one sᵢ) :
    Γ ⊢[PRAAx] le (l * u) (num 128 * sᵢ) ⋏ lt (l * u) (q * sᵢ) := by
  have hup : Γ ⊢[PRAAx] le (l * u) (num 128 * sᵢ) :=
    le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] (two * d₀) * (num 8 * v) ≐ num 16 * (d₀ * v)).eqTrans
        ((congrMul (.eqRefl (num 16)) hsi.eqSymm).eqTrans (by ipra_ring)))
      (Common.mul_le_mul hld huv)
  have hlt : Γ ⊢[PRAAx] lt (l * u) (q * sᵢ) :=
    le_trans (succ_le_succ hup)
      (le_trans
        (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
          (by ipra_ring) (add_le_add_left (num 128 * sᵢ) hs))
        (mul_le_mul_right sᵢ hq))
  exact .andI hup hlt

/-- If a Keep term carries `m + pads ≤ F` slots, at least `m` slots carry low signals. -/
theorem keep_term_low_signal_count {m pads F : PTm n} (h : Γ ⊢[PRAAx] le (m + pads) F) :
    Γ ⊢[PRAAx] le m (monus F pads) := by
  have hp : Γ ⊢[PRAAx] le pads F := le_trans (le_add_left pads m) h
  exact le_of_add_le_add_right (c := pads)
    (le_congr (.eqRefl _) ((eq_add_of_le hp).eqTrans (add_comm pads _)) h)

/-- Complement count for Correction terms: if `k ≤ F`, `pads ≤ F`, and fewer than `m`
slots remain after removing pads (`F - pads < m`), then `(k + 1) - m ≤ pads`. -/
theorem correction_term_pad_count {k F pads m : PTm n}
    (hk : Γ ⊢[PRAAx] le k F)
    (hm : Γ ⊢[PRAAx] lt (monus F pads) m)
    (hp : Γ ⊢[PRAAx] le pads F) :
    Γ ⊢[PRAAx] le (monus (succ k) m) pads := by
  have hsum : Γ ⊢[PRAAx] le (succ k) (pads + m) :=
    le_trans (succ_le_succ hk)
      (le_trans (le_congr (.eqRefl _)
        ((congrSucc (eq_add_of_le hp)).eqTrans (add_succ pads _).eqSymm) (le_refl _))
        (add_le_add_left pads hm))
  refine .orE (le_total (succ k) m) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le (succ k) m :: Γ
    exact le_congr (Prf.hyp0 : Δ1 ⊢[PRAAx] monus (succ k) m ≐ zero).eqSymm (.eqRefl _) (zero_le _)
  · let Δ2 : List (Fm PTm n) := le m (succ k) :: Γ
    exact le_of_add_le_add_right (c := m)
      (le_congr ((eq_add_of_le (Prf.hyp0 : Δ2 ⊢[PRAAx] le m (succ k))).eqTrans (add_comm m _))
        (.eqRefl _) hsum.wk)

/-! ## Section 2: Program Comparison Discrepancy & Angular-Clock Displacement / Speed Sandwich -/

/-- One inductive step of the program-comparison discrepancy bound
(`main.tex` Lemma `\ref{a:programcompare}`, eq. (11023)). -/
theorem program_compare_discrepancy_step {err_prev d_star norm_ell : PTm n}
    (hprev : Γ ⊢[PRAAx] le err_prev ((d_star + one) * norm_ell)) :
    Γ ⊢[PRAAx] le (norm_ell + err_prev) ((succ d_star + one) * norm_ell) :=
  le_congr (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] norm_ell + (d_star + one) * norm_ell ≐ (succ d_star + one) * norm_ell)
    (add_le_add_left norm_ell hprev)

/-- Any discrepancy bounded by `(d_* + 1) · ‖ℓ‖ < Z · ℓ(P)` cannot reach the endpoint
(`main.tex` lines 11030–11035). -/
theorem program_compare_endpoint_excluded {err_Z d_star norm_ell ell_P_Z : PTm n}
    (herr : Γ ⊢[PRAAx] le err_Z ((d_star + one) * norm_ell))
    (hgap : Γ ⊢[PRAAx] lt ((d_star + one) * norm_ell) ell_P_Z)
    (hreach : Γ ⊢[PRAAx] le ell_P_Z err_Z) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl _ _ (lt_of_lt_of_le (lt_of_le_of_lt herr hgap) hreach)

/-- Anchor-to-endpoint total clock displacement lower bound (cleared of denominators,
`main.tex` lines 11094–11100):
`s_0 ≤ ℓ_0`, `ℓ_end ≤ s_end`, and `2 q ℓ_end + s_end ≤ 2 q s_end` imply
`ℓ_0 ℓ_end + 2 q (s_0 ℓ_end) ≤ 2 q (s_end ℓ_0)`, i.e. `s_end / ℓ_end - s_0 / ℓ_0 ≥ 1 / (2 q)`. -/
theorem clock_anchor_to_endpoint_lower {s₀ ℓ₀ s_end ℓ_end q : PTm n}
    (hs₀ : Γ ⊢[PRAAx] le s₀ ℓ₀)
    (he : Γ ⊢[PRAAx] le ℓ_end s_end)
    (hq : Γ ⊢[PRAAx] le (two * q * ℓ_end + s_end) (two * q * s_end)) :
    Γ ⊢[PRAAx] le (ℓ₀ * ℓ_end + two * q * (s₀ * ℓ_end)) (two * q * (s_end * ℓ₀)) := by
  have h1 : Γ ⊢[PRAAx] le (ℓ₀ * ℓ_end + two * q * (s₀ * ℓ_end))
      (ℓ₀ * ℓ_end + two * q * (ℓ₀ * ℓ_end)) :=
    add_le_add_left (ℓ₀ * ℓ_end) (mul_le_mul_left (two * q) (mul_le_mul_right ℓ_end hs₀))
  have h2 : Γ ⊢[PRAAx] le (ℓ₀ * (two * q * ℓ_end + ℓ_end)) (ℓ₀ * (two * q * ℓ_end + s_end)) :=
    mul_le_mul_left ℓ₀ (add_le_add_left (two * q * ℓ_end) he)
  have h3 : Γ ⊢[PRAAx] le (ℓ₀ * (two * q * ℓ_end + s_end)) (ℓ₀ * (two * q * s_end)) :=
    mul_le_mul_left ℓ₀ hq
  exact le_trans h1
    (le_congr (by ipra_ring) (by ipra_ring) (le_trans h2 h3))

/-- Slow paths (displacement `< 1 / (50 q)`) cannot satisfy the target lower bound
`disp ≥ 1 / (3 q)` (`main.tex` eq. `(a:path-displacement)`). -/
theorem clock_slow_path_excluded {ℓ₀ ℓ_end q disp : PTm n}
    (hℓ₀ : Γ ⊢[PRAAx] le one ℓ₀)
    (hℓe : Γ ⊢[PRAAx] le one ℓ_end)
    (hslow : Γ ⊢[PRAAx] le (num 50 * q * disp) (ℓ₀ * ℓ_end))
    (hneed : Γ ⊢[PRAAx] le (ℓ₀ * ℓ_end) (num 3 * q * disp)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hpos_prod : Γ ⊢[PRAAx] le one (ℓ₀ * ℓ_end) := Common.one_le_mul _ _ hℓ₀ hℓe
  have hqd_pos : Γ ⊢[PRAAx] le one (q * disp) := by
    refine .orE (zero_or_succ (q * disp)) ?_ ?_
    · let Δ0 : List (Fm PTm n) := (q * disp ≐ zero) :: Γ
      have h0 : Δ0 ⊢[PRAAx] num 3 * q * disp ≐ zero :=
        ((by ipra_ring : Δ0 ⊢[PRAAx] num 3 * q * disp ≐ num 3 * (q * disp)).eqTrans
          ((congrMul (.eqRefl (num 3)) Prf.hyp0).eqTrans (mul_zero (num 3))))
      have hbad : Δ0 ⊢[PRAAx] le one zero := le_trans hpos_prod.wk (le_congr (.eqRefl _) h0 hneed.wk)
      exact lt_irrefl zero _ hbad
    · let Δs : List (Fm PTm n) := (q * disp ≐ succ (pred (q * disp))) :: Γ
      exact le_congr (.eqRefl one) (Prf.hyp0 : Δs ⊢[PRAAx] q * disp ≐ succ (pred (q * disp))).eqSymm
        (le_congr (.eqRefl one) ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
          (le_add_right one (pred (q * disp))))
  have hchain : Γ ⊢[PRAAx] le (num 47 * (q * disp) + num 3 * (q * disp))
      (zero + num 3 * (q * disp)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_trans hslow hneed)
  have hzero : Γ ⊢[PRAAx] le (num 47 * (q * disp)) zero :=
    le_of_add_le_add_right (c := num 3 * (q * disp)) hchain
  have hone : Γ ⊢[PRAAx] le one (num 47 * (q * disp)) :=
    Common.one_le_mul _ _ (le_congr (.eqRefl one)
      ((succ_add zero _).eqTrans (congrSucc (zero_add _))) (le_add_right one (num 46))) hqd_pos
  exact lt_irrefl zero _ (le_trans hone hzero)

/-- Exact single-step clock displacement numerator identity
(`main.tex` eqs. (11105)–(11107)):
for `s_curr = s_prev + s_Q` and `ℓ_curr = ℓ_prev - ℓ_Q_neg`,
`s_curr ℓ_prev = s_prev ℓ_curr + (s_Q ℓ_prev + s_prev ℓ_Q_neg)`. -/
theorem clock_step_numerator_identity {s_curr s_prev s_Q ℓ_curr ℓ_prev ℓ_Q_neg : PTm n}
    (hs : Γ ⊢[PRAAx] s_curr ≐ s_prev + s_Q)
    (hℓ : Γ ⊢[PRAAx] ℓ_curr + ℓ_Q_neg ≐ ℓ_prev) :
    Γ ⊢[PRAAx] s_curr * ℓ_prev ≐ s_prev * ℓ_curr + (s_Q * ℓ_prev + s_prev * ℓ_Q_neg) :=
  (congrMul hs (.eqRefl ℓ_prev)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] (s_prev + s_Q) * ℓ_prev ≐ s_prev * ℓ_prev + s_Q * ℓ_prev).eqTrans
      ((congrAdd (congrMul (.eqRefl s_prev) hℓ.eqSymm) (.eqRefl _)).eqTrans (by ipra_ring)))

/-- Single-step clock speed lower bound (`main.tex` line 11109):
if `ℓ_curr ≤ 2 S`, then `s_Q / (2 S) ≤ (s_Q ℓ_prev + s_prev ℓ_Q_neg) / (ℓ_curr ℓ_prev)`. -/
theorem clock_step_speed_lower {s_Q s_prev ℓ_curr ℓ_prev ℓ_Q_neg S : PTm n}
    (hℓ : Γ ⊢[PRAAx] le ℓ_curr (two * S)) :
    Γ ⊢[PRAAx] le (s_Q * (ℓ_curr * ℓ_prev)) (two * S * (s_Q * ℓ_prev + s_prev * ℓ_Q_neg)) := by
  have h1 : Γ ⊢[PRAAx] le (s_Q * (ℓ_curr * ℓ_prev)) (s_Q * (two * S * ℓ_prev)) :=
    mul_le_mul_left s_Q (mul_le_mul_right ℓ_prev hℓ)
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) h1)
    (mul_le_mul_left (two * S) (le_add_right (s_Q * ℓ_prev) (s_prev * ℓ_Q_neg)))

/-- Single-step clock speed upper bound (`main.tex` lines 11109–11110):
on the sector where `0.8 S ≤ ℓ_curr, ℓ_prev`, `s_prev ≤ 1.2 S`, `q^2 ℓ_Q_neg ≤ s_Q`,
and `2 ≤ q`, the step displacement is at most `2 s_Q / S` (using `200 + 75 = 275 ≤ 320`). -/
theorem clock_step_speed_upper {s_Q s_prev ℓ_curr ℓ_prev ℓ_Q_neg S q : PTm n}
    (hℓc : Γ ⊢[PRAAx] le (num 4 * S) (num 5 * ℓ_curr))
    (hℓp : Γ ⊢[PRAAx] le (num 4 * S) (num 5 * ℓ_prev))
    (hsp : Γ ⊢[PRAAx] le (num 5 * s_prev) (num 6 * S))
    (hqℓ : Γ ⊢[PRAAx] le (q * q * ℓ_Q_neg) s_Q)
    (hq2 : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le ((s_Q * ℓ_prev + s_prev * ℓ_Q_neg) * S) (two * s_Q * (ℓ_curr * ℓ_prev)) := by
  have ht1 : Γ ⊢[PRAAx] le (num 160 * (s_Q * ℓ_prev * S)) (num 200 * s_Q * (ℓ_curr * ℓ_prev)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 40 * s_Q * ℓ_prev) hℓc)
  have h4ℓ : Γ ⊢[PRAAx] le (num 4 * ℓ_Q_neg) s_Q :=
    le_trans (mul_le_mul_right ℓ_Q_neg
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * two ≐ num 4) (.eqRefl _)
        (Common.mul_le_mul hq2 hq2))) hqℓ
  have hsp' : Γ ⊢[PRAAx] le (num 160 * (s_prev * ℓ_Q_neg * S))
      (num 192 * ℓ_Q_neg * S * S) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 32 * ℓ_Q_neg * S) hsp)
  have hss : Γ ⊢[PRAAx] le (num 192 * ℓ_Q_neg * S * S) (num 75 * s_Q * (ℓ_curr * ℓ_prev)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 3)
        (Common.mul_le_mul (Common.mul_le_mul h4ℓ hℓc) hℓp))
  have hsum : Γ ⊢[PRAAx] le (num 160 * ((s_Q * ℓ_prev + s_prev * ℓ_Q_neg) * S))
      (num 160 * (two * s_Q * (ℓ_curr * ℓ_prev))) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (le_trans (Common.add_le_add ht1 (le_trans hsp' hss))
        (le_congr (by ipra_ring) (by ipra_ring)
          (mul_le_mul_right (s_Q * (ℓ_curr * ℓ_prev))
            (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 275 + num 45 ≐ num 320)
              (le_add_right (num 275) (num 45))))))
  exact mul_le_cancel (d' := num 159) hsum

/-! ## Section 3: Keep-Term Side-Piece Exclusion & `tagStep` Cap Saturation -/

/-- Low side piece (`s ≤ v / 4`) of a designated slot in Lemma `\ref{a:keeptag}` cannot
produce displacement `≥ v`. -/
theorem keep_low_piece_excluded {s v disp err : PTm n}
    (hs : Γ ⊢[PRAAx] le (num 4 * s) v)
    (hd : Γ ⊢[PRAAx] le disp (two * s + err))
    (he : Γ ⊢[PRAAx] lt (two * err) v)
    (hv : Γ ⊢[PRAAx] le v disp) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h1 : Γ ⊢[PRAAx] le (two * v) (num 4 * s + two * err) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two (le_trans hv hd))
  have h2 : Γ ⊢[PRAAx] lt (num 4 * s + two * err) (two * v) :=
    le_trans (le_congr (add_succ (num 4 * s) (two * err))
      (.eqRefl _) (add_le_add_left (num 4 * s) he))
      (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] v + v ≐ two * v)
        (add_le_add_right v hs))
  exact lt_irrefl _ _ (lt_of_le_of_lt h1 h2)

/-- High side piece (`s ≥ 8 v`) of a designated slot in Lemma `\ref{a:keeptag}` cannot
produce displacement `< 2 v`. -/
theorem keep_high_piece_excluded {s v disp err : PTm n}
    (hs : Γ ⊢[PRAAx] le (num 8 * v) s)
    (hd : Γ ⊢[PRAAx] le s (two * (disp + err)))
    (he : Γ ⊢[PRAAx] lt err (two * v))
    (hdisp : Γ ⊢[PRAAx] lt disp (two * v)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h1 : Γ ⊢[PRAAx] le (succ (disp + err)) (two * v + err) :=
    le_congr (succ_add disp err) (.eqRefl _) (add_le_add_right err hdisp)
  have h2 : Γ ⊢[PRAAx] le err (two * v) :=
    le_trans (le_congr (.eqRefl _) ((add_succ err zero).eqTrans (congrSucc (add_zero err)))
      (le_add_right err one)) he
  have hsum : Γ ⊢[PRAAx] lt (disp + err) (num 4 * v) :=
    le_trans h1 (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two * v + two * v ≐ num 4 * v)
      (add_le_add_left (two * v) h2))
  have hlt1 : Γ ⊢[PRAAx] le (succ (two * (disp + err))) (two * (disp + err) + two) :=
    le_congr ((add_succ (two * (disp + err)) zero).eqTrans (congrSucc (add_zero _)))
      (.eqRefl _)
      (add_le_add_left (two * (disp + err))
        (le_congr (.eqRefl one) ((add_succ one zero).eqTrans (congrSucc (add_zero one)))
          (le_add_right one one)))
  have hlt : Γ ⊢[PRAAx] lt (two * (disp + err)) (num 8 * v) :=
    le_trans hlt1
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * succ (disp + err) ≐ two * (disp + err) + two)
        (by ipra_ring : Γ ⊢[PRAAx] two * (num 4 * v) ≐ num 8 * v)
        (mul_le_mul_left two hsum))
  exact lt_irrefl _ _ (lt_of_le_of_lt (le_trans hs hd) hlt)

/-- One capped tag-accumulation step `min(m, t + inc)`. -/
def tagStep (m t inc : PTm n) : PTm n :=
  meet m (t + inc)

/-- Two capped tag-accumulation steps collapse to a single capped step. -/
theorem tagStep_assoc_meet (m t inc₁ inc₂ : PTm n) :
    Γ ⊢[PRAAx] tagStep m (tagStep m t inc₁) inc₂ ≐ meet m (t + (inc₁ + inc₂)) := by
  unfold tagStep
  refine .orE (le_total m (t + inc₁)) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le m (t + inc₁) :: Γ
    have h1 : Δ1 ⊢[PRAAx] meet m (t + inc₁) ≐ m := meet_left Prf.hyp0
    have hL : Δ1 ⊢[PRAAx] meet m (meet m (t + inc₁) + inc₂) ≐ m :=
      (congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (congrAdd h1 (.eqRefl inc₂)))).eqTrans
        (meet_left (le_add_right m inc₂))
    have hR : Δ1 ⊢[PRAAx] meet m (t + (inc₁ + inc₂)) ≐ m :=
      meet_left (le_trans Prf.hyp0
        (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (t + inc₁) inc₂)))
    exact hL.eqTrans hR.eqSymm
  · let Δ2 : List (Fm PTm n) := le (t + inc₁) m :: Γ
    have h1 : Δ2 ⊢[PRAAx] meet m (t + inc₁) ≐ t + inc₁ := meet_right Prf.hyp0
    exact congrMonus (.eqRefl m)
      (congrMonus (.eqRefl m) ((congrAdd h1 (.eqRefl inc₂)).eqTrans (by ipra_ring)))

/-- If designated slots contribute at least `m` tags and are pointwise dominated by the
total per-step increments `incBody`, then the capped tag sum saturates at `m`
(`main.tex` Lemma `\ref{a:keeptag}`). -/
theorem tag_cap_saturated_of_designated (desigBody incBody : PTm 2) (m h₀ x : PTm n)
    (hdom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h₀) ⟶
      le (inst2 desigBody (var 0) (Syn.shift x)) (inst2 incBody (var 0) (Syn.shift x))))
    (hm : Γ ⊢[PRAAx] le m (ap2 (sumF desigBody) h₀ x)) :
    Γ ⊢[PRAAx] meet m (ap2 (sumF incBody) h₀ x) ≐ m := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF desigBody) (var 0) (Syn.shift x)) (ap2 (sumF incBody) (var 0) (Syn.shift x))
  have hle_sum : Γ ⊢[PRAAx] le (ap2 (sumF desigBody) h₀ x) (ap2 (sumF incBody) h₀ x) := by
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst h₀) := by
      refine qfIndUpTo h₀ trivial ?_ ?_
      · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact le_congr (sum_zero _ _).eqSymm (sum_zero _ _).eqSymm (le_refl zero)
      · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift h₀) :: P :: Γ.map Fm.shift
        have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift h₀) := Prf.hyp0
        have ih : Δ ⊢[PRAAx]
            le (ap2 (sumF desigBody) (var 0) (Syn.shift x))
              (ap2 (sumF incBody) (var 0) (Syn.shift x)) := Prf.hyp1
        have hstep := ((allE_shift hdom).wk.wk).impE hlt
        exact le_congr (sum_succ (Γ := Δ) desigBody (var 0) (Syn.shift x)).eqSymm
          (sum_succ (Γ := Δ) incBody (var 0) (Syn.shift x)).eqSymm
          (Common.add_le_add ih hstep)
    simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main
  exact meet_left (le_trans hm hle_sum)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.PadSplitClockAndKeepElimination
