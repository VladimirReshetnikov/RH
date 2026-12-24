import IPRADerivations.Combinatorics.BinomialLegendreActivation
import IPRADerivations.Foundations.DivisionBounds

/-!
# Digit Assembly, Triangular Carry-Perturbed Reads, and Sharing-Term Cancellation

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 12 (`Combining the digits`, `main.tex` lines 7134–7505) and Section 4.4
(`Proof of the main theorem from the two bounds`, `main.tex` lines 2969–3035):

1. **Section 1 — Radix Output Decoding, Three-Share Lifted Carry, and Aperture Profile**:
   - `radixOutput`, `radixOutput_rem`, `radixOutput_quo` (exact decoding of `Y₀`, `Y₁` from
     `y = Y₀ + q^m Y₁`).
   - `threeShareCarry`, `threeShare_exact_lift` (`w = U₁ + U₂ + U₃ + q^N C`),
     `threeShareCarry_bound` (`C ≤ W_max` when `w ≤ W_max · q^N`).
   - `apertureSupportHeight`, `apertureSupportHeight_zero_on_cone`,
     `apertureProfile`, `apertureProfile_le_s`, `apertureProfile_eq_s_on_cone`
     (eq. `(a:chosenprofile)`).

2. **Section 2 — Triangular Carry-Perturbed Digit Read (`main.tex` Lemma `\ref{a:triangular}`)**:
   - `triangular_digit_read_cleared`:
     `p_τ · q_τ · Δ_q ≤ p_τ · q_τ · D_full + q_τ^2 · ε + p_τ^2 · I_q`.
   - `triangular_digit_read_recip`: `τ = 1 / T` giving `T · Δ_q ≤ T · D_full + T^2 · ε + I_q`.
   - `triangular_digit_read_sqrt_recip`: `R = T^2`, `T^2 · ε ≤ C_ε` giving
     `T · Δ_q ≤ T · D_full + C_ε + I_q`.

3. **Section 3 — Sharing-Term Cancellation, Three-Block Precision Schedule, and
   Two-Bounds Contradiction (`main.tex` Proposition `\ref{a:estimate}` & Theorem `\ref{r:main}`)**:
   - `sharing_cancellation_assembly`:
     `H_T + B_low + A_gain ≤ J_T + N · (I_q - Δ_q) + C_log + B_defect + L_digits`.
   - `three_block_interval_partition`: `(j₂ - j₁) + (j₃ - j₂) + (j₄ - j₃) = j₄ - j₁`.
   - `three_block_loss_sum`: piecewise-bounded sum over `[m, N)` capped by
     `(j₂ - m) e₁ + (j₃ - j₂) e₂ + (N - j₃) e₃`.
   - `two_bounds_rh_contradiction`: arithmetic upper bound + assembly lower bound + strict
     surplus derive `⊥` in embedded iPRA.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.DigitAssemblyAndCarryCancellation

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one b :=
  le_trans (succ_le_succ_of_le (zero_le a)) h
where
  succ_le_succ_of_le {x y : PTm n} (hxy : Γ ⊢[PRAAx] le x y) :
      Γ ⊢[PRAAx] le (succ x) (succ y) :=
    le_congr ((add_succ x zero).eqTrans (congrSucc (add_zero x)))
      ((add_succ y zero).eqTrans (congrSucc (add_zero y)))
      (add_le_add_right one hxy)

/-! ## Section 1: Radix Output Decoding, Three-Share Lifted Carry, and Aperture Profile -/

/-- Packed two-block output label `y = Y₀ + q^m · Y₁` (`main.tex` eq. `(a:outputandmask)`). -/
def radixOutput (q m Y₀ Y₁ : PTm n) : PTm n :=
  Y₀ + pw q m * Y₁

/-- Reduction of `radixOutput q m Y₀ Y₁` modulo `q^m` recovers `Y₀` when `Y₀ < q^m`. -/
theorem radixOutput_rem {q m Y₀ Y₁ : PTm n} (hY₀ : Γ ⊢[PRAAx] lt Y₀ (pw q m)) :
    Γ ⊢[PRAAx] rem (radixOutput q m Y₀ Y₁) (pw q m) ≐ Y₀ :=
  (div_mod_unique_at (Common.pos_of_one_le (one_le_of_lt hY₀))
    (add_comm Y₀ (pw q m * Y₁)) hY₀).andE₂

/-- Exact division of `radixOutput q m Y₀ Y₁` by `q^m` recovers `Y₁` when `Y₀ < q^m`. -/
theorem radixOutput_quo {q m Y₀ Y₁ : PTm n} (hY₀ : Γ ⊢[PRAAx] lt Y₀ (pw q m)) :
    Γ ⊢[PRAAx] quo (radixOutput q m Y₀ Y₁) (pw q m) ≐ Y₁ :=
  (div_mod_unique_at (Common.pos_of_one_le (one_le_of_lt hY₀))
    (add_comm Y₀ (pw q m * Y₁)) hY₀).andE₁

/-- Lifted integer carry `C = ⌊(w - (U₁ + U₂ + U₃)) / q^N⌋` (`main.tex` eq. `(a:integercarry)`). -/
def threeShareCarry (q N w U₁ U₂ U₃ : PTm n) : PTm n :=
  quo (monus w (U₁ + U₂ + U₃)) (pw q N)

/-- Exact lifted identity `w = (U₁ + U₂ + U₃) + q^N · C` in `ℕ` whenever the three shares
sum below `w` and agree with `w` modulo `q^N`. -/
theorem threeShare_exact_lift {q N w U₁ U₂ U₃ : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (hle : Γ ⊢[PRAAx] le (U₁ + U₂ + U₃) w)
    (hcong : Γ ⊢[PRAAx] rem (monus w (U₁ + U₂ + U₃)) (pw q N) ≐ zero) :
    Γ ⊢[PRAAx] w ≐ (U₁ + U₂ + U₃) + pw q N * threeShareCarry q N w U₁ U₂ U₃ := by
  have hp := Common.pos_of_one_le (pw_one_le hq N)
  have hdm : Γ ⊢[PRAAx] monus w (U₁ + U₂ + U₃) ≐
      pw q N * threeShareCarry q N w U₁ U₂ U₃ :=
    ((div_mod_at (x := monus w (U₁ + U₂ + U₃)) hp).andE₁.eqTrans
      (congrAdd (.eqRefl _) hcong)).eqTrans (add_zero _)
  exact (eq_add_of_le hle).eqTrans (congrAdd (.eqRefl _) hdm)

/-- Upper bound on the lifted integer carry: `w ≤ W_max · q^N` implies `C ≤ W_max`. -/
theorem threeShareCarry_bound {q N w U₁ U₂ U₃ W_max : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le w (W_max * pw q N)) :
    Γ ⊢[PRAAx] le (threeShareCarry q N w U₁ U₂ U₃) W_max := by
  have h1 : Γ ⊢[PRAAx] le (pw q N * threeShareCarry q N w U₁ U₂ U₃)
      (monus w (U₁ + U₂ + U₃)) :=
    le_congr (.eqRefl _)
      (div_mod_at (x := monus w (U₁ + U₂ + U₃))
        (Common.pos_of_one_le (pw_one_le hq N))).andE₁.eqSymm
      (le_add_right _ _)
  have h2 : Γ ⊢[PRAAx] le (monus w (U₁ + U₂ + U₃)) w := Common.monus_le_self _ _
  have h3 : Γ ⊢[PRAAx] le (pw q N * threeShareCarry q N w U₁ U₂ U₃) (pw q N * W_max) :=
    le_congr (.eqRefl _) (mul_comm W_max (pw q N)) (le_trans (le_trans h1 h2) hw)
  exact Common.mul_cancel_le (pw_one_le hq N) h3

/-- Cleared supporting height `h_{K_y}(r, s) = L₀ · ((2s - r)_+ + (r - 3s)_+)` for the
aperture `Ω = {2s ≤ r ≤ 3s}` (`main.tex` §12.1). -/
def apertureSupportHeight (L₀ r s : PTm n) : PTm n :=
  L₀ * (monus (two * s) r + monus r (num 3 * s))

/-- On the aperture `2s ≤ r ≤ 3s`, the supporting height vanishes identically. -/
theorem apertureSupportHeight_zero_on_cone {L₀ r s : PTm n}
    (hlo : Γ ⊢[PRAAx] le (two * s) r) (hhi : Γ ⊢[PRAAx] le r (num 3 * s)) :
    Γ ⊢[PRAAx] apertureSupportHeight L₀ r s ≐ zero := by
  unfold apertureSupportHeight
  exact (congrMul (.eqRefl L₀) ((congrAdd hlo hhi).eqTrans (zero_add zero))).eqTrans (mul_zero L₀)

/-- Chosen digit-sharing profile `F = min(s, (2s - h_{K_y})_+)` (`main.tex` eq. `(a:chosenprofile)`). -/
def apertureProfile (L₀ r s : PTm n) : PTm n :=
  monus s (monus s (monus (two * s) (apertureSupportHeight L₀ r s)))

/-- Everywhere upper cap `F ≤ s`. -/
theorem apertureProfile_le_s (L₀ r s : PTm n) :
    Γ ⊢[PRAAx] le (apertureProfile L₀ r s) s :=
  Common.monus_le_self s _

/-- On the aperture `2s ≤ r ≤ 3s`, the profile equals `s` identically. -/
theorem apertureProfile_eq_s_on_cone {L₀ r s : PTm n}
    (hlo : Γ ⊢[PRAAx] le (two * s) r) (hhi : Γ ⊢[PRAAx] le r (num 3 * s)) :
    Γ ⊢[PRAAx] apertureProfile L₀ r s ≐ s := by
  unfold apertureProfile
  have hh := apertureSupportHeight_zero_on_cone (L₀ := L₀) hlo hhi
  have h1 : Γ ⊢[PRAAx] monus (two * s) (apertureSupportHeight L₀ r s) ≐ two * s :=
    (congrMonus (.eqRefl _) hh).eqTrans (monus_zero (two * s))
  have h2 : Γ ⊢[PRAAx] monus s (two * s) ≐ zero :=
    le_congr (.eqRefl s) (by ipra_ring : Γ ⊢[PRAAx] s + s ≐ two * s) (le_add_right s s)
  exact (congrMonus (.eqRefl s) ((congrMonus (.eqRefl s) h1).eqTrans h2)).eqTrans (monus_zero s)

/-! ## Section 2: Triangular Carry-Perturbed Digit Read (`main.tex` Lemma `\ref{a:triangular}`) -/

/-- **Cleared Triangular Carry-Perturbed Digit Read (`main.tex` Lemma `\ref{a:triangular}`)**:
with rational depth `τ = p_τ / q_τ`, standalone read `p_τ · Δ_q ≤ q_τ · (R_τ + ε)`,
convexity `q_τ · R_τ ≤ p_τ · D_after`, joint two-order identity `D_full + a₁ = a₀ + D_after`,
and auxiliary upper bound `q_τ · a₁ ≤ p_τ · I_q`, we have
`p_τ · q_τ · Δ_q ≤ p_τ · q_τ · D_full + q_τ^2 · ε + p_τ^2 · I_q`. -/
theorem triangular_digit_read_cleared {p_τ q_τ Δ_q R_τ ε D_after D_full a₀ a₁ I_q : PTm n}
    (hstand : Γ ⊢[PRAAx] le (p_τ * Δ_q) (q_τ * (R_τ + ε)))
    (hconv : Γ ⊢[PRAAx] le (q_τ * R_τ) (p_τ * D_after))
    (hjoint : Γ ⊢[PRAAx] D_full + a₁ ≐ a₀ + D_after)
    (haux : Γ ⊢[PRAAx] le (q_τ * a₁) (p_τ * I_q)) :
    Γ ⊢[PRAAx] le (p_τ * q_τ * Δ_q) (p_τ * q_τ * D_full + q_τ * q_τ * ε + p_τ * p_τ * I_q) := by
  have h1 : Γ ⊢[PRAAx] le (q_τ * (p_τ * Δ_q)) (q_τ * (q_τ * R_τ) + q_τ * q_τ * ε) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left q_τ hstand)
  have h2 : Γ ⊢[PRAAx] le (q_τ * (q_τ * R_τ) + q_τ * q_τ * ε)
      (q_τ * (p_τ * D_after) + q_τ * q_τ * ε) :=
    add_le_add_right (q_τ * q_τ * ε) (mul_le_mul_left q_τ hconv)
  have hda : Γ ⊢[PRAAx] le D_after (D_full + a₁) :=
    le_congr (.eqRefl _) hjoint.eqSymm (le_add_left D_after a₀)
  have h3 : Γ ⊢[PRAAx] le (p_τ * q_τ * D_after) (p_τ * q_τ * D_full + p_τ * (q_τ * a₁)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (p_τ * q_τ) hda)
  have h4 : Γ ⊢[PRAAx] le (p_τ * q_τ * D_full + p_τ * (q_τ * a₁))
      (p_τ * q_τ * D_full + p_τ * p_τ * I_q) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left _ (mul_le_mul_left p_τ haux))
  have h12 : Γ ⊢[PRAAx] le (p_τ * q_τ * Δ_q) (p_τ * q_τ * D_after + q_τ * q_τ * ε) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_trans h1 h2)
  have h34 : Γ ⊢[PRAAx] le (p_τ * q_τ * D_after + q_τ * q_τ * ε)
      (p_τ * q_τ * D_full + q_τ * q_τ * ε + p_τ * p_τ * I_q) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (q_τ * q_τ * ε) (le_trans h3 h4))
  exact le_trans h12 h34

/-- Reciprocal-depth specialization `τ = 1 / T`:
`T · Δ_q ≤ T · D_full + T^2 · ε + I_q`. -/
theorem triangular_digit_read_recip {T Δ_q R_τ ε D_after D_full a₀ a₁ I_q : PTm n}
    (hstand : Γ ⊢[PRAAx] le Δ_q (T * (R_τ + ε)))
    (hconv : Γ ⊢[PRAAx] le (T * R_τ) D_after)
    (hjoint : Γ ⊢[PRAAx] D_full + a₁ ≐ a₀ + D_after)
    (haux : Γ ⊢[PRAAx] le (T * a₁) I_q) :
    Γ ⊢[PRAAx] le (T * Δ_q) (T * D_full + T * T * ε + I_q) := by
  have h := triangular_digit_read_cleared (p_τ := one) (q_τ := T)
    (le_congr (one_mul Δ_q).eqSymm (.eqRefl _) hstand)
    (le_congr (.eqRefl _) (one_mul D_after).eqSymm hconv)
    hjoint
    (le_congr (.eqRefl _) (one_mul I_q).eqSymm haux)
  exact le_congr (by ipra_ring) (by ipra_ring) h

/-- Square-root precision specialization (`R = T^2`, `τ = R^{-1/2} = 1/T`, `T^2 · ε ≤ C_ε`):
`T · Δ_q ≤ T · D_full + C_ε + I_q` (matching `main.tex` §12.4: `ε/τ + τ I_F = O(1/T)`). -/
theorem triangular_digit_read_sqrt_recip {T Δ_q R_τ ε D_after D_full a₀ a₁ I_q C_ε : PTm n}
    (hstand : Γ ⊢[PRAAx] le Δ_q (T * (R_τ + ε)))
    (hconv : Γ ⊢[PRAAx] le (T * R_τ) D_after)
    (hjoint : Γ ⊢[PRAAx] D_full + a₁ ≐ a₀ + D_after)
    (haux : Γ ⊢[PRAAx] le (T * a₁) I_q)
    (hε : Γ ⊢[PRAAx] le (T * T * ε) C_ε) :
    Γ ⊢[PRAAx] le (T * Δ_q) (T * D_full + C_ε + I_q) :=
  le_trans (triangular_digit_read_recip hstand hconv hjoint haux)
    (add_le_add_right I_q (add_le_add_left (T * D_full) hε))

/-! ## Section 3: Sharing-Term Cancellation, Three-Block Schedule, and Two-Bounds Contradiction -/

/-- **Assembly Estimate — Cancellation of the Sharing Term (`main.tex` Proposition `\ref{a:estimate}`,
eq. `(a:assemblyestimate)`)**: cancels `H_digits`, `J_digits`, `P₀`, `B_share`, `M_inc`, and
the aperture sharing term `N · Δ_q` to yield:
`H_T + B_low + A_gain ≤ J_T + N · (I_q - Δ_q) + C_log + B_defect + L_digits`. -/
theorem sharing_cancellation_assembly
    {H_T H_digits P₀ B_share N I_q C_log J_T J_digits B_low B_defect A_gain M_inc L_digits Δ_q : PTm n}
    (hH : Γ ⊢[PRAAx] le H_T (H_digits + P₀ + B_share + N * I_q + C_log))
    (hbirth : Γ ⊢[PRAAx] le (H_digits + B_low) (J_digits + B_defect))
    (hJ : Γ ⊢[PRAAx] le (J_digits + P₀ + B_share + A_gain + M_inc) J_T)
    (hmask : Γ ⊢[PRAAx] le (N * Δ_q) (M_inc + L_digits))
    (hΔI : Γ ⊢[PRAAx] le Δ_q I_q) :
    Γ ⊢[PRAAx] le (H_T + B_low + A_gain)
      (J_T + N * monus I_q Δ_q + C_log + B_defect + L_digits) := by
  have h12 := Common.add_le_add hH hbirth
  have h34 := Common.add_le_add hJ hmask
  have hall := Common.add_le_add h12 h34
  have hNI : Γ ⊢[PRAAx] N * I_q ≐ N * Δ_q + N * monus I_q Δ_q :=
    (congrMul (.eqRefl N) (eq_add_of_le hΔI)).eqTrans (by ipra_ring)
  let K := H_digits + J_digits + P₀ + B_share + M_inc + N * Δ_q
  have hlhs : Γ ⊢[PRAAx]
      ((H_T + (H_digits + B_low)) + ((J_digits + P₀ + B_share + A_gain + M_inc) + N * Δ_q)) ≐
      (H_T + B_low + A_gain) + K := by dsimp only [K]; ipra_ring
  have hrhs : Γ ⊢[PRAAx]
      (((H_digits + P₀ + B_share + N * I_q + C_log) + (J_digits + B_defect)) +
        (J_T + (M_inc + L_digits))) ≐
      (J_T + N * monus I_q Δ_q + C_log + B_defect + L_digits) + K := by
    have hsub := congrAdd (congrAdd (congrAdd (congrAdd (congrAdd (.eqRefl H_digits) (.eqRefl P₀))
        (.eqRefl B_share)) hNI) (.eqRefl C_log)) (.eqRefl (J_digits + B_defect))
    exact (congrAdd hsub (.eqRefl _)).eqTrans (by dsimp only [K]; ipra_ring)
  exact le_of_add_le_add_right (le_congr hlhs hrhs hall)

/-- Exact length partition for the three-block precision schedule `j₁ ≤ j₂ ≤ j₃ ≤ j₄`
(`main.tex` §12.4). -/
theorem three_block_interval_partition {j₁ j₂ j₃ j₄ : PTm n}
    (h₁₂ : Γ ⊢[PRAAx] le j₁ j₂) (h₂₃ : Γ ⊢[PRAAx] le j₂ j₃) (h₃₄ : Γ ⊢[PRAAx] le j₃ j₄) :
    Γ ⊢[PRAAx] (monus j₂ j₁ + monus j₃ j₂) + monus j₄ j₃ ≐ monus j₄ j₁ := by
  have heq : Γ ⊢[PRAAx] j₁ + ((monus j₂ j₁ + monus j₃ j₂) + monus j₄ j₃) ≐ j₁ + monus j₄ j₁ := by
    have e1 := eq_add_of_le h₁₂
    have e2 := eq_add_of_le h₂₃
    have e3 := eq_add_of_le h₃₄
    have e4 := eq_add_of_le (le_trans (le_trans h₁₂ h₂₃) h₃₄)
    have hstep : Γ ⊢[PRAAx] j₁ + ((monus j₂ j₁ + monus j₃ j₂) + monus j₄ j₃) ≐ j₄ :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐ ((j₁ + monus j₂ j₁) + monus j₃ j₂) + monus j₄ j₃).eqTrans
        ((congrAdd (congrAdd e1.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
          ((congrAdd e2.eqSymm (.eqRefl _)).eqTrans e3.eqSymm))
    exact hstep.eqTrans e4
  exact add_left_cancel heq

private theorem sum_le_mul_of_all_le (lossBody : PTm 2) (L x C : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift C))) :
    Γ ⊢[PRAAx] le (ap2 (sumF lossBody) L x) (L * C) := by
  let P : Fm PTm (n + 1) := le (ap2 (sumF lossBody) (var 0) (Syn.shift x)) (var 0 * Syn.shift C)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst L) := by
    refine qfIndUpTo L trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift L) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift L) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (ap2 (sumF lossBody) (var 0) (Syn.shift x)) (var 0 * Syn.shift C) :=
        Prf.hyp1
      have hid : (fun i : Fin (n + 1) =>
          Syn.subst (Syn.inst (var 0 : PTm (n + 1)))
            (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
          (var : Fin (n + 1) → PTm (n + 1)) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [Syn.up, Syn.inst]
        | succ j => simp [Syn.up, Syn.inst]
      have hinst : (Γ.map Fm.shift) ⊢[PRAAx]
          lt (var 0) (Syn.shift L) ⟶
            le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift C) := by
        have h1 := Prf.allE (var 0) (Prf.shift h)
        have heq : ((lt (var 0) (Syn.shift L) ⟶
            le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift C)).subst
            (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))))).subst
            (Syn.inst (var 0 : PTm (n + 1))) =
            (lt (var 0) (Syn.shift L) ⟶
              le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift C)) := by
          rw [Fm.subst_subst, hid, Fm.subst_id]
        exact heq ▸ h1
      have hterm : Δ ⊢[PRAAx] le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift C) :=
        hinst.wk.wk.impE hlt
      have hs : Δ ⊢[PRAAx] ap2 (sumF lossBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF lossBody) (var 0) (Syn.shift x) + inst2 lossBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) lossBody (var 0) (Syn.shift x)
      have hrhs : Δ ⊢[PRAAx] var 0 * Syn.shift C + Syn.shift C ≐ succ (var 0) * Syn.shift C :=
        (congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm).eqTrans
          ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ (var 0 + one) * Syn.shift C).eqTrans
            (congrMul ((add_succ (var 0) zero).eqTrans (congrSucc (add_zero _))) (.eqRefl _)))
      exact le_congr hs.eqSymm hrhs (Common.add_le_add ih hterm)
  simpa only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- **Three-Block Precision Loss Sum (`main.tex` §12.4)**: if a per-digit loss function
is bounded by `e₁`, `e₂`, `e₃` on the three consecutive blocks of lengths `L₁`, `L₂`, `L₃`,
then the total loss over `L₁ + L₂ + L₃` digits is at most `L₁ · e₁ + L₂ · e₂ + L₃ · e₃`. -/
theorem three_block_loss_sum (lossBody : PTm 2) (L₁ L₂ L₃ x e₁ e₂ e₃ : PTm n)
    (h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L₁) ⟶
      le (inst2 lossBody (var 0) (Syn.shift x)) (Syn.shift e₁)))
    (h2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L₂) ⟶
      le (inst2 (offB lossBody) (var 0) (Syn.shift (pairT L₁ x))) (Syn.shift e₂)))
    (h3 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L₃) ⟶
      le (inst2 (offB lossBody) (var 0) (Syn.shift (pairT (L₁ + L₂) x))) (Syn.shift e₃))) :
    Γ ⊢[PRAAx] le (ap2 (sumF lossBody) (L₁ + L₂ + L₃) x) (L₁ * e₁ + L₂ * e₂ + L₃ * e₃) := by
  have hs := sum_split₃ (Γ := Γ) lossBody L₁ L₂ L₃ x
  have hb1 := sum_le_mul_of_all_le lossBody L₁ x e₁ h1
  have hb2 := sum_le_mul_of_all_le (offB lossBody) L₂ (pairT L₁ x) e₂ h2
  have hb3 := sum_le_mul_of_all_le (offB lossBody) L₃ (pairT (L₁ + L₂) x) e₃ h3
  exact le_congr hs.eqSymm (.eqRefl _) (Common.add_le_add (Common.add_le_add hb1 hb2) hb3)

/-- **Main Two-Bounds Contradiction (`main.tex` Theorem `\ref{r:main}`, §4.4)**:
combining the arithmetic upper bound `J_T ≤ H_T + B_low + E_arith` (Theorem `\ref{r:bound}`),
the geometric digit-assembly lower bound (Proposition `\ref{a:estimate}`), and strict surplus
`E_arith + N · (I_q - Δ_q) + C_log + B_defect + L_digits < A_gain` yields `⊥` in embedded iPRA. -/
theorem two_bounds_rh_contradiction
    {H_T H_digits P₀ B_share N I_q C_log J_T J_digits B_low B_defect A_gain M_inc L_digits Δ_q E_arith : PTm n}
    (harith : Γ ⊢[PRAAx] le J_T (H_T + B_low + E_arith))
    (hH : Γ ⊢[PRAAx] le H_T (H_digits + P₀ + B_share + N * I_q + C_log))
    (hbirth : Γ ⊢[PRAAx] le (H_digits + B_low) (J_digits + B_defect))
    (hJ : Γ ⊢[PRAAx] le (J_digits + P₀ + B_share + A_gain + M_inc) J_T)
    (hmask : Γ ⊢[PRAAx] le (N * Δ_q) (M_inc + L_digits))
    (hΔI : Γ ⊢[PRAAx] le Δ_q I_q)
    (hsurplus : Γ ⊢[PRAAx] lt (E_arith + N * monus I_q Δ_q + C_log + B_defect + L_digits) A_gain) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hasm := sharing_cancellation_assembly hH hbirth hJ hmask hΔI
  let L := N * monus I_q Δ_q + C_log + B_defect + L_digits
  have hle : Γ ⊢[PRAAx] le (H_T + B_low + A_gain) (H_T + B_low + (E_arith + L)) :=
    le_trans hasm (le_congr (by dsimp only [L]; ipra_ring) (by dsimp only [L]; ipra_ring) (add_le_add_right L harith))
  have hcancel : Γ ⊢[PRAAx] le A_gain (E_arith + L) :=
    le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _) hle)
  have hsurp' : Γ ⊢[PRAAx] lt (E_arith + L) A_gain :=
    le_congr (by dsimp only [L]; ipra_ring) (.eqRefl _) hsurplus
  exact lt_irrefl _ _ (lt_of_lt_of_le hsurp' hcancel)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.DigitAssemblyAndCarryCancellation
