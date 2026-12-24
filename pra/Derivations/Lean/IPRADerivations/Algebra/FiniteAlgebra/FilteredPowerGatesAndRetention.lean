import IPRADerivations.Algebra.FiniteAlgebra.LatticeSplitAndFanWalls

/-!
# Filtered-Power Gates, Retention Bin Variation, and Low-Digit Integrality

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 15 (`A filtered power of one signal` & `Propagation through the filter`,
`main.tex` lines 8625–9120, eqs. `(t:two-products)`, `(t:fraction)`, Definition `\ref{t:retention}`):

1. **Section 1 — Two-Products Gate Identity, Input Holding Support `K_in`, and Gap-Split Overlap**:
   - `two_products_add_identity`, `two_products_monus_identity` (`main.tex` eq. `(t:two-products)`).
   - `inputHoldingSupport`, `inputHoldingSupport_zero_on_sector`,
     `inputHoldingSupport_ge_W0_above_sector` (`main.tex` lines 8822–8834).
   - `gap_up_support_lower`, `gap_smaller_support_cap` (`main.tex` lines 8883–8886, 8999).

2. **Section 2 — Retention Gate `2 χ` Bin-Variation Bound & High-Seed `[1/(2q), 2/q]` Verification**:
   - `retention_ratio_bin_variation` (`main.tex` eq. `(t:fraction)`, lines 9055–9060).
   - `high_seed_last_stage_lower`, `high_seed_last_stage_upper` (`main.tex` lines 9062–9065).

3. **Section 3 — Low-Digit Scaled Output Integrality, Free Lower-Degree Witness, and Stage Width Growth**:
   - `low_digit_multiplier_exponent` (`main.tex` eqs. (8949)–(8952)).
   - `low_digit_lower_degree_factor_witness` (`main.tex` Table line 9114).
   - `low_digit_residue_recovers_A` (`main.tex` line 9016).
   - `stage_log_width_growth` (`main.tex` lines 8990–8993).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerGatesAndRetention

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_triangle absd_scale_eq)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_le_left meet_le_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

/-! ## Section 1: Two-Products Gate Identity, Input Support `K_in`, and Gap-Split Overlap -/

/-- Additive form of the two-products gate identity (`main.tex` eq. `(t:two-products)`):
for `b = u + a` and `branch1 = b · v`, we have `u · v + a · v = branch1`. -/
theorem two_products_add_identity {b u a v branch1 : PTm n}
    (hb : Γ ⊢[PRAAx] b ≐ u + a) (hbr : Γ ⊢[PRAAx] branch1 ≐ b * v) :
    Γ ⊢[PRAAx] u * v + a * v ≐ branch1 :=
  (by ipra_ring : Γ ⊢[PRAAx] u * v + a * v ≐ (u + a) * v).eqTrans
    ((congrMul hb.eqSymm (.eqRefl v)).eqTrans hbr.eqSymm)

/-- Subtractive form of the two-products gate identity (`main.tex` eq. `(t:two-products)`):
`branch1 ∸ a · v = u · v`. -/
theorem two_products_monus_identity {b u a v branch1 : PTm n}
    (hb : Γ ⊢[PRAAx] b ≐ u + a) (hbr : Γ ⊢[PRAAx] branch1 ≐ b * v) :
    Γ ⊢[PRAAx] monus branch1 (a * v) ≐ u * v :=
  (congrMonus (two_products_add_identity hb hbr).eqSymm (.eqRefl (a * v))).eqTrans
    (add_monus (u * v) (a * v))

/-- Upper-edge component `W_0 · (R ∸ (T_0 - 1) s)` of the input holding polytope `K_in`
(`main.tex` lines 8822–8834). -/
def inputHoldingSupport (W₀ T₀ s R : PTm n) : PTm n :=
  W₀ * monus R (monus T₀ one * s)

/-- `inputHoldingSupport` vanishes on the allowed slope sector `R ≤ (T_0 - 1) s`. -/
theorem inputHoldingSupport_zero_on_sector {W₀ T₀ s R : PTm n}
    (h : Γ ⊢[PRAAx] le R (monus T₀ one * s)) :
    Γ ⊢[PRAAx] inputHoldingSupport W₀ T₀ s R ≐ zero :=
  (congrMul (.eqRefl W₀) h).eqTrans (mul_zero W₀)

/-- Strictly above the sector (`(T_0 - 1) s < R`), `inputHoldingSupport ≥ W_0`. -/
theorem inputHoldingSupport_ge_W0_above_sector {W₀ T₀ s R : PTm n}
    (h : Γ ⊢[PRAAx] lt (monus T₀ one * s) R) :
    Γ ⊢[PRAAx] le W₀ (inputHoldingSupport W₀ T₀ s R) :=
  le_congr (Common.mul_one_right W₀) (.eqRefl _)
    (mul_le_mul_left W₀ (Common.one_le_monus_of_lt _ _ h))

/-- Up-packet gap-split support lower bound (`main.tex` lines 8883–8886):
when `r ≤ 2 g s`, we have `B^{210} g s ≤ B^{210} (3 g s ∸ r)`. -/
theorem gap_up_support_lower {B210 g s r : PTm n}
    (hr : Γ ⊢[PRAAx] le r (two * g * s)) :
    Γ ⊢[PRAAx] le (B210 * g * s) (B210 * monus (num 3 * g * s) r) := by
  have hsub : Γ ⊢[PRAAx] le (g * s) (monus (num 3 * g * s) r) := by
    have hsum : Γ ⊢[PRAAx] le (g * s + r) (num 3 * g * s) :=
      le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] g * s + two * g * s ≐ num 3 * g * s)
        (add_le_add_left (g * s) hr)
    have hr3 : Γ ⊢[PRAAx] le r (num 3 * g * s) := le_trans (le_add_left r (g * s)) hsum
    exact le_of_add_le_add_right (c := r)
      (le_congr (.eqRefl _) ((eq_add_of_le hr3).eqTrans (add_comm r _)) hsum)
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left B210 hsub)

/-- Smaller support of the two gap-split segments is capped by `3 B^{210} g s`
(`main.tex` line 8999). -/
theorem gap_smaller_support_cap (B210 g s r_pos r_neg : PTm n) :
    Γ ⊢[PRAAx]
      le (meet (B210 * monus (num 3 * g * s + r_neg) r_pos)
               (B210 * monus (num 3 * g * s + r_pos) r_neg))
         (num 3 * B210 * g * s) := by
  refine .orE (le_total r_neg r_pos) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le r_neg r_pos :: Γ
    have hsub : Δ1 ⊢[PRAAx] le (monus (num 3 * g * s + r_neg) r_pos) (num 3 * g * s) := by
      refine .orE (le_total (num 3 * g * s + r_neg) r_pos) ?_ ?_
      · exact le_congr (Prf.hyp0 : _ ⊢[PRAAx] monus (num 3 * g * s + r_neg) r_pos ≐ zero).eqSymm
          (.eqRefl _) (zero_le _)
      · exact le_of_add_le_add_right (c := r_pos)
          (le_congr ((eq_add_of_le (Prf.hyp0 : _ ⊢[PRAAx] le r_pos (num 3 * g * s + r_neg))).eqTrans
              (add_comm r_pos _)) (.eqRefl _)
            (add_le_add_left (num 3 * g * s) (Prf.hyp1 : _ ⊢[PRAAx] le r_neg r_pos)))
    exact le_trans (meet_le_left _ _)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left B210 hsub))
  · let Δ2 : List (Fm PTm n) := le r_pos r_neg :: Γ
    have hsub : Δ2 ⊢[PRAAx] le (monus (num 3 * g * s + r_pos) r_neg) (num 3 * g * s) := by
      refine .orE (le_total (num 3 * g * s + r_pos) r_neg) ?_ ?_
      · exact le_congr (Prf.hyp0 : _ ⊢[PRAAx] monus (num 3 * g * s + r_pos) r_neg ≐ zero).eqSymm
          (.eqRefl _) (zero_le _)
      · exact le_of_add_le_add_right (c := r_neg)
          (le_congr ((eq_add_of_le (Prf.hyp0 : _ ⊢[PRAAx] le r_neg (num 3 * g * s + r_pos))).eqTrans
              (add_comm r_neg _)) (.eqRefl _)
            (add_le_add_left (num 3 * g * s) (Prf.hyp1 : _ ⊢[PRAAx] le r_pos r_neg)))
    exact le_trans (meet_le_right _ _)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left B210 hsub))

/-! ## Section 2: Retention Gate `2 χ` Bin-Variation Bound & High-Seed `[1/(2q), 2/q]` Verification -/

/-- **Uniform `2 χ` retention bound across a bin** (`main.tex` eq. `(t:fraction)`, lines 9055–9060):
if one witness triple `(N, D)` satisfies `|N/D - 1/i| ≤ χ`, another triple `(N', D')` satisfies
`|N' - N| ≤ 2 w_f` and `|D' - D| ≤ 2 w_f`, and `(4 D_χ + 2 χ_num) w_f ≤ χ_num D'`,
then `|N'/D' - 1/i| ≤ 2 χ`. -/
theorem retention_ratio_bin_variation {i D_chi chi_num N D N' D' w_f : PTm n}
    (hi : Γ ⊢[PRAAx] le one i)
    (hret : Γ ⊢[PRAAx] le (absd (i * D_chi * N) (D_chi * D)) (i * chi_num * D))
    (hN : Γ ⊢[PRAAx] le (absd N' N) (two * w_f))
    (hD : Γ ⊢[PRAAx] le (absd D' D) (two * w_f))
    (hw : Γ ⊢[PRAAx] le (num 4 * D_chi * w_f + two * chi_num * w_f) (chi_num * D')) :
    Γ ⊢[PRAAx] le (absd (i * D_chi * N') (D_chi * D')) (i * (two * chi_num) * D') := by
  have htri : Γ ⊢[PRAAx] le (absd (i * D_chi * N') (D_chi * D'))
      (absd (i * D_chi * N') (i * D_chi * N) +
        (absd (i * D_chi * N) (D_chi * D) + absd (D_chi * D) (D_chi * D'))) :=
    le_trans (absd_triangle (i * D_chi * N') (i * D_chi * N) (D_chi * D'))
      (add_le_add_left _ (absd_triangle (i * D_chi * N) (D_chi * D) (D_chi * D')))
  have ht1 : Γ ⊢[PRAAx] le (absd (i * D_chi * N') (i * D_chi * N)) (i * (two * D_chi * w_f)) :=
    le_congr (absd_scale_eq (i * D_chi) N' N).eqSymm (by ipra_ring)
      (mul_le_mul_left (i * D_chi) hN)
  have hD_le : Γ ⊢[PRAAx] le D (D' + two * w_f) :=
    le_trans (le_absd_r D' D) (add_le_add_left D' hD)
  have ht2 : Γ ⊢[PRAAx] le (absd (i * D_chi * N) (D_chi * D))
      (i * chi_num * D' + i * (two * chi_num * w_f)) :=
    le_trans hret (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (i * chi_num) hD_le))
  have ht3 : Γ ⊢[PRAAx] le (absd (D_chi * D) (D_chi * D')) (i * (two * D_chi * w_f)) :=
    le_trans
      (le_congr ((absd_scale_eq D_chi D D').eqTrans (congrMul (.eqRefl D_chi) (absd_symm D D'))).eqSymm
        (by ipra_ring) (mul_le_mul_left D_chi hD))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (two * D_chi * w_f) hi))
  have hsum : Γ ⊢[PRAAx] le (absd (i * D_chi * N') (D_chi * D'))
      (i * chi_num * D' + i * (num 4 * D_chi * w_f + two * chi_num * w_f)) :=
    le_trans htri (le_congr (.eqRefl _) (by ipra_ring)
      (Common.add_le_add ht1 (Common.add_le_add ht2 ht3)))
  exact le_trans hsum
    (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (i * chi_num * D') (mul_le_mul_left i hw)))

/-- Last-stage high-seed lower fraction bound `1 / (2 q) ≤ N' / D'`
(`main.tex` lines 9062–9064). -/
theorem high_seed_last_stage_lower {q D_chi chi_num N' D' : PTm n}
    (hDc : Γ ⊢[PRAAx] le one D_chi)
    (hchi : Γ ⊢[PRAAx] le (num 4 * q * chi_num) D_chi)
    (hret : Γ ⊢[PRAAx] le (absd (q * D_chi * N') (D_chi * D')) (q * (two * chi_num) * D')) :
    Γ ⊢[PRAAx] le D' (two * q * N') := by
  have hstep : Γ ⊢[PRAAx] le (D_chi * D') (q * D_chi * N' + q * (two * chi_num) * D') :=
    le_trans (le_absd_r (q * D_chi * N') (D_chi * D')) (add_le_add_left _ hret)
  have h2 : Γ ⊢[PRAAx] le (D_chi * D' + D_chi * D')
      (D_chi * (two * q * N') + D_chi * D') :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two hstep))
      (add_le_add_left (D_chi * (two * q * N')) (mul_le_mul_right D' hchi))
  exact mul_le_cancel_at (Common.pos_of_one_le hDc)
    (le_of_add_le_add_right (c := D_chi * D') h2)

/-- Last-stage high-seed upper fraction bound `N' / D' ≤ 2 / q`
(`main.tex` lines 9062–9064). -/
theorem high_seed_last_stage_upper {q D_chi chi_num N' D' : PTm n}
    (hDc : Γ ⊢[PRAAx] le one D_chi)
    (hchi : Γ ⊢[PRAAx] le (num 4 * q * chi_num) D_chi)
    (hret : Γ ⊢[PRAAx] le (absd (q * D_chi * N') (D_chi * D')) (q * (two * chi_num) * D')) :
    Γ ⊢[PRAAx] le (q * N') (two * D') := by
  have hstep : Γ ⊢[PRAAx] le (q * D_chi * N') (D_chi * D' + q * (two * chi_num) * D') :=
    le_trans (le_absd_l (q * D_chi * N') (D_chi * D')) (add_le_add_left _ hret)
  have h2 : Γ ⊢[PRAAx] le (two * (D_chi * (q * N'))) (two * (D_chi * (two * D'))) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two hstep))
      (le_trans (add_le_add_left (two * D_chi * D') (mul_le_mul_right D' hchi))
        (le_congr (by ipra_ring) (by ipra_ring)
          (mul_le_mul_right (D_chi * D')
            (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 3 + one ≐ num 4)
              (le_add_right (num 3) one)))))
  exact mul_le_cancel_at (Common.pos_of_one_le hDc) (mul_le_cancel (d' := one) h2)

/-! ## Section 3: Low-Digit Scaled Output Integrality, Free Lower-Degree Witness, and Stage Width Growth -/

/-- Integrality of the low-digit multiplier `β_j α^{e - k}` (`main.tex` eqs. (8949)–(8952)):
for `e ≤ k ≤ j`, `(j ∸ k) + e = j ∸ (k ∸ e)`. -/
theorem low_digit_multiplier_exponent {j k e : PTm n}
    (hkj : Γ ⊢[PRAAx] le k j) (hek : Γ ⊢[PRAAx] le e k) :
    Γ ⊢[PRAAx] monus j k + e ≐ monus j (monus k e) := by
  have hsub : Γ ⊢[PRAAx] le (monus k e) j := le_trans (Common.monus_le_self k e) hkj
  have hsum : Γ ⊢[PRAAx] j ≐ (monus j k + e) + monus k e :=
    (eq_add_of_le hkj).eqTrans
      ((congrAdd (eq_add_of_le hek) (.eqRefl (monus j k))).eqTrans (by ipra_ring))
  exact (congrMonus hsum (.eqRefl (monus k e))).eqTrans (add_monus _ _) |>.eqSymm

/-- Every coefficient of degree `< i` in a product of factors of assigned degrees `1` and `i - 1`
contains a lower-degree coefficient from at least one factor (`main.tex` Table line 9114). -/
theorem low_digit_lower_degree_factor_witness {i e₁ e₂ : PTm n}
    (hi : Γ ⊢[PRAAx] le one i)
    (hlt : Γ ⊢[PRAAx] lt (e₁ + e₂) i)
    (he₁ : Γ ⊢[PRAAx] le e₁ one)
    (he₂ : Γ ⊢[PRAAx] le e₂ (monus i one)) :
    Γ ⊢[PRAAx] lt e₁ one ⋎ lt e₂ (monus i one) := by
  refine .orE (lt_or_eq_of_le he₁) (.orI₁ Prf.hyp0) ?_
  let Δ1 : List (Fm PTm n) := (e₁ ≐ one) :: Γ
  refine .orE (lt_or_eq_of_le he₂.wk) (.orI₂ Prf.hyp0) ?_
  let Δ2 : List (Fm PTm n) := (e₂ ≐ monus i one) :: Δ1
  have hsum : Δ2 ⊢[PRAAx] e₁ + e₂ ≐ i :=
    (congrAdd (Prf.hyp1 : Δ2 ⊢[PRAAx] e₁ ≐ one)
      (Prf.hyp0 : Δ2 ⊢[PRAAx] e₂ ≐ monus i one)).eqTrans (eq_add_of_le hi.wk.wk).eqSymm
  exact .botE _ (lt_irrefl i _ (lt_congr hsum (.eqRefl i) hlt.wk.wk))

/-- Reducing `A + q · Y` modulo `q` recovers `A` bijectively when `A < q`
(`main.tex` line 9016). -/
theorem low_digit_residue_recovers_A {A q Y : PTm n} (hA : Γ ⊢[PRAAx] lt A q) :
    Γ ⊢[PRAAx] rem (A + q * Y) q ≐ A := by
  have hq1 : Γ ⊢[PRAAx] le one q :=
    le_trans (le_congr ((add_succ zero zero).eqTrans (congrSucc (add_zero zero)))
      ((add_succ A zero).eqTrans (congrSucc (add_zero A))) (add_le_add_right one (zero_le A))) hA
  exact (div_mod_unique_at (Common.pos_of_one_le hq1) (add_comm A (q * Y)) hA).andE₂

/-- Stage-by-stage log-width growth bound (`main.tex` lines 8990–8993):
if each stage increases width by at most `step_gain`, then `width(k) ≤ width(0) + k · step_gain`. -/
theorem stage_log_width_growth (widthBody : PTm 2) (k x step_gain : PTm n)
    (hstep : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      le (inst2 widthBody (succ (var 0)) (Syn.shift x))
        (inst2 widthBody (var 0) (Syn.shift x) + Syn.shift step_gain))) :
    Γ ⊢[PRAAx] le (inst2 widthBody k x) (inst2 widthBody zero x + k * step_gain) := by
  let P : Fm PTm (n + 1) :=
    le (inst2 widthBody (var 0) (Syn.shift x))
      (inst2 widthBody zero (Syn.shift x) + var 0 * Syn.shift step_gain)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · have hw0 : Syn.subst (Syn.inst zero) (inst2 widthBody zero (Syn.shift x)) = inst2 widthBody zero x := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
      have hwv : Syn.subst (Syn.inst zero) (inst2 widthBody (var 0) (Syn.shift x)) = inst2 widthBody zero x := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
      simp only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, hw0, hwv]
      exact le_congr (.eqRefl _)
        ((congrAdd (.eqRefl _) (zero_mul step_gain)).eqTrans (add_zero _)).eqSymm (le_refl _)
    · have hw0 : Syn.subst (Syn.repl (succ (var 0))) (inst2 widthBody zero (Syn.shift x)) =
          inst2 widthBody zero (Syn.shift x) := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
      have hwv : Syn.subst (Syn.repl (succ (var 0))) (inst2 widthBody (var 0) (Syn.shift x)) =
          inst2 widthBody (succ (var 0)) (Syn.shift x) := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
      simp only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift, hw0, hwv]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (inst2 widthBody (var 0) (Syn.shift x))
          (inst2 widthBody zero (Syn.shift x) + var 0 * Syn.shift step_gain) := Prf.hyp1
      have hs := ((allE_shift hstep).wk.wk).impE hlt
      exact le_trans hs
        (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (Syn.shift step_gain) ih))
  have hw0 : Syn.subst (Syn.inst k) (inst2 widthBody zero (Syn.shift x)) = inst2 widthBody zero x := by
    unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
  have hwv : Syn.subst (Syn.inst k) (inst2 widthBody (var 0) (Syn.shift x)) = inst2 widthBody k x := by
    unfold inst2; rw [Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
  simpa only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, hw0, hwv] using main

end LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerGatesAndRetention
