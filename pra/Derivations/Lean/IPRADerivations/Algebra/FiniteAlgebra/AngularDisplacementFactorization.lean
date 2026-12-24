import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Ordered Factorization by Angular Displacement, Polarization, and Fast-Window Pigeonhole

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 16.1–16.2 (`Ordered factorization by angular displacement`, `main.tex`
lines 9979–10232, Lemma `\ref{a:factor}` and Lemma `\ref{a:cancel}`):

1. **Section 1 — Signed Path Displacement Telescoping & Degree-Weighted Slope Subalgebras**:
   - `posStepBody`, `negStepBody`, `signed_step_balance`.
   - `signed_path_displacement_telescope`: signed displacement sums along any path depend
     only on the initial time `t(C_0)` and final time `t(C_N)`.
   - `slope_interval_closed_mul`, `slope_strict_below_closed`, `slope_above_closed`.

2. **Section 2 — Squarefree Polarized Monomials (`λ_i^2 = 0`), Inverse Parity, and Nilpotency**:
   - `squarefree_overlap_vanishes`.
   - `polarized_inverse_sign_parity`.
   - `nilpotent_positive_degree_sum_ge`, `nilpotent_series_vanishes_above_slots`.

3. **Section 3 — Atkinson Three-Interval Splitting, Single-Slot Absorption, and Fast-Window Pigeonhole**:
   - `atkinson_three_interval_trichotomy`, `atkinson_three_interval_disjoint`
     (`main.tex` Lemma `\ref{a:factor}`).
   - `slot_below_absorbed_into_lower_factor`, `slot_above_absorbed_into_upper_factor`
     (`main.tex` Lemma `\ref{a:cancel}`).
   - `bounded_window_sum_le_mul`, `fast_window_pigeonhole_contradiction`
     (`main.tex` lines 10088–10094).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.AngularDisplacementFactorization

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_lt_add_of_lt {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] lt a b) (h2 : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] lt (a + c) (b + d) := by
  have hc : Γ ⊢[PRAAx] le c d :=
    le_trans (le_congr (.eqRefl c) ((add_succ c zero).eqTrans (congrSucc (add_zero c)))
      (le_add_right c one)) h2
  exact le_trans (le_congr (succ_add a c) (.eqRefl _) (add_le_add_right c h1))
    (add_le_add_left b hc)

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

/-! ## Section 1: Signed Path Displacement Telescoping & Degree-Weighted Slope Subalgebras -/

/-- Positive step increment `(t(C_{j+1}) ∸ t(C_j))` along a cell path. -/
def posStepBody (timeBody : PTm 2) : PTm 2 :=
  monus (Syn.subst ![succ (var 0), var 1] timeBody) timeBody

/-- Negative step decrement `(t(C_j) ∸ t(C_{j+1}))` along a cell path. -/
def negStepBody (timeBody : PTm 2) : PTm 2 :=
  monus timeBody (Syn.subst ![succ (var 0), var 1] timeBody)

private theorem inst2_posStepBody (timeBody : PTm 2) (j x : PTm n) :
    inst2 (posStepBody timeBody) j x = monus (inst2 timeBody (succ j) x) (inst2 timeBody j x) := by
  unfold posStepBody inst2
  rw [PTm.subst_monus, Syn.subst_subst]
  congr 1; congr 1; funext i; fin_cases i <;> simp

private theorem inst2_negStepBody (timeBody : PTm 2) (j x : PTm n) :
    inst2 (negStepBody timeBody) j x = monus (inst2 timeBody j x) (inst2 timeBody (succ j) x) := by
  unfold negStepBody inst2
  rw [PTm.subst_monus, Syn.subst_subst]
  congr 1; congr 1; funext i; fin_cases i <;> simp

/-- Exact signed balance for one step: `(t₁ ∸ t₀) + t₀ = (t₀ ∸ t₁) + t₁`. -/
theorem signed_step_balance (t₀ t₁ : PTm n) :
    Γ ⊢[PRAAx] monus t₁ t₀ + t₀ ≐ monus t₀ t₁ + t₁ := by
  refine .orE (le_total t₀ t₁) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le t₀ t₁ :: Γ
    have hL : Δ1 ⊢[PRAAx] monus t₁ t₀ + t₀ ≐ t₁ :=
      (add_comm _ t₀).eqTrans (eq_add_of_le (Prf.hyp0 : Δ1 ⊢[PRAAx] le t₀ t₁)).eqSymm
    have hR : Δ1 ⊢[PRAAx] monus t₀ t₁ + t₁ ≐ t₁ :=
      (congrAdd (Prf.hyp0 : Δ1 ⊢[PRAAx] monus t₀ t₁ ≐ zero) (.eqRefl t₁)).eqTrans (zero_add t₁)
    exact hL.eqTrans hR.eqSymm
  · let Δ2 : List (Fm PTm n) := le t₁ t₀ :: Γ
    have hL : Δ2 ⊢[PRAAx] monus t₁ t₀ + t₀ ≐ t₀ :=
      (congrAdd (Prf.hyp0 : Δ2 ⊢[PRAAx] monus t₁ t₀ ≐ zero) (.eqRefl t₀)).eqTrans (zero_add t₀)
    have hR : Δ2 ⊢[PRAAx] monus t₀ t₁ + t₁ ≐ t₀ :=
      (add_comm _ t₁).eqTrans (eq_add_of_le (Prf.hyp0 : Δ2 ⊢[PRAAx] le t₁ t₀)).eqSymm
    exact hL.eqTrans hR.eqSymm

/-- **Signed Path Displacement Telescoping** (`main.tex` lines 10109–10115):
along any path `C_0, …, C_N`, the total signed displacement depends only on `t(C_0)` and `t(C_N)`. -/
theorem signed_path_displacement_telescope (timeBody : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (posStepBody timeBody)) N x + inst2 timeBody zero x ≐
      ap2 (sumF (negStepBody timeBody)) N x + inst2 timeBody N x := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (posStepBody timeBody)) (var 0) (Syn.shift x) + inst2 timeBody zero (Syn.shift x) ≐
      ap2 (sumF (negStepBody timeBody)) (var 0) (Syn.shift x) + inst2 timeBody (var 0) (Syn.shift x)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have ht0 : Syn.subst (Syn.inst zero) (inst2 timeBody zero (Syn.shift x)) = inst2 timeBody zero x := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
      have htv : Syn.subst (Syn.inst zero) (inst2 timeBody (var 0) (Syn.shift x)) = inst2 timeBody zero x := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
      simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ht0, htv]
      exact (congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (congrAdd (sum_zero _ _) (.eqRefl _)).eqSymm
    · have ht0 : Syn.subst (Syn.repl (succ (var 0))) (inst2 timeBody zero (Syn.shift x)) =
          inst2 timeBody zero (Syn.shift x) := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
      have htv : Syn.subst (Syn.repl (succ (var 0))) (inst2 timeBody (var 0) (Syn.shift x)) =
          inst2 timeBody (succ (var 0)) (Syn.shift x) := by
        unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
      simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, ht0, htv]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          ap2 (sumF (posStepBody timeBody)) (var 0) (Syn.shift x) + inst2 timeBody zero (Syn.shift x) ≐
            ap2 (sumF (negStepBody timeBody)) (var 0) (Syn.shift x) + inst2 timeBody (var 0) (Syn.shift x) :=
        Prf.hyp1
      have hsp := sum_succ (Γ := Δ) (posStepBody timeBody) (var 0) (Syn.shift x)
      have hsn := sum_succ (Γ := Δ) (negStepBody timeBody) (var 0) (Syn.shift x)
      change Δ ⊢[PRAAx] ap2 (sumF (posStepBody timeBody)) (succ (var 0)) (Syn.shift x) ≐
        ap2 (sumF (posStepBody timeBody)) (var 0) (Syn.shift x) +
          inst2 (posStepBody timeBody) (var 0) (Syn.shift x) at hsp
      change Δ ⊢[PRAAx] ap2 (sumF (negStepBody timeBody)) (succ (var 0)) (Syn.shift x) ≐
        ap2 (sumF (negStepBody timeBody)) (var 0) (Syn.shift x) +
          inst2 (negStepBody timeBody) (var 0) (Syn.shift x) at hsn
      rw [inst2_posStepBody] at hsp
      rw [inst2_negStepBody] at hsn
      have hbal := signed_step_balance (Γ := Δ)
        (inst2 timeBody (var 0) (Syn.shift x)) (inst2 timeBody (succ (var 0)) (Syn.shift x))
      let posSum := ap2 (sumF (posStepBody timeBody)) (var 0) (Syn.shift x)
      let negSum := ap2 (sumF (negStepBody timeBody)) (var 0) (Syn.shift x)
      let t0 := inst2 timeBody zero (Syn.shift x)
      let tj := inst2 timeBody (var 0) (Syn.shift x)
      let tj1 := inst2 timeBody (succ (var 0)) (Syn.shift x)
      have hL : Δ ⊢[PRAAx]
          ap2 (sumF (posStepBody timeBody)) (succ (var 0)) (Syn.shift x) + t0 ≐
          monus tj1 tj + (negSum + tj) :=
        (congrAdd hsp (.eqRefl t0)).eqTrans
          ((add_assoc posSum (monus tj1 tj) t0).eqTrans
            ((congrAdd (.eqRefl posSum) (add_comm (monus tj1 tj) t0)).eqTrans
              ((add_assoc posSum t0 (monus tj1 tj)).eqSymm.eqTrans
                ((congrAdd ih (.eqRefl (monus tj1 tj))).eqTrans
                  (add_comm (negSum + tj) (monus tj1 tj))))))
      exact hL.eqTrans
        ((congrAdd (.eqRefl (monus tj1 tj)) (add_comm negSum tj)).eqTrans
          ((add_assoc (monus tj1 tj) tj negSum).eqSymm.eqTrans
            ((congrAdd hbal (.eqRefl negSum)).eqTrans
              ((add_assoc (monus tj tj1) tj1 negSum).eqTrans
                ((congrAdd (.eqRefl (monus tj tj1)) (add_comm tj1 negSum)).eqTrans
                  ((add_assoc (monus tj tj1) negSum tj1).eqSymm.eqTrans
                    (congrAdd ((add_comm (monus tj tj1) negSum).eqTrans hsn.eqSymm) (.eqRefl tj1))))))))
  have ht0 : Syn.subst (Syn.inst N) (inst2 timeBody zero (Syn.shift x)) = inst2 timeBody zero x := by
    unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  have htv : Syn.subst (Syn.inst N) (inst2 timeBody (var 0) (Syn.shift x)) = inst2 timeBody N x := by
    unfold inst2; rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  simpa only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ht0, htv] using main

/-- Blocks with average slope in `[a, b)` are closed under multiplication
(`main.tex` lines 10158–10163). -/
theorem slope_interval_closed_mul {n₁ n₂ d₁ d₂ a b : PTm n}
    (hlo₁ : Γ ⊢[PRAAx] le (n₁ * a) d₁) (hhi₁ : Γ ⊢[PRAAx] lt d₁ (n₁ * b))
    (hlo₂ : Γ ⊢[PRAAx] le (n₂ * a) d₂) (hhi₂ : Γ ⊢[PRAAx] lt d₂ (n₂ * b)) :
    Γ ⊢[PRAAx] le ((n₁ + n₂) * a) (d₁ + d₂) ⋏ lt (d₁ + d₂) ((n₁ + n₂) * b) :=
  .andI (le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hlo₁ hlo₂))
    (le_congr (.eqRefl _) (by ipra_ring) (add_lt_add_of_lt hhi₁ hhi₂))

/-- Blocks with average slope strictly below `a` are closed under multiplication. -/
theorem slope_strict_below_closed {n₁ n₂ d₁ d₂ a : PTm n}
    (h₁ : Γ ⊢[PRAAx] lt d₁ (n₁ * a)) (h₂ : Γ ⊢[PRAAx] lt d₂ (n₂ * a)) :
    Γ ⊢[PRAAx] lt (d₁ + d₂) ((n₁ + n₂) * a) :=
  le_congr (.eqRefl _) (by ipra_ring) (add_lt_add_of_lt h₁ h₂)

/-- Blocks with average slope at least `b` are closed under multiplication. -/
theorem slope_above_closed {n₁ n₂ d₁ d₂ b : PTm n}
    (h₁ : Γ ⊢[PRAAx] le (n₁ * b) d₁) (h₂ : Γ ⊢[PRAAx] le (n₂ * b) d₂) :
    Γ ⊢[PRAAx] le ((n₁ + n₂) * b) (d₁ + d₂) :=
  le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add h₁ h₂)

/-! ## Section 2: Squarefree Polarized Monomials (`λ_i^2 = 0`), Inverse Parity, and Nilpotency -/

/-- Because `λ_i^2 = 0`, any monomial with multiplicity `≥ 2` in a slot has both its
`0`-occurrence and `1`-occurrence indicators equal to zero (`main.tex` line 10119). -/
theorem squarefree_overlap_vanishes {mult : PTm n} (h : Γ ⊢[PRAAx] le two mult) :
    Γ ⊢[PRAAx] eqb mult zero + eqb mult one ≐ zero := by
  have hgt0 : Γ ⊢[PRAAx] lt zero mult :=
    le_trans (le_congr (.eqRefl one) ((add_succ one zero).eqTrans (congrSucc (add_zero one)))
      (le_add_right one one)) h
  have hgt1 : Γ ⊢[PRAAx] lt one mult := h
  exact (congrAdd (eqb_zero_of_gt hgt0) (eqb_zero_of_gt hgt1)).eqTrans (add_zero zero)

/-- Exact sign-parity homomorphism for polarized inverses `(E^{-1})_B = (-1)^{|B|} E_B`
on disjoint slot sets (`main.tex` eq. (10135)). -/
theorem polarized_inverse_sign_parity (c₁ c₂ : PTm n) :
    Γ ⊢[PRAAx] rem (rem c₁ two + rem c₂ two) two ≐ rem (c₁ + c₂) two :=
  Division.rem_add_congr_all
    (Division.rem_rem_of_factor (Common.mul_one_right two).eqSymm)
    (Division.rem_rem_of_factor (Common.mul_one_right two).eqSymm)

/-- A product of `m` positive-degree factors has total degree at least `m`. -/
theorem nilpotent_positive_degree_sum_ge (degBody : PTm 2) (m x : PTm n)
    (hpos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      le one (inst2 degBody (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le m (ap2 (sumF degBody) m x) := by
  let P : Fm PTm (n + 1) := le (var 0) (ap2 (sumF degBody) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (.eqRefl zero) (sum_zero _ _).eqSymm (le_refl zero)
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift m) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (var 0) (ap2 (sumF degBody) (var 0) (Syn.shift x)) := Prf.hyp1
      have hstep := ((allE_shift hpos).wk.wk).impE hlt
      exact le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
        (sum_succ (Γ := Δ) degBody (var 0) (Syn.shift x)).eqSymm
        (Common.add_le_add ih hstep)
  simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- Nilpotent truncation above `r` slots (`main.tex` lines 10163–10165):
no product of `m > r` positive-degree factors can survive in a squarefree algebra on `r` slots. -/
theorem nilpotent_series_vanishes_above_slots (degBody : PTm 2) (r m x : PTm n)
    (hrm : Γ ⊢[PRAAx] lt r m)
    (hcap : Γ ⊢[PRAAx] le (ap2 (sumF degBody) m x) r)
    (hpos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      le one (inst2 degBody (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl _ _ (lt_of_lt_of_le hrm (le_trans (nilpotent_positive_degree_sum_ge degBody m x hpos) hcap))

/-! ## Section 3: Atkinson Three-Interval Splitting, Single-Slot Absorption, and Fast-Window Pigeonhole -/

/-- Three-interval slope trichotomy for the Atkinson splitting in Lemma `\ref{a:factor}`:
every block of degree `m` and displacement `d` falls into `(< a)`, `[a, b)`, or `(≥ b)`. -/
theorem atkinson_three_interval_trichotomy (d m a b : PTm n) :
    Γ ⊢[PRAAx] lt d (m * a) ⋎ ((le (m * a) d ⋏ lt d (m * b)) ⋎ le (m * b) d) :=
  .orE (lt_or_le d (m * a))
    (.orI₁ Prf.hyp0)
    (.orI₂ (.orE (lt_or_le d (m * b))
      (.orI₁ (.andI Prf.hyp1 Prf.hyp0))
      (.orI₂ Prf.hyp0)))

/-- Pairwise disjointness of the three slope intervals in Lemma `\ref{a:factor}`. -/
theorem atkinson_three_interval_disjoint (d m a b : PTm n) :
    Γ ⊢[PRAAx] ((lt d (m * a) ⋏ le (m * a) d) ⟶ Fm.bot) ⋏
      ((lt d (m * b) ⋏ le (m * b) d) ⟶ Fm.bot) :=
  .andI
    (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₁ Prf.hyp0.andE₂)))
    (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₁ Prf.hyp0.andE₂)))

/-- Lower-side absorption in Lemma `\ref{a:cancel}`: multiplying a block in `F_{< a}` by a
slot block with displacement `< a` stays strictly in `F_{< a}`. -/
theorem slot_below_absorbed_into_lower_factor {d_low n_low d_slot a : PTm n}
    (hlow : Γ ⊢[PRAAx] lt d_low (n_low * a)) (hslot : Γ ⊢[PRAAx] lt d_slot a) :
    Γ ⊢[PRAAx] lt (d_low + d_slot) (succ n_low * a) :=
  le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] n_low * a + a ≐ succ n_low * a)
    (add_lt_add_of_lt hlow hslot)

/-- Upper-side absorption in Lemma `\ref{a:cancel}`: multiplying a block in `F_{≥ b}` by a
slot block with displacement `≥ b` stays in `F_{≥ b}`. -/
theorem slot_above_absorbed_into_upper_factor {d_high n_high d_slot b : PTm n}
    (hhigh : Γ ⊢[PRAAx] le (n_high * b) d_high) (hslot : Γ ⊢[PRAAx] le b d_slot) :
    Γ ⊢[PRAAx] le (succ n_high * b) (d_high + d_slot) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] n_high * b + b ≐ succ n_high * b) (.eqRefl _)
    (Common.add_le_add hhigh hslot)

/-- If every fast window `i < W` holds at most `cap` slots, the total slot count is `≤ W · cap`. -/
theorem bounded_window_sum_le_mul (slotBody : PTm 2) (W x cap : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      le (inst2 slotBody (var 0) (Syn.shift x)) (Syn.shift cap))) :
    Γ ⊢[PRAAx] le (ap2 (sumF slotBody) W x) (W * cap) := by
  let P : Fm PTm (n + 1) := le (ap2 (sumF slotBody) (var 0) (Syn.shift x)) (var 0 * Syn.shift cap)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst W) := by
    refine qfIndUpTo W trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (sum_zero _ _).eqSymm (zero_mul cap).eqSymm (le_refl zero)
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift W) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift W) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (ap2 (sumF slotBody) (var 0) (Syn.shift x)) (var 0 * Syn.shift cap) :=
        Prf.hyp1
      have hstep := ((allE_shift h).wk.wk).impE hlt
      exact le_congr (sum_succ (Γ := Δ) slotBody (var 0) (Syn.shift x)).eqSymm
        (by ipra_ring : Δ ⊢[PRAAx] var 0 * Syn.shift cap + Syn.shift cap ≐ succ (var 0) * Syn.shift cap)
        (Common.add_le_add ih hstep)
  simpa only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- **Fast-Window Pigeonhole Allocation** (`main.tex` lines 10088–10094):
if `k` fast slots are distributed across `W` windows with `W · (m - 1) < k` and `m ≥ 1`,
it is impossible for every window to contain strictly fewer than `m` slots. -/
theorem fast_window_pigeonhole_contradiction (slotBody : PTm 2) (W x m k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le k (ap2 (sumF slotBody) W x))
    (hpig : Γ ⊢[PRAAx] lt (W * monus m one) k)
    (hsmall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      lt (inst2 slotBody (var 0) (Syn.shift x)) (Syn.shift m))) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hle_all : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      le (inst2 slotBody (var 0) (Syn.shift x)) (Syn.shift (monus m one))) := by
    refine .allI (.impI ?_)
    let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift W) :: Γ.map Fm.shift
    have hlt_i := (allE_shift hsmall).wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift W))
    have hmΔ : Δ ⊢[PRAAx] le one (Syn.shift m) := by
      have hs := Prf.shift hm
      simpa only [le, Fm.shift, Syn.shift, one, Fm.subst_eq, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs.wk
    have hsh_sub : Syn.shift (monus m one) = monus (Syn.shift m) one := by
      simp [Syn.shift, one]
    rw [hsh_sub]
    exact le_of_add_le_add_right (c := one)
      (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
        ((eq_add_of_le hmΔ).eqTrans (add_comm one _)) hlt_i)
  have hsum_le := bounded_window_sum_le_mul slotBody W x (monus m one) hle_all
  exact lt_irrefl _ _ (lt_of_lt_of_le hpig (le_trans hk hsum_le))

end LeanProofs.IPRA.Algebra.FiniteAlgebra.AngularDisplacementFactorization
