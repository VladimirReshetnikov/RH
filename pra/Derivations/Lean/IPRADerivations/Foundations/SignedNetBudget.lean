import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Foundations.SignedFloor
import IPRADerivations.Foundations.SignedPriceAccounting
import IPRADerivations.Foundations.SignedSumLemmas

/-!
# Signed Net Determinant Budgets, Enclosure Slack Tests, Interval Sums, and Defect Allowance

General embedded iPRA (`Prf PRAAx`) budget and enclosure calculus outside `GRH/`
(zero `GRH` imports, arbitrary variable arity `n`), lifting the arity-1 net-budget
definitions of `GRH/Completion` and formalizing the four open accounting items of
`sections/rh_global.tex` (lines 366–416) and `sections/rh_order.tex` (line 183):

1. **Arbitrary-Arity `perCopy`, `originalNet`, `archMaximum`, and Enclosure Slack Test
   (`sections/rh_global.tex` lines 368–381)**:
   - Lifts `perCopy`, `originalNet`, `archMaximum`, `original_net_iff_maximum`, and
     `original_net_mono` to arbitrary arity `n` (definitionally equal to the `n = 1`
     `GRH/Completion` definitions).
   - Proves monotonicity and ceiling-loss bounds for `zfloor`, `zceil`, and the enclosure
     maximum `archMaximumT E F D P r v ℓ U T_hat W_hat` given `W ≤ W_hat` and `T_hat ≤ T_*`
     (including lower jet / upper level-log enclosures `periodCredit_enclosure_le`), together
     with sufficient positive-gap termination (`enclosure_slack_refinement_terminates`).

2. **Signed-Coefficient Interval Sum Overestimate & Pair Normalization
   (`sections/rh_global.tex` line 366)**:
   - For signed row body `R : ZB` and weight interval bodies `[l_p, u_p]` enclosing `w_p`,
     proves `∑_{p<N} R_p w_p ≤ ∑_{p<N} (R_{p,norm}⁺ u_p - R_{p,norm}⁻ l_p) ≤ ∑_{p<N} (R_p⁺ u_p - R_p⁻ l_p)`
     and bounds the overestimate by `∑_{p<N} |R_p| (u_p - l_p) ≤ ∑_{p<N} (R_p⁺ + R_p⁻)(u_p - l_p)`.

3. **Change 2 Acceptance Test — Half-Unit Separation of Unsplit vs Split Budgets
   (`sections/rh_order.tex` line 183)**:
   - Proves general `net_of_split`, characterizes the 1-unit gap between `archMaximum` and
     the split ceiling/floor threshold via `SignedFloor.zfloor_sub_split_gap`, and proves
     the formal half-unit separation `half_unit_unsplit_accepts_split_rejects`: at
     `F = 2, arch = 1, W = -1, T_* = 1`, `originalNet` holds while *every* choice of
     signed integer witnesses `(A, B, G)` for `net_of_split` is refuted in `Prf PRAAx`.

4. **Optimal Filtered Row Reading & Exact Cleared Defect Budget
   (`sections/rh_global.tex` lines 386–416, eqs. `lm:eq:best` and `lm:eq:defectbudget`)**:
   - Lifts `valuationFee` and `stackFee` to arbitrary arity `n`, proves
     `R_p* = R_p^val + 2 H S δ_p` (`optimal_row_eq_valuation_plus_defect`,
     `stack_fee_eq_valuation_plus_defect`), sums weighted defects across `p < N`, and
     establishes the exact equivalence `defect_budget_iff_originalNet` and falsification test
     `defect_lower_bound_falsifies_schedule`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Foundations.SignedNetBudget

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zrem zceil zfloor_bounds le_zfloor
  zfloor_unique zceil_bounds zfloor_sub_split_gap zfloor_sub_split_gap_one)
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt zle_or_zlt zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Floor/Ceil Difference Bounds, Arbitrary-Arity `archMaximum`, and Enclosure Slack Test -/

/-- `zfloor` respects signed integer equality `ZT.eq`. -/
theorem zfloor_congr {a b : ZT n} (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hab : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] ZT.eq (zfloor a D) (zfloor b D) := by
  have hb := zfloor_bounds a D hD
  have e := ZT.toZ_eq hab
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * zfloor a D) b :=
    zle_congr (ZT.derive rfl) hab hb.andE₁
  have hhi : Γ ⊢[PRAAx] zle (b + ZT.ofNat one) (ZT.ofNat D * (zfloor a D + ZT.ofNat one)) := by
    refine zle_of_comb (zsl hb.andE₂) ?_ (nn_zsl hb.andE₂)
    rw [zsl_def]
    simp only [ZT.toZ_add]
    linear_combination e
  exact zfloor_unique (zfloor a D) b D hD hlo hhi

/-- Monotonicity of `zfloor`: `a ≤ b → ⌊a / D⌋ ≤ ⌊b / D⌋` for `1 ≤ D`. -/
theorem zfloor_mono {a b : ZT n} (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hab : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (zfloor a D) (zfloor b D) := by
  have hlo := (zfloor_bounds a D hD).andE₁
  refine le_zfloor (zfloor a D) b D hD ?_
  ipra_zle zsl hlo + zsl hab

/-- Monotonicity of `zceil`: `a ≤ b → ⌈a / D⌉ ≤ ⌈b / D⌉` for `1 ≤ D`. -/
theorem zceil_mono {a b : ZT n} (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hab : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (zceil a D) (zceil b D) := by
  have hneg : Γ ⊢[PRAAx] zle (-b) (-a) := by ipra_zle zsl hab
  have hfl := zfloor_mono D hD hneg
  unfold zceil
  ipra_zle zsl hfl

/-- Exact floor-difference ceiling bound: for all `a, b : ZT n` and `1 ≤ D`,
`⌊b / D⌋ - ⌊a / D⌋ ≤ ⌈(b - a) / D⌉` (derived directly from `zfloor_sub_split_gap`). -/
theorem zfloor_sub_le_zceil_diff (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (zfloor b D - zfloor a D) (zceil (b - a) D) := by
  have hgap := (zfloor_sub_split_gap b (b - a) D hD).andE₁
  have hcancel : Γ ⊢[PRAAx] ZT.eq (b - (b - a)) a :=
    ZT.derive (by simp only [ZT.toZ_sub]; ring)
  have hflEq := ZT.toZ_eq (zfloor_congr D hD hcancel)
  refine zle_of_comb (zsl hgap) ?_ (nn_zsl hgap)
  rw [zsl_def]
  simp only [ZT.toZ_sub] at hflEq ⊢
  linear_combination - hflEq

/-- Per-copy room allowance `2 r ℓ + v (2 ℓ + 7 U)` (`L_room`), definitionally equal at `n = 1`
to `TerminalDeterminantProduct.perCopy`. -/
def perCopy (r v ℓ U : PTm n) : PTm n :=
  two * (r * ℓ) + v * (two * ℓ + num 7 * U)

/-- Period credit `T_* = m c H - E a c p`. -/
def periodCredit (E m c H a p : PTm n) : ZT n :=
  ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p)

/-- Net determinant inequality with general signed period credit `T : ZT n`:
`E (P F (arch - perCopy r v ℓ U) + D W) ≤ D P r T`. -/
def originalNetT (E F D P r v ℓ U : PTm n) (T arch W : ZT n) : Fm PTm n :=
  zle (ZT.ofNat E * (ZT.ofNat (P * F) * (arch - ZT.ofNat (perCopy r v ℓ U)) + ZT.ofNat D * W))
    (ZT.ofNat (D * P * r) * T)

/-- Arbitrary-arity `originalNet`, definitionally equal at `n = 1` to
`TerminalDeterminantProduct.originalNet`. -/
def originalNet (E F D m c H a p P r v ℓ U : PTm n) (arch W : ZT n) : Fm PTm n :=
  zle (ZT.ofNat E * (ZT.ofNat (P * F) * (arch - ZT.ofNat (perCopy r v ℓ U)) + ZT.ofNat D * W))
    (ZT.ofNat (D * P * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p)))

/-- Maximum integer archimedean numerator allowed by signed residual `W` and period credit `T`
(`sections/rh_global.tex` eq. `lm:eq:maximum`, line 371):
`perCopy r v ℓ U + ⌊(D P r T - E D W) / (E P F)⌋`. -/
def archMaximumT (E F D P r v ℓ U : PTm n) (T W : ZT n) : ZT n :=
  ZT.ofNat (perCopy r v ℓ U) +
    zfloor (ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W) (E * P * F)

/-- Arbitrary-arity `archMaximum`, definitionally equal at `n = 1` to
`TerminalDeterminantProduct.archMaximum`. -/
def archMaximum (E F D m c H a p P r v ℓ U : PTm n) (W : ZT n) : ZT n :=
  let T := ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p)
  ZT.ofNat (perCopy r v ℓ U) +
    zfloor (ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W) (E * P * F)

/-- Equivalence `originalNetT ↔ arch ≤ archMaximumT` for `1 ≤ E, 1 ≤ P, 1 ≤ F`. -/
theorem original_netT_iff_maximum (E F D P r v ℓ U : PTm n) (T arch W : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] Fm.iff (originalNetT E F D P r v ℓ U T arch W)
      (zle arch (archMaximumT E F D P r v ℓ U T W)) := by
  let X := ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hP) hF
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ₁ := originalNetT E F D P r v ℓ U T arch W :: Γ
    have pos₁ : Δ₁ ⊢[PRAAx] le one (E * P * F) := pos.wk
    have net : Δ₁ ⊢[PRAAx]
        zle (ZT.ofNat E * (ZT.ofNat (P * F) * (arch - ZT.ofNat (perCopy r v ℓ U)) + ZT.ofNat D * W))
          (ZT.ofNat (D * P * r) * T) := Prf.hyp0
    have upper := le_zfloor (arch - ZT.ofNat (perCopy r v ℓ U)) X (E * P * F) pos₁
      (by dsimp only [X]; ipra_zle zsl net)
    unfold archMaximumT
    dsimp only [X] at upper
    ipra_zle zsl upper
  · let Δ₂ := zle arch (archMaximumT E F D P r v ℓ U T W) :: Γ
    have pos₂ : Δ₂ ⊢[PRAAx] le one (E * P * F) := pos.wk
    have cap : Δ₂ ⊢[PRAAx]
        zle arch (ZT.ofNat (perCopy r v ℓ U) + zfloor X (E * P * F)) := Prf.hyp0
    have lower := (zfloor_bounds X (E * P * F) pos₂).andE₁
    unfold originalNetT
    dsimp only [X] at cap lower
    ipra_zle 𝔞 (E * P * F) * zsl cap + zsl lower

/-- Arbitrary-arity equivalence `originalNet ↔ arch ≤ archMaximum` (`1 ≤ E, 1 ≤ P, 1 ≤ F`). -/
theorem original_net_iff_maximum (E F D m c H a p P r v ℓ U : PTm n) (arch W : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] Fm.iff (originalNet E F D m c H a p P r v ℓ U arch W)
      (zle arch (archMaximum E F D m c H a p P r v ℓ U W)) :=
  original_netT_iff_maximum E F D P r v ℓ U (periodCredit E m c H a p) arch W hE hP hF

/-- Monotonicity of `originalNetT` in both `W ≤ W'` (upper residual enclosure) and `T' ≤ T`
(lower period enclosure). -/
theorem original_netT_mono (E F D P r v ℓ U : PTm n) (T T' arch W W' : ZT n)
    (hT : Γ ⊢[PRAAx] zle T' T) (hW : Γ ⊢[PRAAx] zle W W')
    (net : Γ ⊢[PRAAx] originalNetT E F D P r v ℓ U T' arch W') :
    Γ ⊢[PRAAx] originalNetT E F D P r v ℓ U T arch W := by
  unfold originalNetT at net ⊢
  ipra_zle 𝔞 (E * D) * zsl hW + zsl net + 𝔞 (D * P * r) * zsl hT

/-- Arbitrary-arity monotonicity of `originalNet` in the weighted residual `W ≤ W'`. -/
theorem original_net_mono (E F D m c H a p P r v ℓ U : PTm n) (arch W W' : ZT n)
    (hW : Γ ⊢[PRAAx] zle W W')
    (net : Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W') :
    Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W :=
  original_netT_mono E F D P r v ℓ U (periodCredit E m c H a p) (periodCredit E m c H a p)
    arch W W' (by ipra_zle 0) hW net

/-- **Period Enclosure Rule (`sections/rh_global.tex` line 366)**:
A lower enclosure `J_lo ≤ H` for the jet and an upper enclosure `p ≤ l_hi` for the level
logarithm produce a valid lower enclosure `m c J_lo - E a c l_hi ≤ periodCredit E m c H a p`. -/
theorem periodCredit_enclosure_le (E m c H a p : PTm n) (J_lo l_hi : ZT n)
    (hJ : Γ ⊢[PRAAx] zle J_lo (ZT.ofNat H))
    (hl : Γ ⊢[PRAAx] zle (ZT.ofNat p) l_hi) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (m * c) * J_lo - ZT.ofNat (E * a * c) * l_hi)
      (periodCredit E m c H a p) := by
  unfold periodCredit
  ipra_zle 𝔞 (m * c) * zsl hJ + 𝔞 (E * a * c) * zsl hl

/-- **Enclosure Maximum Monotonicity & Loss Bound (`sections/rh_global.tex` lines 369–374)**:
For `1 ≤ E, 1 ≤ P, 1 ≤ F`, an upper enclosure `W ≤ W_hat`, and a lower enclosure `T_hat ≤ T`:
1. `archMaximumT ... T_hat W_hat ≤ archMaximumT ... T W`;
2. the outward floor drop is bounded by
   `⌈(D P r (T - T_hat) + E D (W_hat - W)) / (E P F)⌉`. -/
theorem archMaximumT_enclosure_bounds (E F D P r v ℓ U : PTm n) (T T_hat W W_hat : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (hT : Γ ⊢[PRAAx] zle T_hat T) (hW : Γ ⊢[PRAAx] zle W W_hat) :
    Γ ⊢[PRAAx]
      zle (archMaximumT E F D P r v ℓ U T_hat W_hat) (archMaximumT E F D P r v ℓ U T W) ⋏
      zle (archMaximumT E F D P r v ℓ U T W - archMaximumT E F D P r v ℓ U T_hat W_hat)
        (zceil (ZT.ofNat (D * P * r) * (T - T_hat) + ZT.ofNat (E * D) * (W_hat - W)) (E * P * F)) := by
  let X_hat := ZT.ofNat (D * P * r) * T_hat - ZT.ofNat (E * D) * W_hat
  let X := ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hP) hF
  have hXle : Γ ⊢[PRAAx] zle X_hat X := by
    dsimp only [X_hat, X]
    ipra_zle 𝔞 (D * P * r) * zsl hT + 𝔞 (E * D) * zsl hW
  have hMono := zfloor_mono (E * P * F) pos hXle
  have hDiff := zfloor_sub_le_zceil_diff X_hat X (E * P * F) pos
  have hDiffArg : Γ ⊢[PRAAx]
      zle (X - X_hat) (ZT.ofNat (D * P * r) * (T - T_hat) + ZT.ofNat (E * D) * (W_hat - W)) := by
    dsimp only [X, X_hat]
    ipra_zle 0
  have hCeilMono := zceil_mono (E * P * F) pos hDiffArg
  refine .andI ?_ ?_
  · unfold archMaximumT
    dsimp only [X_hat, X] at hMono
    ipra_zle zsl hMono
  · unfold archMaximumT
    dsimp only [X_hat, X] at hDiff
    ipra_zle zsl hDiff + zsl hCeilMono

/-- **Enclosure Slack Test Soundness (`sections/rh_global.tex` eq. `lm:eq:maximum`, lines 370–374)**:
Passing `arch ≤ archMaximumT E F D P r v ℓ U T_hat W_hat` on any valid upper residual
enclosure `W ≤ W_hat` and lower period enclosure `T_hat ≤ periodCredit E m c H a p` implies
`originalNet E F D m c H a p P r v ℓ U arch W`. -/
theorem original_net_of_enclosure_maximum (E F D m c H a p P r v ℓ U : PTm n)
    (T_hat arch W W_hat : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (hT : Γ ⊢[PRAAx] zle T_hat (periodCredit E m c H a p))
    (hW : Γ ⊢[PRAAx] zle W W_hat)
    (hCap : Γ ⊢[PRAAx] zle arch (archMaximumT E F D P r v ℓ U T_hat W_hat)) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W := by
  have hNetHat := (original_netT_iff_maximum E F D P r v ℓ U T_hat arch W_hat hE hP hF).andE₂.impE hCap
  exact original_netT_mono E F D P r v ℓ U (periodCredit E m c H a p) T_hat arch W W_hat hT hW hNetHat

/-- **Positive-Gap Enclosure Termination (`sections/rh_global.tex` line 374)**:
If the exact budget clears `arch` with margin `Δ : ZT n` (`E (P F (arch - perCopy) + D W) + Δ ≤ D P r T`)
and the combined weighted enclosure width is refined below `Δ`
(`D P r (T - T_hat) + E D (W_hat - W) ≤ Δ`), then the enclosure slack test
`arch ≤ archMaximumT E F D P r v ℓ U T_hat W_hat` succeeds. -/
theorem enclosure_slack_refinement_terminates (E F D P r v ℓ U : PTm n)
    (T T_hat arch W W_hat Δ : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (hGap : Γ ⊢[PRAAx]
      zle (ZT.ofNat E * (ZT.ofNat (P * F) * (arch - ZT.ofNat (perCopy r v ℓ U)) + ZT.ofNat D * W) + Δ)
        (ZT.ofNat (D * P * r) * T))
    (hRefined : Γ ⊢[PRAAx]
      zle (ZT.ofNat (D * P * r) * (T - T_hat) + ZT.ofNat (E * D) * (W_hat - W)) Δ) :
    Γ ⊢[PRAAx] zle arch (archMaximumT E F D P r v ℓ U T_hat W_hat) := by
  have hNetHat : Γ ⊢[PRAAx] originalNetT E F D P r v ℓ U T_hat arch W_hat := by
    unfold originalNetT
    ipra_zle zsl hGap + zsl hRefined
  exact (original_netT_iff_maximum E F D P r v ℓ U T_hat arch W_hat hE hP hF).andE₁.impE hNetHat

/-! ## Section 2: Signed-Coefficient Interval Sum Overestimate & Pair Normalization -/

/-- Normalized signed pair `⟨a⁺ ∸ a⁻, a⁻ ∸ a⁺⟩` with disjoint parts (eliminating artificial
common parts before interval bounding, `sections/rh_global.tex` line 366). -/
def znorm (a : ZT n) : ZT n :=
  ⟨monus a.pos a.neg, monus a.neg a.pos⟩

/-- `znorm a` represents the exact same integer value as `a`. -/
theorem znorm_eq (a : ZT n) : Γ ⊢[PRAAx] ZT.eq (znorm a) a := by
  refine .orE (le_total a.pos a.neg) ?_ ?_
  · have h1 : (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.pos a.neg ≐ zero := Prf.hyp0
    have h2 : (le a.pos a.neg :: Γ) ⊢[PRAAx] a.neg ≐ a.pos + monus a.neg a.pos := eq_add_of_le Prf.hyp0
    change (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.pos a.neg + a.neg ≐ a.pos + monus a.neg a.pos
    exact (congrAdd h1 (.eqRefl a.neg)).eqTrans ((zero_add a.neg).eqTrans h2)
  · have h1 : (le a.neg a.pos :: Γ) ⊢[PRAAx] monus a.neg a.pos ≐ zero := Prf.hyp0
    have h2 : (le a.neg a.pos :: Γ) ⊢[PRAAx] a.pos ≐ a.neg + monus a.pos a.neg := eq_add_of_le Prf.hyp0
    change (le a.neg a.pos :: Γ) ⊢[PRAAx] monus a.pos a.neg + a.neg ≐ a.pos + monus a.neg a.pos
    refine (add_comm _ _).eqTrans ?_
    exact h2.eqSymm.eqTrans ((add_zero a.pos).eqSymm.eqTrans (congrAdd (.eqRefl a.pos) h1.eqSymm))

/-- The sum of the normalized parts of `a` is literally `zabs a = |a|`, which never exceeds
the unnormalized sum `a.pos + a.neg`. -/
theorem znorm_parts_le_raw (a : ZT n) :
    (znorm a).pos + (znorm a).neg = zabs a ∧
      (Γ ⊢[PRAAx] le ((znorm a).pos + (znorm a).neg) (a.pos + a.neg)) := by
  refine ⟨rfl, ?_⟩
  refine .orE (le_total a.pos a.neg) ?_ ?_
  · have h1 : (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.pos a.neg ≐ zero := Prf.hyp0
    have h2 : (le a.pos a.neg :: Γ) ⊢[PRAAx] a.neg ≐ a.pos + monus a.neg a.pos := eq_add_of_le Prf.hyp0
    have hle : (le a.pos a.neg :: Γ) ⊢[PRAAx] le (monus a.neg a.pos) (a.pos + a.neg) := by
      have e : (le a.pos a.neg :: Γ) ⊢[PRAAx]
          monus a.neg a.pos + (a.pos + a.pos) ≐ a.pos + a.neg := by
        ipra_lc - natEq h2
      exact le_of_eq_add (d := a.pos + a.pos) e.eqSymm
    exact le_congr ((congrAdd h1 (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _) hle
  · have h1 : (le a.neg a.pos :: Γ) ⊢[PRAAx] monus a.neg a.pos ≐ zero := Prf.hyp0
    have h2 : (le a.neg a.pos :: Γ) ⊢[PRAAx] a.pos ≐ a.neg + monus a.pos a.neg := eq_add_of_le Prf.hyp0
    have hle : (le a.neg a.pos :: Γ) ⊢[PRAAx] le (monus a.pos a.neg) (a.pos + a.neg) := by
      have e : (le a.neg a.pos :: Γ) ⊢[PRAAx]
          monus a.pos a.neg + (a.neg + a.neg) ≐ a.pos + a.neg := by
        ipra_lc - natEq h2
      exact le_of_eq_add (d := a.neg + a.neg) e.eqSymm
    exact le_congr ((congrAdd (.eqRefl _) h1).eqTrans (add_zero _)).eqSymm (.eqRefl _) hle

/-- Normalized signed body eliminating artificial common parts at each index `(i, x)`. -/
def normZB (R : ZB) : ZB :=
  ⟨monus R.pos R.neg, monus R.neg R.pos⟩

theorem normZB_val (R : ZB) (i x : PTm n) :
    (normZB R).val i x = znorm (R.val i x) := by
  change (⟨inst2 (monus R.pos R.neg) i x, inst2 (monus R.neg R.pos) i x⟩ : ZT n) = _
  simp only [znorm, ZB.val, inst2, PTm.subst_monus]

/-- Product signed body over `pairT x y` evaluating at `i` to `(A.val i x) * (B.val i y)`. -/
def exactWeightedZB (A B : ZB) : ZB :=
  ⟨fstB A.pos * sndB B.pos + fstB A.neg * sndB B.neg,
    fstB A.pos * sndB B.neg + fstB A.neg * sndB B.pos⟩

/-- Outward interval upper body over `pairT x y` evaluating at `i` to
`A_i⁺ · u_i - A_i⁻ · l_i` (`sections/rh_global.tex` line 366). -/
def rawIntervalUpperZB (A l u : ZB) : ZB :=
  ⟨fstB A.pos * sndB u.pos + fstB A.neg * sndB l.neg,
    fstB A.pos * sndB u.neg + fstB A.neg * sndB l.pos⟩

/-- Normalized outward interval upper body evaluating at `i` to
`A_{i,norm}⁺ · u_i - A_{i,norm}⁻ · l_i`. -/
def normIntervalUpperZB (A l u : ZB) : ZB :=
  rawIntervalUpperZB (normZB A) l u

/-- Raw overestimate body evaluating at `i` to `(A_i⁺ + A_i⁻) · (u_i - l_i)`. -/
def rawOverestimateZB (A l u : ZB) : ZB :=
  ⟨(fstB A.pos + fstB A.neg) * (sndB u.pos + sndB l.neg),
    (fstB A.pos + fstB A.neg) * (sndB u.neg + sndB l.pos)⟩

/-- Normalized overestimate body evaluating at `i` to `|A_i| · (u_i - l_i)`. -/
def normOverestimateZB (A l u : ZB) : ZB :=
  rawOverestimateZB (normZB A) l u

private theorem inst2_add (A B : PTm 2) (i z : PTm n) :
    inst2 (A + B) i z = inst2 A i z + inst2 B i z := by
  simp only [inst2, PTm.subst_add]

private theorem inst2_mul (A B : PTm 2) (i z : PTm n) :
    inst2 (A * B) i z = inst2 A i z * inst2 B i z := by
  simp only [inst2, PTm.subst_mul]

private theorem exactWeightedZB_toZ (A B : ZB) (i x y : PTm n) :
    ZT.toZ Γ ((exactWeightedZB A B).val i (pairT x y)) =
      ZT.toZ Γ (A.val i x * B.val i y) := by
  have epA : inst2 (fstB A.pos) i (pairT x y) = inst2 A.pos i (fstT (pairT x y)) := inst2_fstB _ _ _
  have enA : inst2 (fstB A.neg) i (pairT x y) = inst2 A.neg i (fstT (pairT x y)) := inst2_fstB _ _ _
  have epB : inst2 (sndB B.pos) i (pairT x y) = inst2 B.pos i (sndT (pairT x y)) := inst2_sndB _ _ _
  have enB : inst2 (sndB B.neg) i (pairT x y) = inst2 B.neg i (sndT (pairT x y)) := inst2_sndB _ _ _
  have hpA := natEq (congrInst2 A.pos (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hnA := natEq (congrInst2 A.neg (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hpB := natEq (congrInst2 B.pos (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hnB := natEq (congrInst2 B.neg (.eqRefl i) (snd_pair (Γ := Γ) x y))
  rw [ZT.toZ_mul]
  dsimp only [exactWeightedZB, ZB.val, ZT.toZ]
  simp only [inst2_add, inst2_mul, epA, enA, epB, enB, Q.mk_add, Q.mk_mul, map_add, map_mul,
    hpA, hnA, hpB, hnB]
  ring

private theorem rawIntervalUpperZB_toZ (A l u : ZB) (i x y : PTm n) :
    ZT.toZ Γ ((rawIntervalUpperZB A l u).val i (pairT x y)) =
      ZT.toZ Γ (ZT.ofNat (inst2 A.pos i x) * u.val i y -
        ZT.ofNat (inst2 A.neg i x) * l.val i y) := by
  have epA : inst2 (fstB A.pos) i (pairT x y) = inst2 A.pos i (fstT (pairT x y)) := inst2_fstB _ _ _
  have enA : inst2 (fstB A.neg) i (pairT x y) = inst2 A.neg i (fstT (pairT x y)) := inst2_fstB _ _ _
  have epU : inst2 (sndB u.pos) i (pairT x y) = inst2 u.pos i (sndT (pairT x y)) := inst2_sndB _ _ _
  have enU : inst2 (sndB u.neg) i (pairT x y) = inst2 u.neg i (sndT (pairT x y)) := inst2_sndB _ _ _
  have epL : inst2 (sndB l.pos) i (pairT x y) = inst2 l.pos i (sndT (pairT x y)) := inst2_sndB _ _ _
  have enL : inst2 (sndB l.neg) i (pairT x y) = inst2 l.neg i (sndT (pairT x y)) := inst2_sndB _ _ _
  have hpA := natEq (congrInst2 A.pos (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hnA := natEq (congrInst2 A.neg (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hpU := natEq (congrInst2 u.pos (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hnU := natEq (congrInst2 u.neg (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hpL := natEq (congrInst2 l.pos (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hnL := natEq (congrInst2 l.neg (.eqRefl i) (snd_pair (Γ := Γ) x y))
  simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
  dsimp only [rawIntervalUpperZB, ZB.val, ZT.toZ]
  simp only [inst2_add, inst2_mul, epA, enA, epU, enU, epL, enL, Q.mk_add, Q.mk_mul,
    map_add, map_mul, hpA, hnA, hpU, hnU, hpL, hnL]
  ring

private theorem rawOverestimateZB_toZ (A l u : ZB) (i x y : PTm n) :
    ZT.toZ Γ ((rawOverestimateZB A l u).val i (pairT x y)) =
      ZT.toZ Γ (ZT.ofNat (inst2 A.pos i x + inst2 A.neg i x) * (u.val i y - l.val i y)) := by
  have epA : inst2 (fstB A.pos) i (pairT x y) = inst2 A.pos i (fstT (pairT x y)) := inst2_fstB _ _ _
  have enA : inst2 (fstB A.neg) i (pairT x y) = inst2 A.neg i (fstT (pairT x y)) := inst2_fstB _ _ _
  have epU : inst2 (sndB u.pos) i (pairT x y) = inst2 u.pos i (sndT (pairT x y)) := inst2_sndB _ _ _
  have enU : inst2 (sndB u.neg) i (pairT x y) = inst2 u.neg i (sndT (pairT x y)) := inst2_sndB _ _ _
  have epL : inst2 (sndB l.pos) i (pairT x y) = inst2 l.pos i (sndT (pairT x y)) := inst2_sndB _ _ _
  have enL : inst2 (sndB l.neg) i (pairT x y) = inst2 l.neg i (sndT (pairT x y)) := inst2_sndB _ _ _
  have hpA := natEq (congrInst2 A.pos (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hnA := natEq (congrInst2 A.neg (.eqRefl i) (fst_pair (Γ := Γ) x y))
  have hpU := natEq (congrInst2 u.pos (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hnU := natEq (congrInst2 u.neg (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hpL := natEq (congrInst2 l.pos (.eqRefl i) (snd_pair (Γ := Γ) x y))
  have hnL := natEq (congrInst2 l.neg (.eqRefl i) (snd_pair (Γ := Γ) x y))
  simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
  dsimp only [rawOverestimateZB, ZB.val, ZT.toZ]
  simp only [inst2_add, inst2_mul, epA, enA, epU, enU, epL, enL, Q.mk_add, Q.mk_mul,
    map_add, map_mul, hpA, hnA, hpU, hnU, hpL, hnL]
  ring

/-- **Signed-Coefficient Interval Sum Bound & Overestimate (`sections/rh_global.tex` line 366)**:
Suppose `l_i ≤ w_i ≤ u_i` for every `i < N`. Then for any signed row `R : ZB`:
1. `∑_{i<N} R_i w_i ≤ ∑_{i<N} (R_{i,norm}⁺ u_i - R_{i,norm}⁻ l_i)`;
2. `∑_{i<N} (R_{i,norm}⁺ u_i - R_{i,norm}⁻ l_i) ≤ ∑_{i<N} (R_i⁺ u_i - R_i⁻ l_i)`
   (normalizing artificial common parts never loosens the interval bound);
3. the normalized overestimate is at most `∑_{i<N} |R_i| (u_i - l_i)`, which is at most
   `∑_{i<N} (R_i⁺ + R_i⁻)(u_i - l_i)`, and the raw overestimate is also at most
   `∑_{i<N} (R_i⁺ + R_i⁻)(u_i - l_i)`. -/
theorem signed_interval_sum_bounds (R w l u : ZB) (N x y : PTm n)
    (hEnc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      zle (l.val (var 0) (Syn.shift y)) (w.val (var 0) (Syn.shift y)) ⋏
        zle (w.val (var 0) (Syn.shift y)) (u.val (var 0) (Syn.shift y)))) :
    let Sexact := (exactWeightedZB R w).sum N (pairT x y)
    let Snorm := (normIntervalUpperZB R l u).sum N (pairT x y)
    let Sraw := (rawIntervalUpperZB R l u).sum N (pairT x y)
    let Enorm := (normOverestimateZB R l u).sum N (pairT x y)
    let Eraw := (rawOverestimateZB R l u).sum N (pairT x y)
    Γ ⊢[PRAAx]
      zle Sexact Snorm ⋏
      (zle Snorm Sraw ⋏
        (zle (Snorm - Sexact) Enorm ⋏
          (zle Enorm Eraw ⋏ zle (Sraw - Sexact) Eraw))) := by
  intro Sexact Snorm Sraw Enorm Eraw
  have c1 : Γ ⊢[PRAAx] zle Sexact Snorm := by
    refine ZB.sum_zle (exactWeightedZB R w) (normIntervalUpperZB R l u) (pairT x y) N (.allI (.impI ?_))
    let x₁ := Syn.shift x
    let y₁ := Syn.shift y
    let i : PTm (n + 1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have hiEnc : Δ ⊢[PRAAx] zle (l.val i y₁) (w.val i y₁) ⋏ zle (w.val i y₁) (u.val i y₁) :=
      hEnc.allOpen.wk.impE Prf.hyp0
    have hL := exactWeightedZB_toZ (Γ := Δ) R w i x₁ y₁
    have hR := rawIntervalUpperZB_toZ (Γ := Δ) (normZB R) l u i x₁ y₁
    have hNorm := ZT.toZ_eq (znorm_eq (Γ := Δ) (R.val i x₁))
    have eqP : inst2 (normZB R).pos i x₁ = (znorm (R.val i x₁)).pos := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    have eqN : inst2 (normZB R).neg i x₁ = (znorm (R.val i x₁)).neg := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    rw [shift_pairT]
    refine zle_of_comb
      (Groth.ι (Q.mk Δ (znorm (R.val i x₁)).pos) * zsl hiEnc.andE₂ +
        Groth.ι (Q.mk Δ (znorm (R.val i x₁)).neg) * zsl hiEnc.andE₁) ?_
      (nn_add (nn_mul (nn_term _) (nn_zsl hiEnc.andE₂))
        (nn_mul (nn_term _) (nn_zsl hiEnc.andE₁)))
    change ZT.toZ Δ ((normIntervalUpperZB R l u).val i (pairT x₁ y₁)) -
      ZT.toZ Δ ((exactWeightedZB R w).val i (pairT x₁ y₁)) = _
    unfold normIntervalUpperZB
    rw [hR, hL, eqP, eqN, ZT.toZ_mul, ← hNorm]
    simp only [zsl_def, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
    dsimp only [ZT.toZ]
    ring
  have c2 : Γ ⊢[PRAAx] zle Snorm Sraw := by
    refine ZB.sum_zle (normIntervalUpperZB R l u) (rawIntervalUpperZB R l u) (pairT x y) N (.allI (.impI ?_))
    let x₁ := Syn.shift x
    let y₁ := Syn.shift y
    let i : PTm (n + 1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have hiEnc : Δ ⊢[PRAAx] zle (l.val i y₁) (w.val i y₁) ⋏ zle (w.val i y₁) (u.val i y₁) :=
      hEnc.allOpen.wk.impE Prf.hyp0
    have hlu : Δ ⊢[PRAAx] zle (l.val i y₁) (u.val i y₁) := by
      ipra_zle zsl hiEnc.andE₁ + zsl hiEnc.andE₂
    have eqP : inst2 (normZB R).pos i x₁ = (znorm (R.val i x₁)).pos := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    have eqN : inst2 (normZB R).neg i x₁ = (znorm (R.val i x₁)).neg := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    rw [shift_pairT]
    refine .orE (le_total (R.val i x₁).pos (R.val i x₁).neg) ?_ ?_
    · let Δa := le (R.val i x₁).pos (R.val i x₁).neg :: Δ
      have hm0 : Δa ⊢[PRAAx] (znorm (R.val i x₁)).pos ≐ zero := Prf.hyp0
      have hm1 : Δa ⊢[PRAAx] (R.val i x₁).neg ≐ (R.val i x₁).pos + (znorm (R.val i x₁)).neg :=
        eq_add_of_le Prf.hyp0
      have hlu_a : Δa ⊢[PRAAx] zle (l.val i y₁) (u.val i y₁) := hlu.wk
      have hL' := rawIntervalUpperZB_toZ (Γ := Δa) (normZB R) l u i x₁ y₁
      have hR' := rawIntervalUpperZB_toZ (Γ := Δa) R l u i x₁ y₁
      refine zle_of_comb
        (Groth.ι (Q.mk Δa (R.val i x₁).pos) * zsl hlu_a) ?_
        (nn_mul (nn_term _) (nn_zsl hlu_a))
      change ZT.toZ Δa ((rawIntervalUpperZB R l u).val i (pairT x₁ y₁)) -
        ZT.toZ Δa ((normIntervalUpperZB R l u).val i (pairT x₁ y₁)) = _
      unfold normIntervalUpperZB
      rw [hR', hL', eqP, eqN]
      have em0 := natEq hm0
      have em1 := natEq hm1
      simp only [Q.mk_zero, Q.mk_add, map_zero, map_add] at em0 em1
      simp only [zsl_def, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
      dsimp only [ZB.val] at em0 em1 ⊢
      rw [em0, em1]
      ring
    · let Δb := le (R.val i x₁).neg (R.val i x₁).pos :: Δ
      have hm0 : Δb ⊢[PRAAx] (znorm (R.val i x₁)).neg ≐ zero := Prf.hyp0
      have hm1 : Δb ⊢[PRAAx] (R.val i x₁).pos ≐ (R.val i x₁).neg + (znorm (R.val i x₁)).pos :=
        eq_add_of_le Prf.hyp0
      have hlu_b : Δb ⊢[PRAAx] zle (l.val i y₁) (u.val i y₁) := hlu.wk
      have hL' := rawIntervalUpperZB_toZ (Γ := Δb) (normZB R) l u i x₁ y₁
      have hR' := rawIntervalUpperZB_toZ (Γ := Δb) R l u i x₁ y₁
      refine zle_of_comb
        (Groth.ι (Q.mk Δb (R.val i x₁).neg) * zsl hlu_b) ?_
        (nn_mul (nn_term _) (nn_zsl hlu_b))
      change ZT.toZ Δb ((rawIntervalUpperZB R l u).val i (pairT x₁ y₁)) -
        ZT.toZ Δb ((normIntervalUpperZB R l u).val i (pairT x₁ y₁)) = _
      unfold normIntervalUpperZB
      rw [hR', hL', eqP, eqN]
      have em0 := natEq hm0
      have em1 := natEq hm1
      simp only [Q.mk_zero, Q.mk_add, map_zero, map_add] at em0 em1
      simp only [zsl_def, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
      dsimp only [ZB.val] at em0 em1 ⊢
      rw [em0, em1]
      ring
  have c5 : ∀ (A : ZB),
      (∀ {m : ℕ} {Δ : List (Fm PTm m)} (i x' y' : PTm m),
        Δ ⊢[PRAAx] ZT.eq (A.val i x') (R.val i x')) →
      (Γ ⊢[PRAAx] zle ((rawIntervalUpperZB A l u).sum N (pairT x y) - Sexact)
        ((rawOverestimateZB A l u).sum N (pairT x y))) := by
    intro A hAeq
    have hSub : ZT.toZ Γ ((rawIntervalUpperZB A l u).sum N (pairT x y) - Sexact) =
        ZT.toZ Γ ((rawIntervalUpperZB A l u + (- exactWeightedZB R w)).sum N (pairT x y)) := by
      rw [ZT.toZ_sub, ZB.toZ_sum_add, ZB.toZ_sum_neg]
      rfl
    have hLeSum : Γ ⊢[PRAAx]
        zle ((rawIntervalUpperZB A l u + (- exactWeightedZB R w)).sum N (pairT x y))
          ((rawOverestimateZB A l u).sum N (pairT x y)) := by
      refine ZB.sum_zle _ _ (pairT x y) N (.allI (.impI ?_))
      let x₁ := Syn.shift x
      let y₁ := Syn.shift y
      let i : PTm (n + 1) := var 0
      let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
      have hiEnc : Δ ⊢[PRAAx] zle (l.val i y₁) (w.val i y₁) ⋏ zle (w.val i y₁) (u.val i y₁) :=
        hEnc.allOpen.wk.impE Prf.hyp0
      have hU := rawIntervalUpperZB_toZ (Γ := Δ) A l u i x₁ y₁
      have hW := exactWeightedZB_toZ (Γ := Δ) R w i x₁ y₁
      have hO := rawOverestimateZB_toZ (Γ := Δ) A l u i x₁ y₁
      have hAR := ZT.toZ_eq (hAeq (Δ := Δ) i x₁ y₁)
      rw [shift_pairT]
      refine zle_of_comb
        (Groth.ι (Q.mk Δ (inst2 A.pos i x₁)) * zsl hiEnc.andE₁ +
          Groth.ι (Q.mk Δ (inst2 A.neg i x₁)) * zsl hiEnc.andE₂) ?_
        (nn_add (nn_mul (nn_term _) (nn_zsl hiEnc.andE₁))
          (nn_mul (nn_term _) (nn_zsl hiEnc.andE₂)))
      have hAddVal : ZT.toZ Δ ((rawIntervalUpperZB A l u + (- exactWeightedZB R w)).val i (pairT x₁ y₁)) =
          ZT.toZ Δ ((rawIntervalUpperZB A l u).val i (pairT x₁ y₁)) -
            ZT.toZ Δ ((exactWeightedZB R w).val i (pairT x₁ y₁)) := by
        change Groth.ι (Q.mk Δ (inst2 (addBody (rawIntervalUpperZB A l u).pos (exactWeightedZB R w).neg) i (pairT x₁ y₁))) -
          Groth.ι (Q.mk Δ (inst2 (addBody (rawIntervalUpperZB A l u).neg (exactWeightedZB R w).pos) i (pairT x₁ y₁))) = _
        rw [inst2_addBody, inst2_addBody]
        simp only [ZB.toZ_val, Q.mk_add, map_add]
        ring
      change ZT.toZ Δ ((rawOverestimateZB A l u).val i (pairT x₁ y₁)) -
        ZT.toZ Δ ((rawIntervalUpperZB A l u + (- exactWeightedZB R w)).val i (pairT x₁ y₁)) = _
      rw [hAddVal, hO, hU, hW]
      simp only [zsl_def, ZT.toZ_sub, ZT.toZ_mul]
      rw [← hAR]
      simp only [ZT.toZ_ofNat, Q.mk_add, map_add]
      dsimp only [ZB.val, ZT.toZ]
      ring
    refine zle_of_comb (zsl hLeSum) ?_ (nn_zsl hLeSum)
    rw [zsl_def, hSub]
  have c3 : Γ ⊢[PRAAx] zle (Snorm - Sexact) Enorm :=
    c5 (normZB R) (fun i x' _ => by rw [normZB_val]; exact znorm_eq (R.val i x'))
  have cRawOver : Γ ⊢[PRAAx] zle (Sraw - Sexact) Eraw :=
    c5 R (fun i x' _ => ZT.derive rfl)
  have c4 : Γ ⊢[PRAAx] zle Enorm Eraw := by
    refine ZB.sum_zle (normOverestimateZB R l u) (rawOverestimateZB R l u) (pairT x y) N (.allI (.impI ?_))
    let x₁ := Syn.shift x
    let y₁ := Syn.shift y
    let i : PTm (n + 1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have hiEnc : Δ ⊢[PRAAx] zle (l.val i y₁) (w.val i y₁) ⋏ zle (w.val i y₁) (u.val i y₁) :=
      hEnc.allOpen.wk.impE Prf.hyp0
    have hlu : Δ ⊢[PRAAx] zle (l.val i y₁) (u.val i y₁) := by
      ipra_zle zsl hiEnc.andE₁ + zsl hiEnc.andE₂
    have hL := rawOverestimateZB_toZ (Γ := Δ) (normZB R) l u i x₁ y₁
    have hR := rawOverestimateZB_toZ (Γ := Δ) R l u i x₁ y₁
    have eqP : inst2 (normZB R).pos i x₁ = (znorm (R.val i x₁)).pos := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    have eqN : inst2 (normZB R).neg i x₁ = (znorm (R.val i x₁)).neg := by
      simp only [normZB, znorm, ZB.val, inst2, PTm.subst_monus]
    have hParts := (znorm_parts_le_raw (Γ := Δ) (R.val i x₁)).2
    rw [shift_pairT]
    refine zle_of_comb (sl hParts * zsl hlu) ?_ (nn_mul (nn_sl hParts) (nn_zsl hlu))
    change ZT.toZ Δ ((rawOverestimateZB R l u).val i (pairT x₁ y₁)) -
      ZT.toZ Δ ((normOverestimateZB R l u).val i (pairT x₁ y₁)) = _
    unfold normOverestimateZB
    rw [hR, hL, eqP, eqN]
    simp only [sl_def, zsl_def, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, map_add]
    dsimp only [ZB.val]
    ring
  exact .andI c1 (.andI c2 (.andI c3 (.andI c4 cRawOver)))

/-! ## Section 3: Change 2 Acceptance Test — Half-Unit Separation of Unsplit vs Split Budgets -/

/-- Arbitrary-arity `net_of_split`, definitionally matching
`TerminalDeterminantProduct.net_of_split` at `n = 1`. -/
theorem net_of_split (E F D m c H a p P r v ℓ U : PTm n)
    (arch W A B G : ZT n)
    (ha : Γ ⊢[PRAAx] zle arch A)
    (hw : Γ ⊢[PRAAx] zle (ZT.ofNat D * W) (ZT.ofNat (P * F) * B))
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat E * (A + B - ZT.ofNat (perCopy r v ℓ U))) G)
    (period : Γ ⊢[PRAAx] zle (ZT.ofNat F * G)
      (ZT.ofNat (D * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p)))) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W := by
  unfold originalNet
  ipra_zle 𝔞 (E * P * F) * zsl ha + 𝔞 E * zsl hw + 𝔞 (P * F) * zsl budget + 𝔞 P * zsl period

/-- At `E = 1`, any witnesses `(A, B, G)` satisfying the four split hypotheses of `net_of_split`
force `arch ≤ perCopy r v ℓ U + ⌊D r T_* / F⌋ - ⌈D W / (P F)⌉` (`1 ≤ P, 1 ≤ F`), which can
fall `1` unit below `archMaximum` in the `zfloor_sub_split_gap_one` remainder regime. -/
theorem split_witnesses_upper_bound (F D m c H a p P r v ℓ U : PTm n)
    (arch W A B G : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] zle arch A)
    (hw : Γ ⊢[PRAAx] zle (ZT.ofNat D * W) (ZT.ofNat (P * F) * B))
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat one * (A + B - ZT.ofNat (perCopy r v ℓ U))) G)
    (period : Γ ⊢[PRAAx] zle (ZT.ofNat F * G)
      (ZT.ofNat (D * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (one * a * c * p)))) :
    let T := periodCredit one m c H a p
    Γ ⊢[PRAAx] zle arch
      (ZT.ofNat (perCopy r v ℓ U) + zfloor (ZT.ofNat (D * r) * T) F -
        zceil (ZT.ofNat D * W) (P * F)) := by
  intro T
  have hPF := Common.one_le_mul P F hP hF
  have hG : Γ ⊢[PRAAx] zle G (zfloor (ZT.ofNat (D * r) * T) F) :=
    le_zfloor G (ZT.ofNat (D * r) * T) F hF period
  have hB : Γ ⊢[PRAAx] zle (zceil (ZT.ofNat D * W) (P * F)) B :=
    SignedFloor.zceil_le (ZT.ofNat D * W) B (P * F) hPF hw
  ipra_zle zsl ha + zsl budget + zsl hG + zsl hB

/-- **Change 2 Acceptance Test (`sections/rh_order.tex` line 183)**:
At the half-unit parameters `E = 1, F = 2, D = 1, m = 1, c = 1, H = 1, a = 0, p = 0, P = 1,
r = 1, v = 0, ℓ = 0, U = 0` (`perCopy = 0`, `T_* = 1`), `arch = 1`, `W = -1`:
1. The unsplit net budget `originalNet` **holds** (`arch = 1 ≤ archMaximum = ⌊(1 - (-1))/2⌋ = 1`);
2. For **every** choice of signed integer witnesses `A, B, G : ZT n`, the four split
   hypotheses of `net_of_split` are **refuted** in `Prf PRAAx`! -/
theorem half_unit_unsplit_accepts_split_rejects (A B G : ZT n) :
    Γ ⊢[PRAAx]
      originalNet one two one one one one zero zero one one zero zero zero
        (ZT.ofNat one) (- ZT.ofNat one) ⋏
      neg (zle (ZT.ofNat one) A ⋏
        (zle (ZT.ofNat one * (- ZT.ofNat one)) (ZT.ofNat (one * two) * B) ⋏
          (zle (ZT.ofNat one * (A + B - ZT.ofNat (perCopy one zero zero zero))) G ⋏
            zle (ZT.ofNat two * G)
              (ZT.ofNat (one * one) *
                (ZT.ofNat (one * one * one) - ZT.ofNat (one * zero * one * zero)))))) := by
  have hAccept : Γ ⊢[PRAAx]
      originalNet one two one one one one zero zero one one zero zero zero
        (ZT.ofNat one) (- ZT.ofNat one) := by
    unfold originalNet perCopy
    refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat,
      two, one, Q.mk_mul, Q.mk_add, Q.mk_succ, Q.mk_zero,
      map_mul, map_add, map_one, map_zero]
    ring
  refine .andI hAccept (.impI ?_)
  let Hsplit := zle (ZT.ofNat one) A ⋏
    (zle (ZT.ofNat one * (- ZT.ofNat one)) (ZT.ofNat (one * two) * B) ⋏
      (zle (ZT.ofNat one * (A + B - ZT.ofNat (perCopy one zero zero zero))) G ⋏
        zle (ZT.ofNat two * G)
          (ZT.ofNat (one * one) *
            (ZT.ofNat (one * one * one) - ZT.ofNat (one * zero * one * zero)))))
  let Δ := Hsplit :: Γ
  have h0 : Δ ⊢[PRAAx] Hsplit := Prf.hyp0
  have ha : Δ ⊢[PRAAx] zle (ZT.ofNat one) A := h0.andE₁
  have hw : Δ ⊢[PRAAx] zle (ZT.ofNat one * (- ZT.ofNat one)) (ZT.ofNat (one * two) * B) :=
    h0.andE₂.andE₁
  have hbud : Δ ⊢[PRAAx] zle (ZT.ofNat one * (A + B - ZT.ofNat (perCopy one zero zero zero))) G :=
    h0.andE₂.andE₂.andE₁
  have hper : Δ ⊢[PRAAx] zle (ZT.ofNat two * G)
      (ZT.ofNat (one * one) *
        (ZT.ofNat (one * one * one) - ZT.ofNat (one * zero * one * zero))) :=
    h0.andE₂.andE₂.andE₂
  -- Case split on `0 ≤ B ∨ B < 0` (`B + 1 ≤ 0`)
  refine .orE (zle_or_zlt (Γ := Δ) (ZT.ofNat zero) B) ?_ ?_
  · -- `0 ≤ B`: then `1 ≤ A`, `0 ≤ B`, `A + B ≤ G` give `1 ≤ G`, contradicting `2 * G ≤ 1`!
    let Δ₁ := zle (ZT.ofNat zero) B :: Δ
    have ha₁ : Δ₁ ⊢[PRAAx] zle (ZT.ofNat one) A := ha.wk
    have hB0 : Δ₁ ⊢[PRAAx] zle (ZT.ofNat zero) B := Prf.hyp0
    have hbud₁ : Δ₁ ⊢[PRAAx]
        zle (ZT.ofNat one * (A + B - ZT.ofNat (perCopy one zero zero zero))) G := hbud.wk
    have hper₁ : Δ₁ ⊢[PRAAx] zle (ZT.ofNat two * G)
        (ZT.ofNat (one * one) *
          (ZT.ofNat (one * one * one) - ZT.ofNat (one * zero * one * zero))) := hper.wk
    refine false_of_comb
      (((zsl ha₁ + zsl ha₁) + (zsl hB0 + zsl hB0)) + (zsl hbud₁ + zsl hbud₁) + zsl hper₁) ?_
      (nn_add (nn_add (nn_add (nn_add (nn_zsl ha₁) (nn_zsl ha₁))
        (nn_add (nn_zsl hB0) (nn_zsl hB0)))
        (nn_add (nn_zsl hbud₁) (nn_zsl hbud₁))) (nn_zsl hper₁)) _
    unfold perCopy
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat,
      two, one, Q.mk_mul, Q.mk_add, Q.mk_succ, Q.mk_zero,
      map_mul, map_add, map_one, map_zero]
    ring
  · -- `B + 1 ≤ 0`: then `2 * (B + 1) ≤ 0` contradicts `-1 ≤ 2 * B`!
    let Δ₂ := zlt B (ZT.ofNat zero) :: Δ
    have hBneg : Δ₂ ⊢[PRAAx] zle (B + ZT.ofNat one) (ZT.ofNat zero) := Prf.hyp0
    have hw₂ : Δ₂ ⊢[PRAAx] zle (ZT.ofNat one * (- ZT.ofNat one)) (ZT.ofNat (one * two) * B) := hw.wk
    refine false_of_comb
      ((zsl hBneg + zsl hBneg) + zsl hw₂) ?_
      (nn_add (nn_add (nn_zsl hBneg) (nn_zsl hBneg)) (nn_zsl hw₂)) _
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat,
      two, one, Q.mk_mul, Q.mk_add, Q.mk_succ, Q.mk_zero,
      map_mul, map_add, map_one, map_zero]
    ring

/-! ## Section 4: Optimal Filtered Row Reading & Exact Cleared Defect Budget (`lm:eq:best`, `lm:eq:defectbudget`) -/

/-- Exact signed fee of a valuation lower bound `b` at clearing `h H`, definitionally equal to
`TerminalDeterminantProduct.valuationFee`. -/
def valuationFee (H S h r m X L : PTm n) (b : ZT n) : ZT n :=
  ZT.ofNat (h * r) * (ZT.ofNat (m * X * H) - ZT.ofNat L) - ZT.ofNat (H * S) * b

/-- Stack fee at natural structural parameters and signed `(k, e, t, g)`, definitionally equal to
`TerminalDeterminantProduct.stackFee`. -/
def stackFee (H S h r m X L : PTm n) (k e t g : ZT n) : ZT n :=
  ZT.ofNat (h * r) * (ZT.ofNat (m * X * H) - ZT.ofNat L - ZT.ofNat (two * S * H) * k) +
    ZT.ofNat (H * S) * (ZT.ofNat two * (e + t) - g)

/-- Optimal filtered row `R_p* = h r (m X H - L) - H S (g + 2 b_p)` (`sections/rh_global.tex`
eq. `lm:eq:best`, line 394). -/
def optimalFilteredRow (H S h r m X L : PTm n) (g bp : ZT n) : ZT n :=
  ZT.ofNat (h * r) * (ZT.ofNat (m * X * H) - ZT.ofNat L) -
    ZT.ofNat (H * S) * (g + ZT.ofNat two * bp)

/-- **Second Reading of Optimal Filtered Row (`sections/rh_global.tex` eq. `lm:eq:best`, lines 394–398)**:
When `q = g + 2 * detB` (`v_p(Q) = g_p + 2 v_p(det B₀)`) and `δ = detB - bp`,
`R_p* = valuationFee H S h r m X L q + 2 H S δ`. -/
theorem optimal_row_eq_valuation_plus_defect (H S h r m X L : PTm n)
    (g bp detB q δ : ZT n)
    (hq : Γ ⊢[PRAAx] ZT.eq q (g + ZT.ofNat two * detB))
    (hδ : Γ ⊢[PRAAx] ZT.eq δ (detB - bp)) :
    Γ ⊢[PRAAx] ZT.eq (optimalFilteredRow H S h r m X L g bp)
      (valuationFee H S h r m X L q + ZT.ofNat (two * H * S) * δ) := by
  have eq := ZT.toZ_eq hq
  have ed := ZT.toZ_eq hδ
  apply ZT.derive
  unfold optimalFilteredRow valuationFee
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_mul, map_mul] at eq ed ⊢
  linear_combination 𝔞(H) * 𝔞(S) * eq - 𝔞(two) * 𝔞(H) * 𝔞(S) * ed

/-- Exact defect decomposition of `stackFee`: for `q = g + 2 * detB` and effective carry
`bp' = h r k - e - t`, `stackFee = valuationFee q + 2 H S (detB - (h r k - e - t))`. -/
theorem stack_fee_eq_valuation_plus_defect (H S h r m X L : PTm n)
    (k e t g detB q : ZT n)
    (hq : Γ ⊢[PRAAx] ZT.eq q (g + ZT.ofNat two * detB)) :
    Γ ⊢[PRAAx] ZT.eq (stackFee H S h r m X L k e t g)
      (valuationFee H S h r m X L q +
        ZT.ofNat (two * H * S) * (detB - (ZT.ofNat (h * r) * k - e - t))) := by
  have eq := ZT.toZ_eq hq
  apply ZT.derive
  unfold stackFee valuationFee
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_mul, map_mul] at eq ⊢
  linear_combination 𝔞(H) * 𝔞(S) * eq

/-- `valuationFee` never exceeds `stackFee` whenever `g + 2 (h r k - e - t) ≤ q`. -/
theorem valuation_fee_le_stack (H S h r m X L : PTm n) (k e t g q : ZT n)
    (hv : Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (ZT.ofNat (h * r) * k - e - t)) q) :
    Γ ⊢[PRAAx] zle (valuationFee H S h r m X L q) (stackFee H S h r m X L k e t g) := by
  unfold valuationFee stackFee
  ipra_zle 𝔞 (H * S) * zsl hv

/-- Natural-weighted signed body `(i, xw ⊕ xB) ↦ w(i, xw) · B(i, xB)`. -/
def weightedNatZB (w : PTm 2) (B : ZB) : ZB :=
  exactWeightedZB (ZB.ofNat w) B

/-- Exact weighted defect sum decomposition across `p < N`:
if `R(p) = Rval(p) + 2 H S δ(p)` for all `p < N`, then
`∑_{p<N} w_p R_p = ∑_{p<N} w_p Rval_p + 2 H S ∑_{p<N} w_p δ_p`. -/
theorem weighted_defect_sum_decomposition (w : PTm 2) (R Rval δ : ZB)
    (N H S xw xR xV xD : PTm n)
    (hRow : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (R.val (var 0) (Syn.shift xR))
        (Rval.val (var 0) (Syn.shift xV) +
          ZT.ofNat (Syn.shift (two * H * S)) * δ.val (var 0) (Syn.shift xD)))) :
    Γ ⊢[PRAAx] ZT.eq
      ((weightedNatZB w R).sum N (pairT xw xR))
      ((weightedNatZB w Rval).sum N (pairT xw xV) +
        ZT.ofNat (two * H * S) * (weightedNatZB w δ).sum N (pairT xw xD)) := by
  let WR := weightedNatZB w R
  let WV := weightedNatZB w Rval
  let WD := weightedNatZB w δ
  let diffZB : ZB := ⟨mixB WR.pos WV.neg, mixB WR.neg WV.pos⟩
  have hMixSum : ZT.toZ Γ (diffZB.sum N (pairT (pairT xw xR) (pairT xw xV))) =
      ZT.toZ Γ (WR.sum N (pairT xw xR)) - ZT.toZ Γ (WV.sum N (pairT xw xV)) := by
    have hp := natEq (sum_mix (Γ := Γ) WR.pos WV.neg N (pairT xw xR) (pairT xw xV))
    have hn := natEq (sum_mix (Γ := Γ) WR.neg WV.pos N (pairT xw xR) (pairT xw xV))
    simp only [Q.mk_add, map_add] at hp hn
    rw [ZB.toZ_sum, ZB.toZ_sum, ZB.toZ_sum]
    dsimp only [diffZB]
    linear_combination hp - hn
  have hScale : ZT.toZ Γ (diffZB.sum N (pairT (pairT xw xR) (pairT xw xV))) =
      ZT.toZ Γ (ZT.ofNat (two * H * S)) * ZT.toZ Γ (WD.sum N (pairT xw xD)) := by
    refine ZB.toZ_sum_scale diffZB WD (ZT.ofNat (two * H * S)) N
      (pairT (pairT xw xR) (pairT xw xV)) (pairT xw xD) (.allI (.impI ?_))
    let p : PTm (n + 1) := var 0
    let xw₁ := Syn.shift xw
    let xR₁ := Syn.shift xR
    let xV₁ := Syn.shift xV
    let xD₁ := Syn.shift xD
    let k₁ := Syn.shift (two * H * S)
    let Δ := lt p (Syn.shift N) :: Γ.map Fm.shift
    have hpRow : Δ ⊢[PRAAx] ZT.eq (R.val p xR₁)
        (Rval.val p xV₁ + ZT.ofNat k₁ * δ.val p xD₁) :=
      hRow.allOpen.wk.impE Prf.hyp0
    rw [shift_pairT, shift_pairT, shift_pairT, shift_pairT]
    have hKsubst : (ZT.ofNat (two * H * S)).subst (fun i => var i.succ) = ZT.ofNat k₁ := by
      simp only [ZT.subst_ofNat, k₁, Syn.shift]
    rw [hKsubst]
    have hm1 := natEq (mix_at (Γ := Δ) WR.pos WV.neg p (pairT xw₁ xR₁) (pairT xw₁ xV₁))
    have hm2 := natEq (mix_at (Γ := Δ) WR.neg WV.pos p (pairT xw₁ xR₁) (pairT xw₁ xV₁))
    have eDiff : ZT.toZ Δ (diffZB.val p (pairT (pairT xw₁ xR₁) (pairT xw₁ xV₁))) =
        ZT.toZ Δ (WR.val p (pairT xw₁ xR₁)) - ZT.toZ Δ (WV.val p (pairT xw₁ xV₁)) := by
      simp only [Q.mk_add, map_add] at hm1 hm2
      rw [ZB.toZ_val, ZB.toZ_val, ZB.toZ_val]
      dsimp only [diffZB]
      linear_combination hm1 - hm2
    have eL := exactWeightedZB_toZ (Γ := Δ) (ZB.ofNat w) R p xw₁ xR₁
    have eV := exactWeightedZB_toZ (Γ := Δ) (ZB.ofNat w) Rval p xw₁ xV₁
    have eD := exactWeightedZB_toZ (Γ := Δ) (ZB.ofNat w) δ p xw₁ xD₁
    have eW : ZT.toZ Δ ((ZB.ofNat w).val p xw₁) = ZT.toZ Δ (ZT.ofNat (inst2 w p xw₁)) := by
      dsimp only [ZB.ofNat, ZB.val, ZT.ofNat, ZT.toZ]
      simp only [inst2, ConciseIPRA.PTm.subst_zero]
    apply ZT.derive
    change ZT.toZ Δ (diffZB.val p (pairT (pairT xw₁ xR₁) (pairT xw₁ xV₁))) =
      ZT.toZ Δ (ZT.ofNat k₁ * WD.val p (pairT xw₁ xD₁))
    dsimp only [WR, WV, WD, weightedNatZB] at eDiff ⊢
    rw [eDiff, eL, eV]
    simp only [ZT.toZ_mul]
    rw [eD]
    have epRow := ZT.toZ_eq hpRow
    simp only [ZT.toZ_mul, ZT.toZ_add, eW] at epRow ⊢
    rw [epRow]
    ring
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul]
  dsimp only [WR, WV, WD] at hMixSum hScale
  linear_combination hScale - hMixSum

/-- **Exact Cleared Schedule Defect Budget (`sections/rh_global.tex` eq. `lm:eq:defectbudget`, lines 402–406)**:
At clearing product `P = h * H * S` and valuation weighted sum `W_val = h r W_λ - H S W_q`
(`W_λ = ∑_p w_p λ_p`, `W_q = ∑_p w_p v_p(Q)`, `W_def = ∑_p w_p δ_p`),
`originalNet E F D m c H_jet a p_lvl (h * H * S) r v ℓ U arch (W_val + 2 H S W_def)`
is equivalent (`Fm.iff`) to the cleared defect allowance inequality
`2 E D H S W_def ≤ E P F perCopy + D P r T_* - E D h r W_λ - E (P F arch - D H S W_q)`. -/
theorem defect_budget_iff_originalNet
    (E F D m c H_jet a p_lvl h H S r v ℓ U : PTm n)
    (arch W_lam W_q W_def : ZT n) :
    let P := h * H * S
    let T := periodCredit E m c H_jet a p_lvl
    let W_val := ZT.ofNat (h * r) * W_lam - ZT.ofNat (H * S) * W_q
    Γ ⊢[PRAAx] Fm.iff
      (originalNet E F D m c H_jet a p_lvl P r v ℓ U arch
        (W_val + ZT.ofNat (two * H * S) * W_def))
      (zle (ZT.ofNat (two * E * D * H * S) * W_def)
        (ZT.ofNat (E * P * F * perCopy r v ℓ U) + ZT.ofNat (D * P * r) * T -
          ZT.ofNat (E * D * h * r) * W_lam -
          ZT.ofNat E * (ZT.ofNat (P * F) * arch - ZT.ofNat (D * H * S) * W_q))) := by
  intro P T W_val
  let φL := originalNet E F D m c H_jet a p_lvl P r v ℓ U arch
    (W_val + ZT.ofNat (two * H * S) * W_def)
  let φR := zle (ZT.ofNat (two * E * D * H * S) * W_def)
    (ZT.ofNat (E * P * F * perCopy r v ℓ U) + ZT.ofNat (D * P * r) * T -
      ZT.ofNat (E * D * h * r) * W_lam -
      ZT.ofNat E * (ZT.ofNat (P * F) * arch - ZT.ofNat (D * H * S) * W_q))
  refine .andI (.impI ?_) (.impI ?_)
  · have hnet : (φL :: Γ) ⊢[PRAAx]
        zle (ZT.ofNat E * (ZT.ofNat (P * F) * (arch - ZT.ofNat (perCopy r v ℓ U)) +
          ZT.ofNat D * (W_val + ZT.ofNat (two * H * S) * W_def)))
          (ZT.ofNat (D * P * r) * (ZT.ofNat (m * c * H_jet) - ZT.ofNat (E * a * c * p_lvl))) :=
      Prf.hyp0
    dsimp only [T, periodCredit, W_val] at hnet ⊢
    ipra_zle zsl hnet
  · have hdef : (φR :: Γ) ⊢[PRAAx]
        zle (ZT.ofNat (two * E * D * H * S) * W_def)
          (ZT.ofNat (E * P * F * perCopy r v ℓ U) +
            ZT.ofNat (D * P * r) * (ZT.ofNat (m * c * H_jet) - ZT.ofNat (E * a * c * p_lvl)) -
            ZT.ofNat (E * D * h * r) * W_lam -
            ZT.ofNat E * (ZT.ofNat (P * F) * arch - ZT.ofNat (D * H * S) * W_q)) :=
      Prf.hyp0
    unfold originalNet
    dsimp only [W_val] at hdef ⊢
    ipra_zle zsl hdef

/-- **Defect Falsification Criterion (`sections/rh_global.tex` line 407)**:
If `W_def_lo ≤ W_def` and the cleared defect allowance cannot pay `2 E D H S W_def_lo`
(`zlt allowance (2 E D H S W_def_lo)`), then `originalNet` at `(W_val + 2 H S W_def)` is
refuted (`neg (originalNet ...)`). -/
theorem defect_lower_bound_falsifies_schedule
    (E F D m c H_jet a p_lvl h H S r v ℓ U : PTm n)
    (arch W_lam W_q W_def W_def_lo : ZT n)
    (hlo : Γ ⊢[PRAAx] zle W_def_lo W_def)
    (hFail : Γ ⊢[PRAAx] zlt
      (ZT.ofNat (E * (h * H * S) * F * perCopy r v ℓ U) +
        ZT.ofNat (D * (h * H * S) * r) * periodCredit E m c H_jet a p_lvl -
        ZT.ofNat (E * D * h * r) * W_lam -
        ZT.ofNat E * (ZT.ofNat ((h * H * S) * F) * arch - ZT.ofNat (D * H * S) * W_q))
      (ZT.ofNat (two * E * D * H * S) * W_def_lo)) :
    let P := h * H * S
    let W_val := ZT.ofNat (h * r) * W_lam - ZT.ofNat (H * S) * W_q
    Γ ⊢[PRAAx] neg (originalNet E F D m c H_jet a p_lvl P r v ℓ U arch
      (W_val + ZT.ofNat (two * H * S) * W_def)) := by
  intro P W_val
  let Δ := originalNet E F D m c H_jet a p_lvl P r v ℓ U arch
    (W_val + ZT.ofNat (two * H * S) * W_def) :: Γ
  refine .impI ?_
  have hBudget : Δ ⊢[PRAAx]
      zle (ZT.ofNat (two * E * D * H * S) * W_def)
        (ZT.ofNat (E * P * F * perCopy r v ℓ U) +
          ZT.ofNat (D * P * r) * periodCredit E m c H_jet a p_lvl -
          ZT.ofNat (E * D * h * r) * W_lam -
          ZT.ofNat E * (ZT.ofNat (P * F) * arch - ZT.ofNat (D * H * S) * W_q)) :=
    (defect_budget_iff_originalNet (Γ := Δ)
      E F D m c H_jet a p_lvl h H S r v ℓ U arch W_lam W_q W_def).andE₁.impE Prf.hyp0
  have hlo' : Δ ⊢[PRAAx] zle W_def_lo W_def := hlo.wk
  have hFail' : Δ ⊢[PRAAx]
      zle ((ZT.ofNat (E * P * F * perCopy r v ℓ U) +
            ZT.ofNat (D * P * r) * periodCredit E m c H_jet a p_lvl -
            ZT.ofNat (E * D * h * r) * W_lam -
            ZT.ofNat E * (ZT.ofNat (P * F) * arch - ZT.ofNat (D * H * S) * W_q)) +
            ZT.ofNat one)
        (ZT.ofNat (two * E * D * H * S) * W_def_lo) := hFail.wk
  refine false_of_comb
    (Groth.ι (Q.mk Δ (two * E * D * H * S)) * zsl hlo' + zsl hBudget + zsl hFail') ?_
    (nn_add (nn_add (nn_mul (nn_term _) (nn_zsl hlo')) (nn_zsl hBudget)) (nn_zsl hFail')) _
  simp only [zsl_def, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, one, Q.mk_succ, Q.mk_zero,
    map_add, map_one, map_zero]
  ring

end LeanProofs.IPRA.Foundations.SignedNetBudget
