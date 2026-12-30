import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagBruhat
import IPRADerivations.Combinatorics.FlagGridSplitting
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder

/-! # Concrete 2D common splitting of two finite-field flags in iPRA

General GRH-free module (zero direct or transitive `GRH/` imports; zero `sorryAx`;
standard Lean axioms only) building on `FiniteFieldTwoFlagBruhat`,
`FiniteFieldSubspaceSplitting`, and `FlagGridSplitting` to construct an explicit
2D common-splitting basis `P ∈ GL_N(𝔽_p)` for any pair of complete flags `F`
(length `r`) and `G` (length `s`) in `𝔽_p^N`:

1. **Section 1 — Two-flag intersection-dimension table & cell frame/width**:
   - `twoFlagDimTable_at`, `twoFlag_gridZeroLeft`, `twoFlag_gridZeroTop`,
     `twoFlag_gridSupermod`, `twoFlag_dimTable_right_edge`,
     `twoFlag_dimTable_bottom_edge`, `cellWidth_eq_cellDim`, `twoFlag_cell_spec`
2. **Section 2 — Quantifier-free span reflection & lex-ordered `twoFlagBasis`**:
   - `spansAllB_iff`
   - `twoFlagBasisIter_prefix`, `twoFlagBasis_step_inv`,
     `twoFlagBasis_row_prefix_spans`, `twoFlagBasis_spec`,
     `colCellIdx_spec`, `colCellIdx_eq_of_interval`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis

open_ipra exports
open LeanProofs.IPRA.PTm (subst_add subst_monus)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry add mul subst_mul unit subst_unit
   horizontal subst_horizontal vertical subst_vertical conjugate subst_conjugate
   basisChange subst_basisChange
   frameTest subst_frameTest frameInverse subst_frameInverse frameResidual subst_frameResidual
   mul_lt zero_lt horizontal_lt horizontal_eq horizontal_parts
   vertical_lt vertical_eq vertical_parts upperPart lowerPart upperPart_lt lowerPart_lt
   mul_horizontal_vertical)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching (cellVal subst_cellVal)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting
  (cellDimBody gridSupermod gridZeroLeft gridZeroTop
   cellDim_at cellDim_rowPrefixSum cellDim_rectSum
   lexIdx subst_lexIdx lexIdx_lt_bound lexIdx_div_mod)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB all_elim all_intro exB wit ex_intro ex_elim ex_least ex_none ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and logic helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (two : PTm k) = two := by
  simp only [two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem up_one_local {k r : ℕ} (σ : Fin (k + 1) → PTm r) :
    Syn.up σ 1 = Syn.shift (σ 0) :=
  Syn.up_succ σ 0

private theorem up_two_local {k r : ℕ} (σ : Fin (k + 2) → PTm r) :
    Syn.up σ 2 = Syn.shift (σ 1) :=
  Syn.up_succ σ 1

private theorem inst_one_local {k : ℕ} (t : PTm (k + 1)) :
    Syn.inst t 1 = var 0 :=
  Syn.inst_succ t 0

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem eqb_congr_left {a b c : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] eqb a c ≐ eqb b c := by
  ipra_rw [h] using [subst_eqb]

private theorem colVec_congr_idx {p N M c₁ c₂ : PTm n} (h : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] colVec p N M c₁ ≐ colVec p N M c₂ :=
  eqSubst1_of_eq
    (colVec (Syn.shift p) (Syn.shift N) (Syn.shift M) (Syn.shift c₁) ≐
      colVec (Syn.shift p) (Syn.shift N) (Syn.shift M) (var 0))
    (by simp only [Fm.subst_eq, subst_colVec, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    (by simp only [Fm.subst_eq, subst_colVec, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    h (.eqRefl (colVec p N M c₁))

private theorem size_congr_k {p N k₁ k₂ : PTm n} (h : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p N k₁ ≐ size p N k₂ := by
  ipra_rw [h] using [subst_size]

private theorem size_zero_eq_one (p N : PTm n) :
    Γ ⊢[PRAAx] size p N zero ≐ one :=
  pw_zero (pw p N)

private theorem frameTest_congr_both {p t l₁ l₂ M₁ M₂ : PTm n}
    (hl : Γ ⊢[PRAAx] l₁ ≐ l₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p t l₁ M₁ ≐ frameTest p t l₂ M₂ := by
  ipra_rw [hl, hM] using [subst_frameTest]

private theorem spansSubspace_congr {W : PTm 2} {p N d₁ d₂ B₁ B₂ z : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hB : Γ ⊢[PRAAx] B₁ ≐ B₂)
    (h : Γ ⊢[PRAAx] spansSubspace W p N d₁ B₁ z) :
    Γ ⊢[PRAAx] spansSubspace W p N d₂ B₂ z := by
  ipra_rw [hd, hB] at h using [subst_spansSubspace]
  exact h

private theorem spansSubspace_of_iff {W₁ W₂ : PTm 2} {p N d B z₁ z₂ : PTm n}
    (heq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      (neg (inst2 W₁ (var 0) (Syn.shift z₁) ≐ zero) ⟶
        neg (inst2 W₂ (var 0) (Syn.shift z₂) ≐ zero)) ⋏
      (neg (inst2 W₂ (var 0) (Syn.shift z₂) ≐ zero) ⟶
        neg (inst2 W₁ (var 0) (Syn.shift z₁) ≐ zero))))
    (hsp : Γ ⊢[PRAAx] spansSubspace W₁ p N d B z₁) :
    Γ ⊢[PRAAx] spansSubspace W₂ p N d B z₂ := by
  unfold spansSubspace
  ipra_enter [hv] with [heq, hsp] using [subst_size, subst_inst2, subst_inFrameSpan]
  have hq := Prf.allE (var 0) heq
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_size, subst_inst2, subst_one_local, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq
  have hiff := hq.impE hv
  have hs := Prf.allE (var 0) hsp
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_inst2, subst_inFrameSpan,
    Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hs
  have hs' := hs.impE hv
  exact .andI
    (.impI ((hs'.wk.andE₁).impE ((hiff.wk.andE₂).impE .hyp0)))
    (.impI ((hiff.wk.andE₁).impE ((hs'.wk.andE₂).impE .hyp0)))

private theorem subOf_congr_eq {W₁ W₂ : PTm 2} {p N z₁ z₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] subOf W₁ W₂ p N z₁ z₂)
    (h2 : Γ ⊢[PRAAx] subOf W₂ W₁ p N z₂ z₁) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      (neg (inst2 W₁ (var 0) (Syn.shift z₁) ≐ zero) ⟶
        neg (inst2 W₂ (var 0) (Syn.shift z₂) ≐ zero)) ⋏
      (neg (inst2 W₂ (var 0) (Syn.shift z₂) ≐ zero) ⟶
        neg (inst2 W₁ (var 0) (Syn.shift z₁) ≐ zero))) := by
  ipra_enter [hv] with [h1, h2] using [subst_size, subst_inst2]
  exact .andI (.impI (subOf_at h1.wk hv.wk .hyp0)) (.impI (subOf_at h2.wk hv.wk .hyp0))

private theorem subspaceDim_eq_of_mutual_sub {W₁ W₂ : PTm 2} {p N z₁ z₂ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW₁ : Γ ⊢[PRAAx] isSubspace W₁ p N z₁)
    (hW₂ : Γ ⊢[PRAAx] isSubspace W₂ p N z₂)
    (h12 : Γ ⊢[PRAAx] subOf W₁ W₂ p N z₁ z₂)
    (h21 : Γ ⊢[PRAAx] subOf W₂ W₁ p N z₂ z₁) :
    Γ ⊢[PRAAx] subspaceDim W₁ p N z₁ ≐ subspaceDim W₂ p N z₂ :=
  le_antisymm (subspace_dim_le_of_subset hp hW₁ hW₂ h12)
    (subspace_dim_le_of_subset hp hW₂ hW₁ h21)

private theorem rem_rem_size {p N k₁ k₂ M : PTm n}
    (hle : Γ ⊢[PRAAx] le k₁ k₂) :
    Γ ⊢[PRAAx] rem (rem M (size p N k₂)) (size p N k₁) ≐ rem M (size p N k₁) := by
  have hfac : Γ ⊢[PRAAx] size p N k₂ ≐ size p N k₁ * size p N (monus k₂ k₁) :=
    (congrAp2 powF (eq_add_of_le hle) (.eqRefl (pw p N))).eqTrans (pw_add (pw p N) k₁ (monus k₂ k₁))
  exact Division.rem_rem_of_factor hfac

private theorem lt_of_add_succ_le {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + succ b) c) :
    Γ ⊢[PRAAx] lt (a + b) c :=
  lt_of_lt_of_le (lt_congr (.eqRefl (a + b)) (add_succ a b).eqSymm (le_refl (succ (a + b)))) h

private theorem pos_of_lt_mul_right {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] s ≐ succ (pred s) := by
  refine .orE (zero_or_succ s) ?_ Prf.hyp0
  exact .botE _ (succ_ne_zero (le_antisymm
    (le_congr (.eqRefl (succ t)) ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r)) h.wk)
    (zero_le _)))

private theorem quo_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (quo t s) r := by
  have hdm := div_mod_at (x := t) (pos_of_lt_mul_right h)
  exact Order.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (le_congr (mul_comm s (quo t s)) hdm.andE₁.eqSymm
      (le_add_right (s * quo t s) (rem t s))) h)

private theorem rem_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (rem t s) s :=
  (div_mod_at (x := t) (pos_of_lt_mul_right h)).andE₂

private theorem subOf_inter_left_local (F G : PTm 2) (p N z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] subOf (interInd F G) F p N (pairT z₁ z₂) z₁ := by
  unfold subOf
  ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
  exact ((interInd_ne_zero_iff F G _ _ _).mp hm).andE₁

private theorem subOf_inter_right_local (F G : PTm 2) (p N z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] subOf (interInd F G) G p N (pairT z₁ z₂) z₂ := by
  unfold subOf
  ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
  exact ((interInd_ne_zero_iff F G _ _ _).mp hm).andE₂

private theorem add_right_cancel_local {a b c : PTm n} (h : Γ ⊢[PRAAx] a + c ≐ b + c) :
    Γ ⊢[PRAAx] a ≐ b :=
  add_right_cancel h

private theorem add_left_cancel_local {a b c : PTm n} (h : Γ ⊢[PRAAx] c + a ≐ c + b) :
    Γ ⊢[PRAAx] a ≐ b :=
  add_left_cancel h

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (Common.le_of_lt_succ h) (zero_le a)

private theorem spanInd_at_local (p N k M v : PTm n) :
    Γ ⊢[PRAAx] inst2 spanInd v (spanData p N k M) ≐
      eqb (mul p N N one (frameResidual p N k M) v) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![v, spanData p N k M] spanInd ≐ _
  simp only [spanInd, spanData, subst_eqb, subst_mul, subst_frameResidual, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  let a := fstT (pairT (pairT p (pairT N (pairT k M))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT k M)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT k M) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT k M := (snd_congr h1).eqTrans (snd_pair _ _)
  have hk : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ k := (fst_congr h2).eqTrans (fst_pair _ _)
  have hM : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ M := (snd_congr h2).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hk, hM] using [subst_eqb, subst_mul, subst_frameResidual]

private theorem spanInd_ne_zero_iff_local (p N k M v : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 spanInd v (spanData p N k M) ≐ zero)) ↔
    (Γ ⊢[PRAAx] mul p N N one (frameResidual p N k M) v ≐ zero) := by
  have hat := spanInd_at_local (Γ := Γ) p N k M v
  constructor
  · intro h
    refine .orE (eqb_cases (mul p N N one (frameResidual p N k M) v) zero) ?_ (eq_of_eqb Prf.hyp0)
    exact .botE _ (h.wk.impE (hat.wk.eqTrans Prf.hyp0))
  · intro h
    exact .impI (one_ne_zero _ ((hat.wk.eqTrans (eqb_of_eq h.wk)).eqSymm.eqTrans .hyp0))

private theorem inFrameSpan_iff_spanInd {p N k M v : PTm n} (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] inFrameSpan p N k M v) ↔
    (Γ ⊢[PRAAx] neg (inst2 spanInd v (spanData p N k M) ≐ zero)) :=
  ⟨fun h => (spanInd_ne_zero_iff_local p N k M v).mpr h.andE₂,
   fun h => .andI hv ((spanInd_ne_zero_iff_local p N k M v).mp h)⟩

private theorem sumInd_comm_mem {W₁ W₂ : PTm 2} {p N z₁ z₂ v : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 (sumInd W₁ W₂) v (sumData p N z₁ z₂) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd W₂ W₁) v (sumData p N z₂ z₁) ≐ zero) := by
  have e := sumInd_elim h1 hv hmem
  have hs := sumInd_intro h1 e.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂ e.andE₁ e.andE₂.andE₂.andE₂.andE₁
  have heq := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N one _ _ h1).eqTrans
    e.andE₂.andE₂.andE₁
  exact .impI (hs.wk.impE ((congrInst2 (sumInd W₂ W₁) heq.wk (.eqRefl _)).eqTrans .hyp0))

private theorem sumInd_left_mem {W₁ W₂ : PTm 2} {p N z₁ z₂ v : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hW₂ : Γ ⊢[PRAAx] isSubspace W₂ p N z₂)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) (hmem : Γ ⊢[PRAAx] neg (inst2 W₁ v z₁ ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd W₁ W₂) v (sumData p N z₁ z₂) ≐ zero) := by
  have hs := sumInd_intro h1 hv hmem (zero_lt N one h1) (isSubspace_zero hW₂)
  have hz := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hv
  exact .impI (hs.wk.impE ((congrInst2 (sumInd W₁ W₂) hz.wk (.eqRefl _)).eqTrans .hyp0))

private theorem sumInd_right_mem {W₁ W₂ : PTm 2} {p N z₁ z₂ v : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hW₁ : Γ ⊢[PRAAx] isSubspace W₁ p N z₁)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) (hmem : Γ ⊢[PRAAx] neg (inst2 W₂ v z₂ ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd W₁ W₂) v (sumData p N z₁ z₂) ≐ zero) :=
  sumInd_comm_mem h1 hv (sumInd_left_mem h1 hW₁ hv hmem)

-- ============================================================================
-- Section 1: Two-flag intersection-dimension table & cell frame/width
-- ============================================================================

/-- Packed parameter tuple `⟨p, ⟨N, ⟨zF, zG⟩⟩⟩` for the two-flag intersection-dimension table. -/
def twoFlagData (p N zF zG : PTm n) : PTm n :=
  pairT p (pairT N (pairT zF zG))

ipra_subst twoFlagData

/-- 2D table `D(i, j) = dim(F_i ∩ G_j)` in the `cellVal` convention (`var 0 = j`, `var 1 = ⟨i, x⟩`). -/
def twoFlagDimTable (F G : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  let x := sndT (var 1)
  let p := fstT x
  let N := fstT (sndT x)
  let zF := fstT (sndT (sndT x))
  let zG := sndT (sndT (sndT x))
  subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j zG))

/-- Base subspace data `zB = sumData p N (⟨i,zF⟩, ⟨j+1,zG⟩) (⟨i+1,zF⟩, ⟨j,zG⟩)` for cell `(i, j)`. -/
def cellBaseData (p N zF zG i j : PTm n) : PTm n :=
  sumData p N (pairT (pairT i zF) (pairT (succ j) zG)) (pairT (pairT (succ i) zF) (pairT j zG))

ipra_subst cellBaseData [subst_sumData, subst_pairT, ConciseIPRA.PTm.subst_succ]

/-- Width `a_{i,j}` of the modular-law cell complement frame `V_{i,j}` for cell `(i, j)`. -/
def cellWidth (F G : PTm 2) (p N zF zG i j : PTm n) : PTm n :=
  let B := sumInd (interInd F G) (interInd F G)
  let zB := cellBaseData p N zF zG i j
  let z₁₁ := pairT (pairT (succ i) zF) (pairT (succ j) zG)
  let dB := subspaceDim B p N zB
  monus (extDim (interInd F G) p N dB (subspaceBasis B p N zB) z₁₁) dB

ipra_subst cellWidth [subst_cellBaseData, subst_pairT, subst_extDim, subst_subspaceDim,
  subst_subspaceBasis, ConciseIPRA.PTm.subst_succ]

/-- Split frame `V_{i,j}` of width `cellWidth F G p N zF zG i j` inside `F_{i+1} ∩ G_{j+1}`. -/
def cellFrame (F G : PTm 2) (p N zF zG i j : PTm n) : PTm n :=
  let B := sumInd (interInd F G) (interInd F G)
  let zB := cellBaseData p N zF zG i j
  let z₁₁ := pairT (pairT (succ i) zF) (pairT (succ j) zG)
  extComplement (interInd F G) p N (subspaceDim B p N zB) (subspaceBasis B p N zB) z₁₁

ipra_subst cellFrame [subst_cellBaseData, subst_pairT, subst_extComplement, subst_subspaceDim,
  subst_subspaceBasis, ConciseIPRA.PTm.subst_succ]

/-- Pointwise unfolding of `cellVal (twoFlagDimTable F G) i j (twoFlagData p N zF zG)`. -/
theorem twoFlagDimTable_at (F G : PTm 2) (p N zF zG i j : PTm n) :
    Γ ⊢[PRAAx] cellVal (twoFlagDimTable F G) i j (twoFlagData p N zF zG) ≐
      subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j zG)) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT i (twoFlagData p N zF zG)] (twoFlagDimTable F G) ≐ _
  simp only [twoFlagDimTable, twoFlagData, subst_subspaceDim, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hi : Γ ⊢[PRAAx] fstT (pairT i (pairT p (pairT N (pairT zF zG)))) ≐ i := fst_pair _ _
  have hx : Γ ⊢[PRAAx] sndT (pairT i (pairT p (pairT N (pairT zF zG)))) ≐ pairT p (pairT N (pairT zF zG)) := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (sndT (pairT i (pairT p (pairT N (pairT zF zG))))) ≐ p :=
    (fst_congr hx).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT (sndT (pairT i (pairT p (pairT N (pairT zF zG))))) ≐ pairT N (pairT zF zG) :=
    (snd_congr hx).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT i (pairT p (pairT N (pairT zF zG)))))) ≐ N :=
    (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT i (pairT p (pairT N (pairT zF zG)))))) ≐ pairT zF zG :=
    (snd_congr h1).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (pairT i (pairT p (pairT N (pairT zF zG))))))) ≐ zF :=
    (fst_congr h2).eqTrans (fst_pair _ _)
  have hzG : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (pairT i (pairT p (pairT N (pairT zF zG))))))) ≐ zG :=
    (snd_congr h2).eqTrans (snd_pair _ _)
  ipra_rw [hi, hp, hN, hzF, hzG] using [subst_subspaceDim, subst_pairT]

/-- Left boundary condition `D(0, j) = 0` for all `j ≤ s`. -/
theorem twoFlag_gridZeroLeft {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    Γ ⊢[PRAAx] gridZeroLeft (twoFlagDimTable F G) s (twoFlagData p N zF zG) := by
  unfold gridZeroLeft
  ipra_enter [hj] with [hp, hF, hG] using [subst_le, subst_cellVal, subst_twoFlagData]
  refine (twoFlagDimTable_at F G _ _ _ _ zero (var 0)).eqTrans ?_
  have hF0 := isFlag_subspace hF (zero_le _)
  have hGj := isFlag_subspace hG hj
  exact le_antisymm
    (le_congr (.eqRefl _) (isFlag_dim_zero hp hF)
      (subspace_dim_le_of_subset hp (interInd_isSubspace hF0 hGj) hF0
        (subOf_inter_left_local F G _ _ _ _)))
    (zero_le _)

/-- Top boundary condition `D(i, 0) = 0` for all `i ≤ r`. -/
theorem twoFlag_gridZeroTop {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    Γ ⊢[PRAAx] gridZeroTop (twoFlagDimTable F G) r (twoFlagData p N zF zG) := by
  unfold gridZeroTop
  ipra_enter [hi] with [hp, hF, hG] using [subst_le, subst_cellVal, subst_twoFlagData]
  refine (twoFlagDimTable_at F G _ _ _ _ (var 0) zero).eqTrans ?_
  have hFi := isFlag_subspace hF hi
  have hG0 := isFlag_subspace hG (zero_le _)
  exact le_antisymm
    (le_congr (.eqRefl _) (isFlag_dim_zero hp hG)
      (subspace_dim_le_of_subset hp (interInd_isSubspace hFi hG0) hG0
        (subOf_inter_right_local F G _ _ _ _)))
    (zero_le _)

/-- Right-edge identity `D(i, s) = dim(F_i)` for all `i ≤ r`. -/
theorem twoFlag_dimTable_right_edge {F G : PTm 2} {p N r s zF zG i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] le i r) :
    Γ ⊢[PRAAx] cellVal (twoFlagDimTable F G) i s (twoFlagData p N zF zG) ≐
      subspaceDim F p N (pairT i zF) := by
  refine (twoFlagDimTable_at F G p N zF zG i s).eqTrans ?_
  have hFi := isFlag_subspace hF hi
  have hGs := isFlag_subspace hG (le_refl s)
  have h12 : Γ ⊢[PRAAx] subOf (interInd F G) F p N (pairT (pairT i zF) (pairT s zG)) (pairT i zF) := by
    unfold subOf
    ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
    exact ((interInd_ne_zero_iff F G _ _ _).mp hm).andE₁
  have h21 : Γ ⊢[PRAAx] subOf F (interInd F G) p N (pairT i zF) (pairT (pairT i zF) (pairT s zG)) := by
    unfold subOf
    ipra_enter [hv, hm] with [hG] using [subst_size, subst_inst2, subst_pairT]
    exact (interInd_ne_zero_iff F G _ _ _).mpr (.andI hm (isFlag_top hG hv))
  exact subspaceDim_eq_of_mutual_sub hp (interInd_isSubspace hFi hGs) hFi h12 h21

/-- Bottom-edge identity `D(r, j) = dim(G_j)` for all `j ≤ s`. -/
theorem twoFlag_dimTable_bottom_edge {F G : PTm 2} {p N r s zF zG j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] cellVal (twoFlagDimTable F G) r j (twoFlagData p N zF zG) ≐
      subspaceDim G p N (pairT j zG) := by
  refine (twoFlagDimTable_at F G p N zF zG r j).eqTrans ?_
  have hFr := isFlag_subspace hF (le_refl r)
  have hGj := isFlag_subspace hG hj
  have h12 : Γ ⊢[PRAAx] subOf (interInd F G) G p N (pairT (pairT r zF) (pairT j zG)) (pairT j zG) := by
    unfold subOf
    ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
    exact ((interInd_ne_zero_iff F G _ _ _).mp hm).andE₂
  have h21 : Γ ⊢[PRAAx] subOf G (interInd F G) p N (pairT j zG) (pairT (pairT r zF) (pairT j zG)) := by
    unfold subOf
    ipra_enter [hv, hm] with [hF] using [subst_size, subst_inst2, subst_pairT]
    exact (interInd_ne_zero_iff F G _ _ _).mpr (.andI (isFlag_top hF hv) hm)
  exact subspaceDim_eq_of_mutual_sub hp (interInd_isSubspace hFr hGj) hGj h12 h21

/-- Supermodularity `D(i, j+1) + D(i+1, j) ≤ D(i+1, j+1) + D(i, j)` of the intersection-dimension table. -/
theorem twoFlag_gridSupermod {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    Γ ⊢[PRAAx] gridSupermod (twoFlagDimTable F G) r s (twoFlagData p N zF zG) := by
  unfold gridSupermod
  ipra_enter [hi, hj] with [hp, hF, hG] using [subst_lt, subst_cellVal, subst_twoFlagData]
  have hcell := twoFlag_cell_dim_eq hp
    (isFlag_subspace hF (le_of_lt hi)) (isFlag_subspace hF hi)
    (isFlag_subspace hG (le_of_lt hj)) (isFlag_subspace hG hj)
    (isFlag_step hF hi) (isFlag_step hG hj)
  have hle := le_congr (.eqRefl _) ((add_assoc _ _ _).eqSymm.eqTrans hcell.andE₂) (le_add_left _ _)
  exact le_congr
    (congrAdd (twoFlagDimTable_at F G _ _ _ _ _ _).eqSymm (twoFlagDimTable_at F G _ _ _ _ _ _).eqSymm)
    (congrAdd (twoFlagDimTable_at F G _ _ _ _ _ _).eqSymm (twoFlagDimTable_at F G _ _ _ _ _ _).eqSymm)
    hle

/-- Direct specification wrapper for cell `(i, j)` in terms of `cellWidth` and `cellFrame`. -/
theorem twoFlag_cell_spec {F G : PTm 2} {p N r s zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    let a := cellWidth F G p N zF zG i j
    let V := cellFrame F G p N zF zG i j
    let zU₀ := sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))
    let zU₁ := sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT (succ j) zG))
    Γ ⊢[PRAAx] lt V (size p N a) ⋏
      (frameTest p N a V ≐ one) ⋏
      colsInSubspace (interInd F G) p N a V (pairT (pairT (succ i) zF) (pairT (succ j) zG)) ⋏
      (a + subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT (succ j) zG)) +
          subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT j zG)) ≐
        subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT (succ j) zG)) +
          subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j zG))) ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        neg (inst2 (sumInd F (interInd F G)) (var 0) (Syn.shift zU₀) ≐ zero) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
        var 0 ≐ zero) ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        neg (inst2 (sumInd F (interInd F G)) (var 0) (Syn.shift zU₁) ≐ zero) ⟶
        neg (inst2 (sumInd (sumInd F (interInd F G)) spanInd) (var 0)
          (sumData (Syn.shift p) (Syn.shift N) (Syn.shift zU₀)
            (spanData (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V))) ≐ zero)) :=
  cellComplement_spec hp
    (isFlag_subspace hF (le_of_lt hi)) (isFlag_subspace hF hi)
    (isFlag_subspace hG (le_of_lt hj)) (isFlag_subspace hG hj)
    (isFlag_step hF hi) (isFlag_step hG hj)

/-- Cell width equals the inclusion-exclusion entry `cellVal (cellDimBody (twoFlagDimTable F G)) i j`. -/
theorem cellWidth_eq_cellDim {F G : PTm 2} {p N r s zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cellWidth F G p N zF zG i j ≐
      cellVal (cellDimBody (twoFlagDimTable F G)) i j (twoFlagData p N zF zG) := by
  have hc := twoFlag_cell_spec hp hF hG hi hj
  have hadd : Γ ⊢[PRAAx] cellWidth F G p N zF zG i j +
      (subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT (succ j) zG)) +
        subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT j zG))) ≐
      subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT (succ j) zG)) +
        subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j zG)) :=
    (add_assoc _ _ _).eqSymm.eqTrans hc.andE₂.andE₂.andE₂.andE₁
  have hmon := (add_monus _ _).eqSymm.eqTrans
    (congrMonus hadd (.eqRefl _))
  refine hmon.eqTrans ((congrMonus
    (congrAdd (twoFlagDimTable_at F G p N zF zG (succ i) (succ j)).eqSymm
      (twoFlagDimTable_at F G p N zF zG i j).eqSymm)
    (congrAdd (twoFlagDimTable_at F G p N zF zG i (succ j)).eqSymm
      (twoFlagDimTable_at F G p N zF zG (succ i) j).eqSymm)).eqTrans
    (cellDim_at (twoFlagDimTable F G) i j (twoFlagData p N zF zG)).eqSymm)

-- ============================================================================
-- Section 2: Quantifier-free span reflection & lex-ordered `twoFlagBasis`
-- ============================================================================

private def spansBody (W : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let d := fstT (sndT (sndT a))
  let M := fstT (sndT (sndT (sndT a)))
  let z := sndT (sndT (sndT (sndT a)))
  let v := var 0
  eqb (eqb (inst2 W v z) zero) (eqb (eqb (mul p N N one (frameResidual p N d M) v) zero) zero)

private def spansData (p N d M z : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT d (pairT M z)))) zero

ipra_subst spansData

/-- Quantifier-free Boolean reflection of `spansSubspace W p N d M z`. -/
def spansAllB (W : PTm 2) (p N d M z : PTm n) : PTm n :=
  allB (spansBody W) (size p N one) (spansData p N d M z)

ipra_subst spansAllB [allB, subst_spansData]

private theorem spansBody_at (W : PTm 2) (p N d M z v : PTm n) :
    Γ ⊢[PRAAx] inst2 (spansBody W) v (spansData p N d M z) ≐
      eqb (eqb (inst2 W v z) zero) (eqb (eqb (mul p N N one (frameResidual p N d M) v) zero) zero) := by
  change Γ ⊢[PRAAx] Syn.subst ![v, spansData p N d M z] (spansBody W) ≐ _
  simp only [spansBody, spansData, subst_eqb, subst_inst2, subst_mul, subst_frameResidual,
    subst_fstT, subst_sndT, subst_one_local, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_zero]
  let a := fstT (pairT (pairT p (pairT N (pairT d (pairT M z)))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT d (pairT M z))) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT d (pairT M z)) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT d (pairT M z) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hd : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ d := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ pairT M z := (snd_congr h2).eqTrans (snd_pair _ _)
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT a))) ≐ M := (fst_congr h3).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT a))) ≐ z := (snd_congr h3).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hd, hM, hz] using [subst_eqb, subst_inst2, subst_mul, subst_frameResidual]

/-- Equivalence between quantifier-free `spansAllB W p N d M z ≐ one` and `spansSubspace`. -/
theorem spansAllB_iff (W : PTm 2) (p N d M z : PTm n) :
    (Γ ⊢[PRAAx] spansAllB W p N d M z ≐ one) ↔
    (Γ ⊢[PRAAx] spansSubspace W p N d M z) := by
  constructor
  · intro hall
    unfold spansSubspace
    unfold spansAllB at hall
    ipra_enter [hv] with [hall] using [subst_size, subst_inst2, subst_inFrameSpan]
    have h1 := all_elim (spansBody W) hall hv
    let p' := Syn.shift p
    let N' := Syn.shift N
    let d' := Syn.shift d
    let M' := Syn.shift M
    let z' := Syn.shift z
    let lhs := eqb (inst2 W (var 0) z') zero
    let rhs := eqb (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero
    let sz' := size p' N' one
    have hbit : (lt (var 0) sz' :: List.map Fm.shift Γ) ⊢[PRAAx] eqb lhs rhs ≐ one := by
      refine .orE (eqb_cases lhs rhs) ?_ Prf.hyp0
      have hz : ((eqb lhs rhs ≐ zero) :: lt (var 0) sz' :: List.map Fm.shift Γ) ⊢[PRAAx]
          eqb lhs rhs ≐ zero := Prf.hyp0
      exact .botE _ (h1.wk.impE ((spansBody_at W p' N' d' M' z' (var 0)).wk.eqTrans hz))
    have heq := eq_of_eqb hbit
    refine .andI (.impI ?_) (.impI ?_)
    · refine .andI hv.wk ?_
      refine .orE (eqb_cases (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) ?_ (eq_of_eqb Prf.hyp0)
      have hL : ((eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero ≐ zero) ::
          neg (inst2 W (var 0) z' ≐ zero) :: lt (var 0) sz' :: List.map Fm.shift Γ) ⊢[PRAAx]
          eqb (inst2 W (var 0) z') zero ≐ one :=
        heq.wk.wk.eqTrans ((eqb_congr_left (c := zero) Prf.hyp0).eqTrans (eqb_of_eq (.eqRefl zero)))
      exact .botE _ (Prf.hyp0.wk.impE (eq_of_eqb hL))
    · refine .impI ?_
      have hR : (inFrameSpan p' N' d' M' (var 0) :: lt (var 0) sz' :: List.map Fm.shift Γ) ⊢[PRAAx]
          eqb (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero ≐ zero := by
        have h_in : (inFrameSpan p' N' d' M' (var 0) :: lt (var 0) sz' :: List.map Fm.shift Γ) ⊢[PRAAx]
            inFrameSpan p' N' d' M' (var 0) := Prf.hyp0
        have h1' := eqb_of_eq h_in.andE₂
        refine .orE (eqb_cases (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero) Prf.hyp0 ?_
        exact .botE _ (one_ne_zero _ (h1'.wk.eqSymm.eqTrans (eq_of_eqb Prf.hyp0)))
      have hL := heq.wk.eqTrans hR
      exact .botE _ (one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans hL.wk))
  · intro hsp
    unfold spansAllB
    refine all_intro (spansBody W) ?_
    ipra_enter [hv] with [hsp] using [subst_size, subst_inst2, subst_eqb, subst_mul, subst_frameResidual]
    have hs := Prf.allE (var 0) hsp
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot,
      subst_lt, subst_inst2, subst_inFrameSpan,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hs
    have hiff := hs.impE hv
    let p' := Syn.shift p
    let N' := Syn.shift N
    let d' := Syn.shift d
    let M' := Syn.shift M
    let z' := Syn.shift z
    let Δ := lt (var 0) (size p' N' one) :: List.map Fm.shift Γ
    have hbit : Δ ⊢[PRAAx] eqb (eqb (inst2 W (var 0) z') zero)
        (eqb (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero) ≐ one := by
      refine eqb_of_eq ?_
      refine .orE (eqb_cases (inst2 W (var 0) z') zero) ?_ ?_
      · let Δ₁ := (eqb (inst2 W (var 0) z') zero ≐ zero) :: Δ
        have hne : Δ₁ ⊢[PRAAx] neg (inst2 W (var 0) z' ≐ zero) :=
          .impI (one_ne_zero _ ((eqb_of_eq .hyp0).eqSymm.eqTrans Prf.hyp0.wk))
        have hres := (hiff.wk.andE₁.impE hne).andE₂
        have hR0 : Δ₁ ⊢[PRAAx] eqb (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero ≐ zero := by
          refine .orE (eqb_cases (eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) zero) Prf.hyp0 ?_
          exact .botE _ (one_ne_zero _ ((eqb_of_eq hres.wk).eqSymm.eqTrans (eq_of_eqb Prf.hyp0)))
        exact (Prf.hyp0 : Δ₁ ⊢[PRAAx] eqb (inst2 W (var 0) z') zero ≐ zero).eqTrans hR0.eqSymm
      · let Δ₂ := (eqb (inst2 W (var 0) z') zero ≐ one) :: Δ
        have hz := eq_of_eqb (Prf.hyp0 : Δ₂ ⊢[PRAAx] eqb (inst2 W (var 0) z') zero ≐ one)
        have hres_ne : Δ₂ ⊢[PRAAx] neg (mul p' N' N' one (frameResidual p' N' d' M') (var 0) ≐ zero) :=
          .impI ((hiff.wk.wk.andE₂.impE (.andI hv.wk.wk .hyp0)).impE hz.wk)
        have hR0 : Δ₂ ⊢[PRAAx] eqb (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero ≐ zero := by
          refine .orE (eqb_cases (mul p' N' N' one (frameResidual p' N' d' M') (var 0)) zero) Prf.hyp0 ?_
          exact .botE _ (hres_ne.wk.impE (eq_of_eqb Prf.hyp0))
        have hR := (eqb_congr_left (c := zero) hR0).eqTrans (eqb_of_eq (.eqRefl zero))
        exact (Prf.hyp0 : Δ₂ ⊢[PRAAx] eqb (inst2 W (var 0) z') zero ≐ one).eqTrans hR.eqSymm
    exact .impI (one_ne_zero _ (((spansBody_at W p' N' d' M' z' (var 0)).wk.eqTrans hbit.wk).eqSymm.eqTrans .hyp0))

/-! ### Constructive lex-ordered 2D common-splitting basis `twoFlagBasis` -/

private def twoFlagBasisStep (F G : PTm 2) : PTm 3 :=
  let param := var 2
  let p := fstT param
  let N := fstT (sndT param)
  let s := fstT (sndT (sndT param))
  let zF := fstT (sndT (sndT (sndT param)))
  let zG := sndT (sndT (sndT (sndT param)))
  let t := var 0
  let acc := var 1
  let d := fstT acc
  let M := sndT acc
  let i := quo t s
  let j := rem t s
  let a := cellWidth F G p N zF zG i j
  let V := cellFrame F G p N zF zG i j
  pairT (d + a) (horizontal p N d M V)

/-- Cumulative lex-ordered two-flag basis state `⟨d_t, M_t⟩` after processing cells `0, …, t - 1`. -/
def twoFlagBasisIter (F G : PTm 2) (p N s zF zG t : PTm n) : PTm n :=
  ap2 (rec2 (pairT zero zero) (twoFlagBasisStep F G)) t
    (pairT p (pairT N (pairT s (pairT zF zG))))

ipra_subst twoFlagBasisIter

private theorem twoFlagBasisIter_congr {F G : PTm 2} {p N s zF zG t₁ t₂ : PTm n}
    (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] twoFlagBasisIter F G p N s zF zG t₁ ≐ twoFlagBasisIter F G p N s zF zG t₂ := by
  ipra_rw [h] using [subst_twoFlagBasisIter]

private theorem twoFlagBasisIter_zero (F G : PTm 2) (p N s zF zG : PTm n) :
    Γ ⊢[PRAAx] twoFlagBasisIter F G p N s zF zG zero ≐ pairT zero zero := by
  unfold twoFlagBasisIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [subst_pairT, ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

private theorem twoFlagBasisIter_succ (F G : PTm 2) (p N s zF zG t : PTm n) :
    let st := twoFlagBasisIter F G p N s zF zG t
    let d := fstT st
    let M := sndT st
    let i := quo t s
    let j := rem t s
    let a := cellWidth F G p N zF zG i j
    let V := cellFrame F G p N zF zG i j
    Γ ⊢[PRAAx] twoFlagBasisIter F G p N s zF zG (succ t) ≐
      pairT (d + a) (horizontal p N d M V) := by
  unfold twoFlagBasisIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [twoFlagBasisStep, subst_pairT, subst_add, subst_horizontal,
    subst_cellWidth, subst_cellFrame, subst_fstT, subst_sndT,
    subst_quo_local, subst_rem_local, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let param := pairT p (pairT N (pairT s (pairT zF zG)))
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT param ≐ pairT N (pairT s (pairT zF zG)) := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT param) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT s (pairT zF zG) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ s := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ pairT zF zG := (snd_congr h2).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT param))) ≐ zF := (fst_congr h3).eqTrans (fst_pair _ _)
  have hzG : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT param))) ≐ zG := (snd_congr h3).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hs, hzF, hzG] using
    [subst_pairT, subst_add, subst_horizontal, subst_cellWidth, subst_cellFrame,
     subst_quo_local, subst_rem_local]

/-- Full lex-ordered 2D common-splitting basis matrix `P ∈ GL_N(𝔽_p)`. -/
def twoFlagBasis (F G : PTm 2) (p N r s zF zG : PTm n) : PTm n :=
  sndT (twoFlagBasisIter F G p N s zF zG (r * s))

ipra_subst twoFlagBasis [subst_sndT, subst_twoFlagBasisIter, PTm.subst_mul]

/-- Inverse `L = frameInverse p N N P` of `twoFlagBasis`. -/
def twoFlagBasisInv (F G : PTm 2) (p N r s zF zG : PTm n) : PTm n :=
  frameInverse p N N (twoFlagBasis F G p N r s zF zG)

ipra_subst twoFlagBasisInv [subst_frameInverse, subst_twoFlagBasis]

private def colCellPred (F G : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let s := fstT (sndT (sndT a))
  let zF := fstT (sndT (sndT (sndT a)))
  let zG := fstT (sndT (sndT (sndT (sndT a))))
  let c := sndT (sndT (sndT (sndT (sndT a))))
  eqb (monus (succ c) (fstT (twoFlagBasisIter F G p N s zF zG (succ (var 0))))) zero

private def colCellData (p N s zF zG c : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT s (pairT zF (pairT zG c))))) zero

ipra_subst colCellData

/-- Least cell index `t < r * s` whose column interval `[d_t, d_{t+1})` contains `c`. -/
def colCellIdx (F G : PTm 2) (p N r s zF zG c : PTm n) : PTm n :=
  wit (colCellPred F G) (r * s) (colCellData p N s zF zG c)

ipra_subst colCellIdx [wit, subst_colCellData, PTm.subst_mul]

private theorem colCellPred_at (F G : PTm 2) (p N s zF zG c t : PTm n) :
    Γ ⊢[PRAAx] inst2 (colCellPred F G) t (colCellData p N s zF zG c) ≐
      eqb (monus (succ c) (fstT (twoFlagBasisIter F G p N s zF zG (succ t)))) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![t, colCellData p N s zF zG c] (colCellPred F G) ≐ _
  simp only [colCellPred, colCellData, subst_eqb, subst_monus, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, subst_fstT, subst_sndT, subst_twoFlagBasisIter,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let a := fstT (pairT (pairT p (pairT N (pairT s (pairT zF (pairT zG c))))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT s (pairT zF (pairT zG c)))) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT s (pairT zF (pairT zG c))) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT s (pairT zF (pairT zG c)) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ s := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ pairT zF (pairT zG c) := (snd_congr h2).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT a))) ≐ zF := (fst_congr h3).eqTrans (fst_pair _ _)
  have h4 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT a))) ≐ pairT zG c := (snd_congr h3).eqTrans (snd_pair _ _)
  have hzG : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT a)))) ≐ zG := (fst_congr h4).eqTrans (fst_pair _ _)
  have hc : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT a)))) ≐ c := (snd_congr h4).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hs, hzF, hzG, hc] using [subst_eqb, subst_monus, subst_fstT, subst_twoFlagBasisIter]

private theorem rem_horizontal_left_local {p N k A B : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] lt A (size p N k)) :
    Γ ⊢[PRAAx] rem (horizontal p N k A B) (size p N k) ≐ A := by
  unfold horizontal
  have hpos := Common.pos_of_one_le (zero_lt N k hp)
  have h1 : Γ ⊢[PRAAx] rem (A + B * size p N k) (size p N k) ≐ rem A (size p N k) :=
    (congrAp2 remF (congrAdd (.eqRefl A) (mul_comm B (size p N k))) (.eqRefl _)).eqTrans
      (Division.rem_add_mul A (size p N k) B)
  exact h1.eqTrans (rem_of_lt hpos hA)

private theorem twoFlagBasisIter_step_prefix {F G : PTm 2} {p N s zF zG t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hMt : Γ ⊢[PRAAx] lt (sndT (twoFlagBasisIter F G p N s zF zG t))
      (size p N (fstT (twoFlagBasisIter F G p N s zF zG t)))) :
    let st := twoFlagBasisIter F G p N s zF zG t
    let st' := twoFlagBasisIter F G p N s zF zG (succ t)
    Γ ⊢[PRAAx] le (fstT st) (fstT st') ⋏ (rem (sndT st') (size p N (fstT st)) ≐ sndT st) := by
  have hst := twoFlagBasisIter_succ (Γ := Γ) F G p N s zF zG t
  exact .andI
    (le_congr (.eqRefl _) ((fst_congr hst).eqTrans (fst_pair _ _)).eqSymm (le_add_right _ _))
    ((congrAp2 remF ((snd_congr hst).eqTrans (snd_pair _ _)) (.eqRefl _)).eqTrans
      (rem_horizontal_left_local h1 hMt))

private theorem twoFlagBasisIter_lt_qf {F G : PTm 2} {p N r s zF zG t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (ht : Γ ⊢[PRAAx] le t (r * s)) :
    Γ ⊢[PRAAx] lt (sndT (twoFlagBasisIter F G p N s zF zG t))
      (size p N (fstT (twoFlagBasisIter F G p N s zF zG t))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall : Γ ⊢[PRAAx] le t (r * s) ⟶
      lt (sndT (twoFlagBasisIter F G p N s zF zG t))
        (size p N (fstT (twoFlagBasisIter F G p N s zF zG t))) := by
    ipra_induct t using [subst_le, subst_twoFlagBasisIter, subst_fstT, subst_sndT, subst_size]
    · refine .impI ?_
      have hs0 := twoFlagBasisIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG
      have hd0 := (fst_congr hs0).eqTrans (fst_pair zero zero)
      have hM0 := (snd_congr hs0).eqTrans (snd_pair zero zero)
      exact lt_congr hM0.eqSymm (size_congr_k hd0.eqSymm) (zero_lt N zero h1.wk)
    · ipra_step [ih] with [hp, h1, hF, hG]
        using [subst_le, subst_twoFlagBasisIter, subst_fstT, subst_sndT, subst_size]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let r' := Syn.shift r
      let s' := Syn.shift s
      let zF' := Syn.shift zF
      let zG' := Syn.shift zG
      let t' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ t') (r' * s') ::
        (le t' (r' * s') ⟶
          lt (sndT (twoFlagBasisIter F G p' N' s' zF' zG' t'))
            (size p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t')))) ::
        List.map Fm.shift Γ
      have ht_lt : Δ ⊢[PRAAx] lt t' (r' * s') := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt ht_lt)
      have hcell := twoFlag_cell_spec hp.wk hF.wk hG.wk
        (quo_lt_of_lt_mul ht_lt) (rem_lt_of_lt_mul ht_lt)
      have hst := twoFlagBasisIter_succ (Γ := Δ) F G p' N' s' zF' zG' t'
      exact lt_congr ((snd_congr hst).eqTrans (snd_pair _ _)).eqSymm
        (size_congr_k ((fst_congr hst).eqTrans (fst_pair _ _)).eqSymm)
        (horizontal_lt (.eqRefl _) hprev hcell.andE₁)
  exact hall.impE ht

/-- Prefix monotonicity and packed-column nesting `rem M_{t₂} (size p N d_{t₁}) = M_{t₁}`
for all `t₁ ≤ t₂ ≤ r * s`. -/
theorem twoFlagBasisIter_prefix {F G : PTm 2} {p N r s zF zG t₁ t₂ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (h12 : Γ ⊢[PRAAx] le t₁ t₂) (h2 : Γ ⊢[PRAAx] le t₂ (r * s)) :
    let st₁ := twoFlagBasisIter F G p N s zF zG t₁
    let st₂ := twoFlagBasisIter F G p N s zF zG t₂
    Γ ⊢[PRAAx] le (fstT st₁) (fstT st₂) ⋏
      (rem (sndT st₂) (size p N (fstT st₁)) ≐ sndT st₁) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx] le (t₁ + k) (r * s) ⟶
      le (fstT (twoFlagBasisIter F G p N s zF zG t₁))
        (fstT (twoFlagBasisIter F G p N s zF zG (t₁ + k))) ⋏
      (rem (sndT (twoFlagBasisIter F G p N s zF zG (t₁ + k)))
          (size p N (fstT (twoFlagBasisIter F G p N s zF zG t₁))) ≐
        sndT (twoFlagBasisIter F G p N s zF zG t₁)) := fun k => by
    ipra_induct k using [subst_le, subst_add, subst_twoFlagBasisIter, subst_fstT, subst_sndT, subst_size]
    · refine .impI ?_
      have hMt₁ := twoFlagBasisIter_lt_qf hp.wk hF.wk hG.wk
        (le_congr (add_zero (Γ := le (t₁ + zero) (r * s) :: Γ) t₁) (.eqRefl (r * s)) Prf.hyp0)
      ipra_rw [add_zero t₁] using [subst_twoFlagBasisIter, subst_fstT, subst_sndT, subst_size]
      exact .andI (le_refl _) (rem_of_lt (Common.pos_of_one_le (zero_lt N _ h1.wk)) hMt₁)
    · ipra_step [ih] with [hp, h1, hF, hG]
        using [subst_le, subst_add, subst_twoFlagBasisIter, subst_fstT, subst_sndT, subst_size]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let r' := Syn.shift r
      let s' := Syn.shift s
      let zF' := Syn.shift zF
      let zG' := Syn.shift zG
      let t₁' := Syn.shift t₁
      let k' : PTm (n + 1) := var 0
      refine .impI ?_
      have hle_succ : (le (t₁' + succ k') (r' * s') ::
        (le (t₁' + k') (r' * s') ⟶
          le (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t₁'))
            (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (t₁' + k'))) ⋏
          (rem (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (t₁' + k')))
              (size p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t₁'))) ≐
            sndT (twoFlagBasisIter F G p' N' s' zF' zG' t₁'))) ::
        List.map Fm.shift Γ) ⊢[PRAAx] le (t₁' + succ k') (r' * s') := Prf.hyp0
      have ht_lt := lt_of_add_succ_le hle_succ
      have hprev := ih.wk.impE (le_of_lt ht_lt)
      have hMcur := twoFlagBasisIter_lt_qf hp.wk hF.wk hG.wk (le_of_lt ht_lt)
      have hle_new := le_trans hprev.andE₁ (twoFlagBasisIter_step_prefix h1.wk hMcur).andE₁
      have hrem_new := (rem_rem_size hprev.andE₁).eqSymm.eqTrans
        ((congrAp2 remF (twoFlagBasisIter_step_prefix h1.wk hMcur).andE₂ (.eqRefl _)).eqTrans hprev.andE₂)
      exact .andI
        (le_congr (.eqRefl _) (fst_congr (twoFlagBasisIter_congr (add_succ t₁' k'))).eqSymm hle_new)
        ((congrAp2 remF (snd_congr (twoFlagBasisIter_congr (add_succ t₁' k'))) (.eqRefl _)).eqTrans hrem_new)
  have hres := (hall (monus t₂ t₁)).impE (le_congr (eq_add_of_le h12) (.eqRefl (r * s)) h2)
  have hiter := twoFlagBasisIter_congr (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG)
    (eq_add_of_le h12).eqSymm
  exact .andI (le_congr (.eqRefl _) (fst_congr hiter) hres.andE₁)
    ((congrAp2 remF (snd_congr hiter.eqSymm) (.eqRefl _)).eqTrans hres.andE₂)

private theorem twoFlag_row_start_span {F G : PTm 2} {p N r s zF zG i d M : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hrow_span : Γ ⊢[PRAAx] spansSubspace F p N d M (pairT i zF)) :
    Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT zero zG))) := by
  have hFi1 := isFlag_subspace hF hi
  have hG0 := isFlag_subspace hG (zero_le s)
  refine spansSubspace_of_iff ?_ hrow_span
  ipra_enter [hv] with [h1, hG, hFi1, hG0] using [subst_size, subst_inst2, subst_sumData, subst_pairT]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let zF' := Syn.shift zF
  let zG' := Syn.shift zG
  let i' := Syn.shift i
  let zU := sumData p' N' (pairT i' zF') (pairT (pairT (succ i') zF') (pairT zero zG'))
  refine .andI (.impI (sumInd_left_mem h1.wk (interInd_isSubspace hFi1.wk hG0.wk) hv.wk .hyp0)) (.impI ?_)
  have hm : (neg (inst2 (sumInd F (interInd F G)) (var 0) zU ≐ zero) ::
      lt (var 0) (size p' N' one) :: List.map Fm.shift Γ) ⊢[PRAAx]
      neg (inst2 (sumInd F (interInd F G)) (var 0) zU ≐ zero) := Prf.hyp0
  have e := sumInd_elim h1.wk hv.wk hm
  have hI0 := (interInd_ne_zero_iff F G _ _ _).mp e.andE₂.andE₂.andE₂.andE₂
  have hw0 := isFlag_zero hG.wk e.andE₂.andE₁ hI0.andE₂
  have heq := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1.wk e.andE₁).eqSymm.eqTrans
    ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one (.eqRefl _) hw0.eqSymm).eqTrans e.andE₂.andE₂.andE₁)
  exact .impI (e.andE₂.andE₂.andE₂.andE₁.wk.impE ((congrInst2 F heq.wk (.eqRefl _)).eqTrans .hyp0))

private theorem twoFlag_step_disjoint {F G : PTm 2} {p N zF zG i j d M a V : PTm n}
    (hspU₀ : Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))))
    (hdisj_cell : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (sumInd F (interInd F G)) (var 0)
        (Syn.shift (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG)))) ≐ zero) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift M) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
      var 0 ≐ zero) := by
  ipra_enter [hv, hinM, hinV] with [hspU₀, hdisj_cell]
    using [subst_size, subst_inFrameSpan]
  have hU₀_mem := (spansSubspace_iff hspU₀ hv).mpr hinM
  have hq := Prf.allE (var 0) hdisj_cell
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_size,
    subst_inst2, subst_inFrameSpan, subst_sumData, subst_pairT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq
  exact ((hq.impE hv).impE hU₀_mem).impE hinV

private theorem inter_flag_step_sub {F G : PTm 2} {p N s zF zG i j : PTm n}
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] subOf (interInd F G) (interInd F G) p N
      (pairT (pairT (succ i) zF) (pairT j zG)) (pairT (pairT (succ i) zF) (pairT (succ j) zG)) := by
  unfold subOf
  ipra_enter [hw, hmw] with [hG, hj] using [subst_size, subst_inst2, subst_pairT]
  have pp := (interInd_ne_zero_iff F G _ _ _).mp hmw
  exact (interInd_ne_zero_iff F G _ _ _).mpr (.andI pp.andE₁ (subOf_at (isFlag_step hG hj) hw pp.andE₂))

private theorem twoFlag_step_span_fwd {F G : PTm 2} {p N zF zG i j d M a V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hM_lt : Γ ⊢[PRAAx] lt M (size p N d)) (hM_ft : Γ ⊢[PRAAx] frameTest p N d M ≐ one)
    (hspU₀ : Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))))
    (hV_lt : Γ ⊢[PRAAx] lt V (size p N a)) (hV_ft : Γ ⊢[PRAAx] frameTest p N a V ≐ one)
    (hft_sum : Γ ⊢[PRAAx] frameTest p N (d + a) (horizontal p N d M V) ≐ one)
    {v : PTm n} (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 (sumInd (sumInd F (interInd F G)) spanInd) v
      (sumData p N (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG)))
        (spanData p N a V)) ≐ zero)) :
    Γ ⊢[PRAAx] inFrameSpan p N (d + a) (horizontal p N d M V) v := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hMhor_lt := horizontal_lt (.eqRefl (d + a)) hM_lt hV_lt
  have e := sumInd_elim h1 hv hmem
  have hinM := (spansSubspace_iff hspU₀ e.andE₁).mp e.andE₂.andE₂.andE₂.andE₁
  obtain ⟨c₁, _, hm₁⟩ := (inFrameSpan_iff_coord hp.andE₁ hM_lt hM_ft e.andE₁).mp hinM
  have hresV := (spanInd_ne_zero_iff_local p N a V _).mp e.andE₂.andE₂.andE₂.andE₂
  obtain ⟨c₂, _, hm₂⟩ := (inFrameSpan_iff_coord hp.andE₁ hV_lt hV_ft e.andE₂.andE₁).mp
    (.andI e.andE₂.andE₁ hresV)
  have hmul_eq : Γ ⊢[PRAAx] mul p N (d + a) one (horizontal p N d M V) (vertical p d a one c₁ c₂) ≐ v :=
    (mul_horizontal_vertical one V c₁ c₂ h1 (.eqRefl (d + a)) hM_lt).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N one hm₁ hm₂).eqTrans
        e.andE₂.andE₂.andE₁)
  exact (inFrameSpan_iff_coord hp.andE₁ hMhor_lt hft_sum hv).mpr
    ⟨vertical p d a one c₁ c₂, vertical_lt one c₁ c₂ h1 (.eqRefl (d + a)), hmul_eq⟩

private theorem twoFlag_step_span_bwd {F G : PTm 2} {p N r s zF zG i j d M a V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hM_lt : Γ ⊢[PRAAx] lt M (size p N d)) (hM_ft : Γ ⊢[PRAAx] frameTest p N d M ≐ one)
    (hspU₀ : Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))))
    (hV_lt : Γ ⊢[PRAAx] lt V (size p N a))
    (hV_cols : Γ ⊢[PRAAx] colsInSubspace (interInd F G) p N a V (pairT (pairT (succ i) zF) (pairT (succ j) zG)))
    (hft_sum : Γ ⊢[PRAAx] frameTest p N (d + a) (horizontal p N d M V) ≐ one)
    {v : PTm n} (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hin_h : Γ ⊢[PRAAx] inFrameSpan p N (d + a) (horizontal p N d M V) v) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd F (interInd F G)) v
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT (succ j) zG))) ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hI11_sub := interInd_isSubspace (isFlag_subspace hF hi) (isFlag_subspace hG hj)
  have hU₁_sub := sumInd_isSubspace h1 (isFlag_subspace hF (le_of_lt hi)) hI11_sub
  have hMhor_lt := horizontal_lt (.eqRefl (d + a)) hM_lt hV_lt
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁ hMhor_lt hft_sum hv).mp hin_h
  have hvp := vertical_parts h1 (.eqRefl (d + a)) hc
  let c₁ := upperPart p d a one c
  let c₂ := lowerPart p d a one c
  have hsum_eq : Γ ⊢[PRAAx] add p N one (mul p N d one M c₁) (mul p N a one V c₂) ≐ v :=
    (mul_horizontal_vertical one V c₁ c₂ h1 (.eqRefl (d + a)) hM_lt).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N (d + a) one
        (.eqRefl (horizontal p N d M V)) hvp).eqTrans hmc)
  have hm1_lt : Γ ⊢[PRAAx] lt (mul p N d one M c₁) (size p N one) := mul_lt N d one M c₁ h1
  have hm2_lt : Γ ⊢[PRAAx] lt (mul p N a one V c₂) (size p N one) := mul_lt N a one V c₂ h1
  have hin1 := (inFrameSpan_iff_coord hp.andE₁ hM_lt hM_ft hm1_lt).mpr
    ⟨c₁, upperPart_lt d a one c h1, .eqRefl _⟩
  have hm1_U₀ := (spansSubspace_iff hspU₀ hm1_lt).mpr hin1
  have e1 := sumInd_elim h1 hm1_lt hm1_U₀
  have hI10_11 := inter_flag_step_sub (F := F) (zF := zF) (i := i) hG hj
  have hm1_U₁ := isSubspace_add hU₁_sub e1.andE₁
    (sumInd_left_mem h1 hI11_sub e1.andE₁ e1.andE₂.andE₂.andE₂.andE₁)
    e1.andE₂.andE₁
    (sumInd_right_mem h1 (isFlag_subspace hF (le_of_lt hi)) e1.andE₂.andE₁
      (subOf_at hI10_11 e1.andE₂.andE₁ e1.andE₂.andE₂.andE₂.andE₂))
  have hm1_U₁' : Γ ⊢[PRAAx] neg (inst2 (sumInd F (interInd F G)) (mul p N d one M c₁)
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT (succ j) zG))) ≐ zero) :=
    .impI (hm1_U₁.wk.impE ((congrInst2 (sumInd F (interInd F G)) e1.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))
  have hm2_I₁₁ := subspace_mul_mem hp.andE₁ hI11_sub hV_lt hV_cols (lowerPart_lt d a one c h1)
  have hm2_U₁ := sumInd_right_mem h1 (isFlag_subspace hF (le_of_lt hi)) hm2_lt hm2_I₁₁
  have htot := isSubspace_add hU₁_sub hm1_lt hm1_U₁' hm2_lt hm2_U₁
  exact .impI (htot.wk.impE ((congrInst2 (sumInd F (interInd F G)) hsum_eq.wk (.eqRefl _)).eqTrans .hyp0))

private theorem twoFlag_step_span_combine {F G : PTm 2} {p N r s zF zG i j d M a V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hM_lt : Γ ⊢[PRAAx] lt M (size p N d)) (hM_ft : Γ ⊢[PRAAx] frameTest p N d M ≐ one)
    (hspU₀ : Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))))
    (hV_lt : Γ ⊢[PRAAx] lt V (size p N a)) (hV_ft : Γ ⊢[PRAAx] frameTest p N a V ≐ one)
    (hV_cols : Γ ⊢[PRAAx] colsInSubspace (interInd F G) p N a V (pairT (pairT (succ i) zF) (pairT (succ j) zG)))
    (hV_cover : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (sumInd F (interInd F G)) (var 0)
        (Syn.shift (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT (succ j) zG)))) ≐ zero) ⟶
      neg (inst2 (sumInd (sumInd F (interInd F G)) spanInd) (var 0)
        (sumData (Syn.shift p) (Syn.shift N)
          (Syn.shift (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))))
          (spanData (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V))) ≐ zero)))
    (hft_sum : Γ ⊢[PRAAx] frameTest p N (d + a) (horizontal p N d M V) ≐ one) :
    Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N (d + a) (horizontal p N d M V)
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT (succ j) zG))) := by
  unfold spansSubspace
  ipra_enter [hv] with [hp, hF, hG, hi, hj, hM_lt, hM_ft, hspU₀, hV_lt, hV_ft, hV_cols, hV_cover, hft_sum]
    using [subst_size, subst_inst2, subst_inFrameSpan, subst_sumData, subst_pairT]
  have hq := Prf.allE (var 0) hV_cover
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_size,
    subst_inst2, subst_sumData, subst_spanData, subst_pairT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq
  exact .andI
    (.impI (twoFlag_step_span_fwd hp.wk hM_lt.wk hM_ft.wk hspU₀.wk hV_lt.wk hV_ft.wk hft_sum.wk hv.wk
      ((hq.wk.impE hv.wk).impE .hyp0)))
    (.impI (twoFlag_step_span_bwd hp.wk hF.wk hG.wk hi.wk hj.wk hM_lt.wk hM_ft.wk hspU₀.wk hV_lt.wk hV_cols.wk hft_sum.wk hv.wk .hyp0))

private theorem twoFlag_row_end_span {F G : PTm 2} {p N r s zF zG i d M : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hsp : Γ ⊢[PRAAx] spansSubspace (sumInd F (interInd F G)) p N d M
      (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT s zG)))) :
    Γ ⊢[PRAAx] spansSubspace F p N d M (pairT (succ i) zF) := by
  refine spansSubspace_of_iff (subOf_congr_eq ?_ ?_) hsp
  · unfold subOf
    ipra_enter [hv, hm] with [h1, hF, hi] using [subst_size, subst_inst2, subst_sumData, subst_pairT]
    have e := sumInd_elim h1 hv hm
    have hI := (interInd_ne_zero_iff F G _ _ _).mp e.andE₂.andE₂.andE₂.andE₂
    have hF1 := isSubspace_add (isFlag_subspace hF hi)
      e.andE₁ (subOf_at (isFlag_step hF hi) e.andE₁ e.andE₂.andE₂.andE₂.andE₁)
      e.andE₂.andE₁ hI.andE₁
    exact .impI (hF1.wk.impE ((congrInst2 F e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))
  · unfold subOf
    ipra_enter [hv, hm] with [h1, hF, hG, hi] using [subst_size, subst_inst2, subst_sumData, subst_pairT]
    have hI := (interInd_ne_zero_iff F G _ _ _).mpr (.andI hm (isFlag_top hG hv))
    exact sumInd_right_mem h1 (isFlag_subspace hF (le_of_lt hi)) hv hI

/-- Step invariant inside row `i < r`: for `0 < s` and `j ≤ s`, the cumulative state at
`t = lexIdx s i j` is a split frame spanning `F_i + (F_{i+1} ∩ G_j)` with width satisfying
`d_t + D(i, j) = dim(F_i) + D(i+1, j)`. -/
theorem twoFlagBasis_step_inv {F G : PTm 2} {p N r s zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] le j s)
    (hrow_dim : Γ ⊢[PRAAx] fstT (twoFlagBasisIter F G p N s zF zG (i * s)) ≐
      subspaceDim F p N (pairT i zF))
    (hrow_ft : Γ ⊢[PRAAx] frameTest p N (fstT (twoFlagBasisIter F G p N s zF zG (i * s)))
      (sndT (twoFlagBasisIter F G p N s zF zG (i * s))) ≐ one)
    (hrow_span : Γ ⊢[PRAAx] spansSubspace F p N
      (fstT (twoFlagBasisIter F G p N s zF zG (i * s)))
      (sndT (twoFlagBasisIter F G p N s zF zG (i * s))) (pairT i zF)) :
    let t := lexIdx s i j
    let st := twoFlagBasisIter F G p N s zF zG t
    let d := fstT st
    let M := sndT st
    let zU := sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j zG))
    Γ ⊢[PRAAx] (d + subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j zG)) ≐
        subspaceDim F p N (pairT i zF) +
          subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT j zG))) ⋏
      lt M (size p N d) ⋏
      (frameTest p N d M ≐ one) ⋏
      spansSubspace (sumInd F (interInd F G)) p N d M zU := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hqf : ∀ (j₀ : PTm n), Γ ⊢[PRAAx] le j₀ s ⟶
      (fstT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)) +
          subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j₀ zG)) ≐
        subspaceDim F p N (pairT i zF) +
          subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT j₀ zG))) ⋏
      lt (sndT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)))
        (size p N (fstT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)))) ⋏
      (frameTest p N (fstT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)))
        (sndT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀))) ≐ one) ⋏
      (spansAllB (sumInd F (interInd F G)) p N
        (fstT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)))
        (sndT (twoFlagBasisIter F G p N s zF zG (lexIdx s i j₀)))
        (sumData p N (pairT i zF) (pairT (pairT (succ i) zF) (pairT j₀ zG))) ≐ one) := fun j₀ => by
    ipra_induct j₀ using [subst_le, subst_lexIdx, subst_twoFlagBasisIter, subst_fstT, subst_sndT,
      subst_subspaceDim, subst_size, subst_frameTest, subst_spansAllB, subst_sumData, subst_pairT,
      subst_add]
    · refine .impI ?_
      have hFi := isFlag_subspace hF (le_of_lt hi)
      have hFi1 := isFlag_subspace hF hi
      have hG0 := isFlag_subspace hG (zero_le s)
      have hD00 : Γ ⊢[PRAAx] subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT zero zG)) ≐ zero :=
        (twoFlagDimTable_at F G p N zF zG i zero).eqSymm.eqTrans
          (by
            have hzt := twoFlag_gridZeroTop hp hF hG
            have hq := Prf.allE i hzt
            simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
              ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] at hq
            exact hq.impE (le_of_lt hi))
      have hD10 : Γ ⊢[PRAAx] subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT zero zG)) ≐ zero :=
        (twoFlagDimTable_at F G p N zF zG (succ i) zero).eqSymm.eqTrans
          (by
            have hzt := twoFlag_gridZeroTop hp hF hG
            have hq := Prf.allE (succ i) hzt
            simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
              ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] at hq
            exact hq.impE hi)
      have hiter0 := twoFlagBasisIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG)
        (add_zero (i * s))
      have hM0_lt := twoFlagBasisIter_lt_qf hp hF hG (mul_le_mul_right s (le_of_lt hi))
      have hspU0 := twoFlag_row_start_span h1 hF hG hi hrow_span
      have hdim0 := (congrAdd (fst_congr hiter0) hD00).eqTrans
        ((add_zero _).eqTrans (hrow_dim.eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hD10.eqSymm))))
      have hMlt0 := lt_congr (snd_congr hiter0).eqSymm (size_congr_k (fst_congr hiter0).eqSymm) hM0_lt
      have hft0 := (frameTest_congr_both (fst_congr hiter0) (snd_congr hiter0)).eqTrans hrow_ft
      have hsp0 := (spansAllB_iff _ _ _ _ _ _).mpr
        (spansSubspace_congr (fst_congr hiter0).eqSymm (snd_congr hiter0).eqSymm hspU0)
      exact .andI hdim0.wk (.andI hMlt0.wk (.andI hft0.wk hsp0.wk))
    · ipra_step [ih] with [hp, h1, hF, hG, hi]
        using [subst_le, subst_lexIdx, subst_twoFlagBasisIter, subst_fstT, subst_sndT,
          subst_subspaceDim, subst_size, subst_frameTest, subst_spansAllB, subst_sumData, subst_pairT,
          subst_add]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let s' := Syn.shift s
      let zF' := Syn.shift zF
      let zG' := Syn.shift zG
      let i' := Syn.shift i
      let j' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ j') s' ::
        (le j' s' ⟶
          (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')) +
              subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT j' zG')) ≐
            subspaceDim F p' N' (pairT i' zF') +
              subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT j' zG'))) ⋏
          lt (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')))
            (size p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')))) ⋏
          (frameTest p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')))
            (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j'))) ≐ one) ⋏
          (spansAllB (sumInd F (interInd F G)) p' N'
            (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')))
            (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j')))
            (sumData p' N' (pairT i' zF') (pairT (pairT (succ i') zF') (pairT j' zG'))) ≐ one)) ::
        List.map Fm.shift Γ
      have hj_lt : Δ ⊢[PRAAx] lt j' s' := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt hj_lt)
      have hdm := lexIdx_div_mod (c := s') (i := i') (j := j') hj_lt
      have hcell := twoFlag_cell_spec hp.wk hF.wk hG.wk hi.wk hj_lt
      have hstep := twoFlagBasisIter_succ (Γ := Δ) F G p' N' s' zF' zG' (lexIdx s' i' j')
      let d := fstT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j'))
      let M := sndT (twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' j'))
      let a := cellWidth F G p' N' zF' zG' i' j'
      let V := cellFrame F G p' N' zF' zG' i' j'
      let zU₀ := sumData p' N' (pairT i' zF') (pairT (pairT (succ i') zF') (pairT j' zG'))
      let zU₁ := sumData p' N' (pairT i' zF') (pairT (pairT (succ i') zF') (pairT (succ j') zG'))
      have hstep_rw : Δ ⊢[PRAAx]
          pairT (d + cellWidth F G p' N' zF' zG' (quo (lexIdx s' i' j') s') (rem (lexIdx s' i' j') s'))
            (horizontal p' N' d M (cellFrame F G p' N' zF' zG' (quo (lexIdx s' i' j') s') (rem (lexIdx s' i' j') s'))) ≐
          pairT (d + a) (horizontal p' N' d M V) := by
        ipra_rw [hdm.andE₁, hdm.andE₂] using [subst_pairT, subst_add, subst_horizontal, subst_cellWidth, subst_cellFrame]
      have hiter_eq : Δ ⊢[PRAAx]
          twoFlagBasisIter F G p' N' s' zF' zG' (lexIdx s' i' (succ j')) ≐
          pairT (d + a) (horizontal p' N' d M V) :=
        (twoFlagBasisIter_congr (F := F) (G := G) (p := p') (N := N') (s := s')
          (zF := zF') (zG := zG') (add_succ (i' * s') j')).eqTrans (hstep.eqTrans hstep_rw)
      have hd_eq := (fst_congr hiter_eq).eqTrans (fst_pair _ _)
      have hM_eq := (snd_congr hiter_eq).eqTrans (snd_pair _ _)
      -- Width identity: (d + a) + D(i,j+1) = dim(F_i) + D(i+1,j+1)
      have hD_cancel : Δ ⊢[PRAAx] (d + a) +
            subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT (succ j') zG')) ≐
          subspaceDim F p' N' (pairT i' zF') +
            subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT (succ j') zG')) := by
        refine add_right_cancel_local (c := subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT j' zG'))) ?_
        have hL := (congrAdd (add_assoc d a _) (.eqRefl _)).eqTrans
          ((add_assoc d (a + _) _).eqTrans
            ((congrAdd (.eqRefl d) hcell.andE₂.andE₂.andE₂.andE₁).eqTrans
              ((congrAdd (.eqRefl d) (add_comm _ _)).eqTrans
                ((add_assoc d _ _).eqSymm.eqTrans (congrAdd hprev.andE₁ (.eqRefl _))))))
        exact hL.eqTrans ((add_assoc _ _ _).eqTrans
          ((congrAdd (.eqRefl _) (add_comm _ _)).eqTrans (add_assoc _ _ _).eqSymm))
      have hdim_new := (congrAdd hd_eq (.eqRefl _)).eqTrans hD_cancel
      -- Frame bound & independence via directSum_frame_of_disjoint
      have hM_lt_new := lt_congr hM_eq.eqSymm (size_congr_k hd_eq.eqSymm)
        (horizontal_lt (.eqRefl (d + a)) hprev.andE₂.andE₁ hcell.andE₁)
      have hspU₀ := (spansAllB_iff _ _ _ _ _ _).mp hprev.andE₂.andE₂.andE₂
      have hdisj := twoFlag_step_disjoint hspU₀ hcell.andE₂.andE₂.andE₂.andE₂.andE₁
      have hft_sum := directSum_frame_of_disjoint hp.wk hprev.andE₂.andE₁ hprev.andE₂.andE₂.andE₁
        hcell.andE₁ hcell.andE₂.andE₁ hdisj
      have hft_new := (frameTest_congr_both hd_eq hM_eq).eqTrans hft_sum
      -- Span U₁ = U₀ + im(V)
      have hspU₁ := twoFlag_step_span_combine hp.wk hF.wk hG.wk hi.wk hj_lt
        hprev.andE₂.andE₁ hprev.andE₂.andE₂.andE₁ hspU₀
        hcell.andE₁ hcell.andE₂.andE₁ hcell.andE₂.andE₂.andE₁
        hcell.andE₂.andE₂.andE₂.andE₂.andE₂ hft_sum
      have hsp_new := (spansAllB_iff _ _ _ _ _ _).mpr
        (spansSubspace_congr hd_eq.eqSymm hM_eq.eqSymm hspU₁)
      exact .andI hdim_new (.andI hM_lt_new (.andI hft_new hsp_new))
  have hres := (hqf j).impE hj
  exact .andI hres.andE₁ (.andI hres.andE₂.andE₁ (.andI hres.andE₂.andE₂.andE₁
    ((spansAllB_iff _ _ _ _ _ _).mp hres.andE₂.andE₂.andE₂)))

/-- Row-prefix invariant: for all `i ≤ r`, `(d_{i*s}, M_{i*s})` has width `dim(F_i)`,
is a split frame spanning `F_i`, and is a prefix of `twoFlagBasis`. -/
theorem twoFlagBasis_row_prefix_spans {F G : PTm 2} {p N r s zF zG i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] le i r) :
    let st := twoFlagBasisIter F G p N s zF zG (i * s)
    let d := fstT st
    let M := sndT st
    Γ ⊢[PRAAx] (d ≐ subspaceDim F p N (pairT i zF)) ⋏
      lt M (size p N d) ⋏
      (frameTest p N d M ≐ one) ⋏
      spansSubspace F p N d M (pairT i zF) ⋏
      (rem (twoFlagBasis F G p N r s zF zG) (size p N d) ≐ M) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hqf : ∀ (i₀ : PTm n), Γ ⊢[PRAAx] le i₀ r ⟶
      (fstT (twoFlagBasisIter F G p N s zF zG (i₀ * s)) ≐ subspaceDim F p N (pairT i₀ zF)) ⋏
      lt (sndT (twoFlagBasisIter F G p N s zF zG (i₀ * s)))
        (size p N (fstT (twoFlagBasisIter F G p N s zF zG (i₀ * s)))) ⋏
      (frameTest p N (fstT (twoFlagBasisIter F G p N s zF zG (i₀ * s)))
        (sndT (twoFlagBasisIter F G p N s zF zG (i₀ * s))) ≐ one) ⋏
      (spansAllB F p N (fstT (twoFlagBasisIter F G p N s zF zG (i₀ * s)))
        (sndT (twoFlagBasisIter F G p N s zF zG (i₀ * s))) (pairT i₀ zF) ≐ one) := fun i₀ => by
    ipra_induct i₀ using [subst_le, subst_twoFlagBasisIter, PTm.subst_mul, subst_fstT, subst_sndT,
      subst_subspaceDim, subst_size, subst_frameTest, subst_spansAllB, subst_pairT]
    · refine .impI ?_
      have hiter0 := twoFlagBasisIter_congr (Γ := le zero r :: Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG)
        (zero_mul s)
      have hs0 := twoFlagBasisIter_zero (Γ := le zero r :: Γ) F G p N s zF zG
      have hd0 := (fst_congr (hiter0.eqTrans hs0)).eqTrans (fst_pair zero zero)
      have hM0 := (snd_congr (hiter0.eqTrans hs0)).eqTrans (snd_pair zero zero)
      have hdz : (le zero r :: Γ) ⊢[PRAAx] subspaceDim F p N (pairT zero zF) ≐ zero :=
        isFlag_dim_zero hp.wk hF.wk
      have b0 := subspaceBasis_spec (Γ := le zero r :: Γ) hp.wk (isFlag_subspace hF.wk (zero_le r))
      have hBz := eq_zero_of_lt_one (lt_congr (.eqRefl _) ((size_congr_k hdz).eqTrans (size_zero_eq_one p N)) b0.andE₂.andE₁)
      have hsp0 := (spansAllB_iff _ _ _ _ _ _).mpr
        (spansSubspace_congr hd0.eqSymm hM0.eqSymm (spansSubspace_congr hdz hBz b0.andE₂.andE₂.andE₂.andE₂))
      exact .andI (hd0.eqTrans hdz.eqSymm)
        (.andI (lt_congr hM0.eqSymm (size_congr_k hd0.eqSymm) (zero_lt N zero h1.wk))
          (.andI ((frameTest_congr_both hd0 hM0).eqTrans (frameTest_zero _ _ h1.wk)) hsp0))
    · ipra_step [ih] with [hp, h1, hF, hG]
        using [subst_le, subst_twoFlagBasisIter, PTm.subst_mul, subst_fstT, subst_sndT,
          subst_subspaceDim, subst_size, subst_frameTest, subst_spansAllB, subst_pairT]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let r' := Syn.shift r
      let s' := Syn.shift s
      let zF' := Syn.shift zF
      let zG' := Syn.shift zG
      let i' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ i') r' ::
        (le i' r' ⟶
          (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s')) ≐ subspaceDim F p' N' (pairT i' zF')) ⋏
          lt (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s')))
            (size p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s')))) ⋏
          (frameTest p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s')))
            (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s'))) ≐ one) ⋏
          (spansAllB F p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s')))
            (sndT (twoFlagBasisIter F G p' N' s' zF' zG' (i' * s'))) (pairT i' zF') ≐ one)) ::
        List.map Fm.shift Γ
      have hi_lt : Δ ⊢[PRAAx] lt i' r' := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt hi_lt)
      have hrow_sp := (spansAllB_iff _ _ _ _ _ _).mp hprev.andE₂.andE₂.andE₂
      have hstep := twoFlagBasis_step_inv hp.wk hF.wk hG.wk hi_lt (le_refl s')
        hprev.andE₁ hprev.andE₂.andE₂.andE₁ hrow_sp
      have hmul_eq : Δ ⊢[PRAAx] lexIdx s' i' s' ≐ succ i' * s' := by
        unfold lexIdx
        exact (congrAdd (mul_comm i' s') (.eqRefl s')).eqTrans
          ((add_comm _ _).eqTrans ((congrAdd (.eqRefl s') (mul_comm s' i')).eqTrans
            ((add_comm s' (i' * s')).eqTrans (succ_mul i' s').eqSymm)))
      have hiter_eq := twoFlagBasisIter_congr (F := F) (G := G) (p := p') (N := N') (s := s') (zF := zF') (zG := zG') hmul_eq
      have hD_is := (twoFlagDimTable_at F G p' N' zF' zG' i' s').eqSymm.eqTrans
        (twoFlag_dimTable_right_edge hp.wk hF.wk hG.wk (le_of_lt hi_lt))
      have hD_i1s := (twoFlagDimTable_at F G p' N' zF' zG' (succ i') s').eqSymm.eqTrans
        (twoFlag_dimTable_right_edge hp.wk hF.wk hG.wk hi_lt)
      have hd_next : Δ ⊢[PRAAx] fstT (twoFlagBasisIter F G p' N' s' zF' zG' (succ i' * s')) ≐
          subspaceDim F p' N' (pairT (succ i') zF') :=
        add_right_cancel_local (c := subspaceDim F p' N' (pairT i' zF'))
          ((congrAdd (fst_congr hiter_eq).eqSymm hD_is.eqSymm).eqTrans
            (hstep.andE₁.eqTrans ((congrAdd (.eqRefl _) hD_i1s).eqTrans (add_comm _ _))))
      have hM_lt_next := lt_congr (snd_congr hiter_eq) (size_congr_k (fst_congr hiter_eq)) hstep.andE₂.andE₁
      have hft_next := (frameTest_congr_both (fst_congr hiter_eq).eqSymm (snd_congr hiter_eq).eqSymm).eqTrans hstep.andE₂.andE₂.andE₁
      have hsp_eq := twoFlag_row_end_span h1.wk hF.wk hG.wk hi_lt hstep.andE₂.andE₂.andE₂
      have hsp_next := (spansAllB_iff _ _ _ _ _ _).mpr
        (spansSubspace_congr (fst_congr hiter_eq) (snd_congr hiter_eq) hsp_eq)
      exact .andI hd_next (.andI hM_lt_next (.andI hft_next hsp_next))
  have hres := (hqf i).impE hi
  have hpref := twoFlagBasisIter_prefix hp hF hG (mul_le_mul_right s hi) (le_refl (r * s))
  exact .andI hres.andE₁ (.andI hres.andE₂.andE₁ (.andI hres.andE₂.andE₂.andE₁
    (.andI ((spansAllB_iff _ _ _ _ _ _).mp hres.andE₂.andE₂.andE₂) hpref.andE₂)))

/-- Full specification of the concrete lex-ordered 2D common-splitting basis `P ∈ GL_N(𝔽_p)`:
it is invertible with inverse `L = twoFlagBasisInv`, and every column `c` in cell `t`'s
interval `[d_t, d_{t+1})` equals column `c ∸ d_t` of `cellFrame ... (quo t s) (rem t s)`
and lies in `F_{quo t s + 1} ∩ G_{rem t s + 1}`. -/
theorem twoFlagBasis_spec {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx] (fstT (twoFlagBasisIter F G p N s zF zG (r * s)) ≐ N) ⋏
      basisChange p N P L ⋏
      Fm.all (lt (var 0) (Syn.shift (r * s)) ⟶
        Fm.all (le (fstT (twoFlagBasisIter F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1))) (var 0) ⟶
          lt (var 0) (fstT (twoFlagBasisIter F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (succ (var 1)))) ⟶
          let p'' := Syn.shift (Syn.shift p)
          let N'' := Syn.shift (Syn.shift N)
          let s'' := Syn.shift (Syn.shift s)
          let zF'' := Syn.shift (Syn.shift zF)
          let zG'' := Syn.shift (Syn.shift zG)
          let t := var 1
          let c := var 0
          let dt := fstT (twoFlagBasisIter F G p'' N'' s'' zF'' zG'' t)
          let i := quo t s''
          let j := rem t s''
          (colVec p'' N'' (Syn.shift (Syn.shift P)) c ≐
            colVec p'' N'' (cellFrame F G p'' N'' zF'' zG'' i j) (monus c dt)) ⋏
          neg (inst2 (interInd F G) (colVec p'' N'' (Syn.shift (Syn.shift P)) c)
            (pairT (pairT (succ i) zF'') (pairT (succ j) zG'')) ≐ zero))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have htop := twoFlagBasis_row_prefix_spans hp hF hG (le_refl r)
  have hd_N : Γ ⊢[PRAAx] fstT (twoFlagBasisIter F G p N s zF zG (r * s)) ≐ N :=
    htop.andE₁.eqTrans (isFlag_dim_top hp hF)
  have hP_lt : Γ ⊢[PRAAx] lt (twoFlagBasis F G p N r s zF zG) (size p N N) :=
    lt_congr (.eqRefl _) (size_congr_k hd_N) htop.andE₂.andE₁
  have hP_ft : Γ ⊢[PRAAx] frameTest p N N (twoFlagBasis F G p N r s zF zG) ≐ one :=
    (frameTest_congr_both hd_N.eqSymm (.eqRefl _)).eqTrans htop.andE₂.andE₂.andE₁
  have hbc := (basisChange_of_full_frame hp.andE₁ hP_lt hP_ft).andE₁
  refine .andI hd_N (.andI hbc ?_)
  ipra_enter [ht, hdt_le, hc_lt] with [hp, h1, hF, hG, hP_lt]
    using [subst_lt, subst_le, subst_twoFlagBasisIter, subst_fstT, subst_colVec,
      subst_twoFlagBasis, subst_cellFrame, subst_quo_local, subst_rem_local, subst_monus,
      subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_succ]
  let p'' := Syn.shift (Syn.shift p)
  let N'' := Syn.shift (Syn.shift N)
  let r'' := Syn.shift (Syn.shift r)
  let s'' := Syn.shift (Syn.shift s)
  let zF'' := Syn.shift (Syn.shift zF)
  let zG'' := Syn.shift (Syn.shift zG)
  let t : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let st_t := twoFlagBasisIter F G p'' N'' s'' zF'' zG'' t
  let st_t1 := twoFlagBasisIter F G p'' N'' s'' zF'' zG'' (succ t)
  let dt := fstT st_t
  let Mt := sndT st_t
  let i := quo t s''
  let j := rem t s''
  let a := cellWidth F G p'' N'' zF'' zG'' i j
  let V := cellFrame F G p'' N'' zF'' zG'' i j
  have hcell := twoFlag_cell_spec hp hF hG (quo_lt_of_lt_mul ht) (rem_lt_of_lt_mul ht)
  have hMt_lt := twoFlagBasisIter_lt_qf hp hF hG (le_of_lt ht)
  have hpref := twoFlagBasisIter_prefix hp hF hG ht (le_refl (r'' * s''))
  let Δ := lt c (fstT st_t1) :: le dt c :: lt t (r'' * s'') :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hst_eq := twoFlagBasisIter_succ (Γ := Δ) F G p'' N'' s'' zF'' zG'' t
  have hdt1_eq := (fst_congr hst_eq).eqTrans (fst_pair _ _)
  have hMt1_eq := (snd_congr hst_eq).eqTrans (snd_pair _ _)
  have hc_lt_da : Δ ⊢[PRAAx] lt c (dt + a) := lt_congr (.eqRefl c) hdt1_eq hc_lt
  have hcol_pref : Δ ⊢[PRAAx] colVec p'' N'' (twoFlagBasis F G p'' N'' r'' s'' zF'' zG'') c ≐
      colVec p'' N'' (sndT st_t1) c := by
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix (d := fstT st_t1)
      (twoFlagBasis F G p'' N'' r'' s'' zF'' zG'') (pw_one_le h1 N'') hc_lt
    have hrw : Δ ⊢[PRAAx] colVec p'' N'' (rem (twoFlagBasis F G p'' N'' r'' s'' zF'' zG'') (size p'' N'' (fstT st_t1))) c ≐
        colVec p'' N'' (sndT st_t1) c := by
      ipra_rw [hpref.andE₂] using [subst_colVec]
    exact hdp.eqSymm.eqTrans hrw
  have hcol_V : Δ ⊢[PRAAx] colVec p'' N'' (sndT st_t1) c ≐ colVec p'' N'' V (monus c dt) := by
    have hsplit : Δ ⊢[PRAAx] c ≐ dt + monus c dt := eq_add_of_le hdt_le
    have h1' : Δ ⊢[PRAAx] colVec p'' N'' (sndT st_t1) c ≐
        colVec p'' N'' (horizontal p'' N'' dt Mt V) c := by
      ipra_rw [hMt1_eq] using [subst_colVec]
    have h2' : Δ ⊢[PRAAx] colVec p'' N'' (horizontal p'' N'' dt Mt V) c ≐
        colVec p'' N'' (horizontal p'' N'' dt Mt V) (dt + monus c dt) :=
      colVec_congr_idx hsplit
    exact h1'.eqTrans (h2'.eqTrans (colVec_horizontal_right V (monus c dt) h1 hMt_lt))
  have hcol_eq := hcol_pref.eqTrans hcol_V
  have hidx_lt : Δ ⊢[PRAAx] lt (monus c dt) a :=
    Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hdt_le) (.eqRefl (dt + a)) hc_lt_da)
  have hmem_V := colsInSubspace_at hcell.andE₂.andE₂.andE₁ hidx_lt
  exact .andI hcol_eq (.impI (hmem_V.wk.impE ((congrInst2 (interInd F G) hcol_eq.eqSymm.wk (.eqRefl _)).eqTrans .hyp0)))

private theorem colCellIdx_none_le_all {F G : PTm 2} {p N r s zF zG c m : PTm n}
    (hnone : Γ ⊢[PRAAx] exB (colCellPred F G) (r * s) (colCellData p N s zF zG c) ≐ zero) :
    Γ ⊢[PRAAx] le m (r * s) ⟶ le (fstT (twoFlagBasisIter F G p N s zF zG m)) c := by
  ipra_induct m using [subst_le, subst_twoFlagBasisIter, subst_fstT]
  · refine .impI ?_
    have hs0 := twoFlagBasisIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG
    exact le_congr ((fst_congr hs0).eqTrans (fst_pair zero zero)).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih] with [hnone] using [subst_le, subst_twoFlagBasisIter, subst_fstT]
    refine .impI ?_
    let Δ := le (succ (var 0)) (Syn.shift r * Syn.shift s) ::
      (le (var 0) (Syn.shift r * Syn.shift s) ⟶
        le (fstT (twoFlagBasisIter F G (Syn.shift p) (Syn.shift N) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (var 0))) (Syn.shift c)) ::
      List.map Fm.shift Γ
    have hlt_cur : Δ ⊢[PRAAx] lt (var 0) (Syn.shift r * Syn.shift s) := Prf.hyp0
    have hz := ex_none (colCellPred F G) hnone.wk hlt_cur
    have hne0 : Δ ⊢[PRAAx] neg (monus (succ (Syn.shift c))
        (fstT (twoFlagBasisIter F G (Syn.shift p) (Syn.shift N) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (succ (var 0)))) ≐ zero) :=
      .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
        (((colCellPred_at F G (Syn.shift p) (Syn.shift N) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (Syn.shift c) (var 0)).wk.eqTrans
            (eqb_of_eq .hyp0)).eqSymm.eqTrans hz.wk))
    ipra_cases (lt_or_le (Syn.shift c)
        (fstT (twoFlagBasisIter F G (Syn.shift p) (Syn.shift N) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (succ (var 0)))))
      as [h1, h2] with [hne0]
    · exact .botE _ (hne0.impE h1)
    · exact h2

/-- Exact specification of `colCellIdx`: for every `c < N`, `t = colCellIdx ... c < r * s`,
`d_t ≤ c < d_{t+1}`, and column `c` of `twoFlagBasis` lies in `F_{quo t s + 1} ∩ G_{rem t s + 1}`. -/
theorem colCellIdx_spec {F G : PTm 2} {p N r s zF zG c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hc : Γ ⊢[PRAAx] lt c N) :
    let t := colCellIdx F G p N r s zF zG c
    let P := twoFlagBasis F G p N r s zF zG
    let dt := fstT (twoFlagBasisIter F G p N s zF zG t)
    let dt1 := fstT (twoFlagBasisIter F G p N s zF zG (succ t))
    Γ ⊢[PRAAx] lt t (r * s) ⋏ le dt c ⋏ lt c dt1 ⋏
      neg (inst2 (interInd F G) (colVec p N P c)
        (pairT (pairT (succ (quo t s)) zF) (pairT (succ (rem t s)) zG)) ≐ zero) := by
  have spec := twoFlagBasis_spec hp hF hG
  have hd_N := spec.andE₁
  have hex1 : Γ ⊢[PRAAx] exB (colCellPred F G) (r * s) (colCellData p N s zF zG c) ≐ one := by
    refine .orE (ex_cases (colCellPred F G) (r * s) (colCellData p N s zF zG c)) ?_ Prf.hyp0
    have hnone : ((exB (colCellPred F G) (r * s) (colCellData p N s zF zG c) ≐ zero) :: Γ) ⊢[PRAAx]
        exB (colCellPred F G) (r * s) (colCellData p N s zF zG c) ≐ zero := Prf.hyp0
    have hN_le_c := le_congr hd_N.wk (.eqRefl c)
      ((colCellIdx_none_le_all (m := r * s) hnone).impE (le_refl (r * s)))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hc.wk hN_le_c))
  have hwt := ex_elim (colCellPred F G) hex1
  have hlt_t := hwt.andE₁
  have hpred_t := hwt.andE₂
  have hc_lt_dt1 : Γ ⊢[PRAAx] lt c (fstT (twoFlagBasisIter F G p N s zF zG (succ (colCellIdx F G p N r s zF zG c)))) := by
    refine .orE (eqb_cases (monus (succ c) (fstT (twoFlagBasisIter F G p N s zF zG (succ (colCellIdx F G p N r s zF zG c))))) zero)
      ?_ (eq_of_eqb Prf.hyp0)
    exact .botE _ (hpred_t.wk.impE ((colCellPred_at F G p N s zF zG c _).wk.eqTrans Prf.hyp0))
  have hdt_le_c : Γ ⊢[PRAAx] le (fstT (twoFlagBasisIter F G p N s zF zG (colCellIdx F G p N r s zF zG c))) c := by
    ipra_cases (zero_or_succ (colCellIdx F G p N r s zF zG c)) as [ht0, hts] with [hp, hF, hG]
    · have hs0 := twoFlagBasisIter_zero (Γ := (colCellIdx F G p N r s zF zG c ≐ zero) :: Γ) F G p N s zF zG
      have hiter := twoFlagBasisIter_congr (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) ht0
      exact le_congr ((fst_congr (hiter.eqTrans hs0)).eqTrans (fst_pair zero zero)).eqSymm (.eqRefl c) (zero_le c)
    · have hlt_t0 : ((colCellIdx F G p N r s zF zG c ≐ succ (pred (colCellIdx F G p N r s zF zG c))) :: Γ) ⊢[PRAAx]
          lt (pred (colCellIdx F G p N r s zF zG c)) (colCellIdx F G p N r s zF zG c) :=
        le_congr (.eqRefl _) hts.eqSymm (le_refl _)
      have hz := ex_least (colCellPred F G) hlt_t0
      have hne0 : ((colCellIdx F G p N r s zF zG c ≐ succ (pred (colCellIdx F G p N r s zF zG c))) :: Γ) ⊢[PRAAx]
          neg (monus (succ c) (fstT (twoFlagBasisIter F G p N s zF zG (succ (pred (colCellIdx F G p N r s zF zG c))))) ≐ zero) :=
        .impI (one_ne_zero _ (((colCellPred_at F G p N s zF zG c _).wk.eqTrans (eqb_of_eq .hyp0)).eqSymm.eqTrans hz.wk))
      have hge : ((colCellIdx F G p N r s zF zG c ≐ succ (pred (colCellIdx F G p N r s zF zG c))) :: Γ) ⊢[PRAAx]
          le (fstT (twoFlagBasisIter F G p N s zF zG (succ (pred (colCellIdx F G p N r s zF zG c))))) c := by
        ipra_cases (lt_or_le c (fstT (twoFlagBasisIter F G p N s zF zG (succ (pred (colCellIdx F G p N r s zF zG c))))))
          as [h1, h2] with [hne0]
        · exact .botE _ (hne0.impE h1)
        · exact h2
      have hiter := twoFlagBasisIter_congr (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) hts
      exact le_congr (fst_congr hiter).eqSymm (.eqRefl c) hge
  have hq1 := Prf.allE (colCellIdx F G p N r s zF zG c) spec.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_le,
    subst_twoFlagBasisIter, subst_fstT, subst_colVec,
    subst_quo_local, subst_rem_local, subst_inst2, subst_pairT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.up_zero, up_one_local, Syn.subst_inst_shift, Syn.subst_up_shift] at hq1
  have hq2 := Prf.allE c (hq1.impE hlt_t)
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, Fm.subst_bot, subst_lt, subst_le,
    subst_twoFlagBasisIter, subst_fstT, subst_colVec, subst_cellFrame,
    subst_quo_local, subst_rem_local, subst_monus, subst_inst2, subst_pairT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hq2
  exact .andI hlt_t (.andI hdt_le_c (.andI hc_lt_dt1 ((hq2.impE hdt_le_c).impE hc_lt_dt1).andE₂))

/-- Uniqueness of `colCellIdx`: if `t < r * s` and `d_t ≤ c < d_{t+1}`, then `colCellIdx ... c = t`. -/
theorem colCellIdx_eq_of_interval {F G : PTm 2} {p N r s zF zG c t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ht : Γ ⊢[PRAAx] lt t (r * s))
    (hdt_le : Γ ⊢[PRAAx] le (fstT (twoFlagBasisIter F G p N s zF zG t)) c)
    (hc_lt : Γ ⊢[PRAAx] lt c (fstT (twoFlagBasisIter F G p N s zF zG (succ t)))) :
    Γ ⊢[PRAAx] colCellIdx F G p N r s zF zG c ≐ t := by
  have hd_N := (twoFlagBasis_spec hp hF hG).andE₁
  have hpref_top := twoFlagBasisIter_prefix hp hF hG ht (le_refl (r * s))
  have hc_lt_N := lt_of_lt_of_le hc_lt (le_congr (.eqRefl _) hd_N hpref_top.andE₁)
  have hspec := colCellIdx_spec hp hF hG hc_lt_N
  let t₀ := colCellIdx F G p N r s zF zG c
  ipra_cases (lt_or_le t₀ t) as [h1, h2] with [hp, hF, hG, ht, hdt_le, hc_lt, hspec]
  · have hpr := twoFlagBasisIter_prefix hp hF hG h1 (le_of_lt ht)
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hspec.andE₂.andE₂.andE₁ (le_trans hpr.andE₁ hdt_le)))
  · ipra_cases (lt_or_eq_of_le h2) as [h3, heq] with [hp, hF, hG, ht, hdt_le, hc_lt, hspec]
    · have hpr := twoFlagBasisIter_prefix hp hF hG h3 (le_of_lt hspec.andE₁)
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hc_lt (le_trans hpr.andE₁ hspec.andE₂.andE₁)))
    · exact heq.eqSymm

#print axioms twoFlagDimTable_at
#print axioms twoFlag_gridZeroLeft
#print axioms twoFlag_gridZeroTop
#print axioms twoFlag_dimTable_right_edge
#print axioms twoFlag_dimTable_bottom_edge
#print axioms twoFlag_gridSupermod
#print axioms twoFlag_cell_spec
#print axioms cellWidth_eq_cellDim
#print axioms spansAllB_iff
#print axioms twoFlagBasisIter_prefix
#print axioms twoFlagBasis_step_inv
#print axioms twoFlagBasis_row_prefix_spans
#print axioms twoFlagBasis_spec
#print axioms colCellIdx_spec
#print axioms colCellIdx_eq_of_interval

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
