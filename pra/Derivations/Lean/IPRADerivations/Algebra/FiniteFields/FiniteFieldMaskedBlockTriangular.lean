import IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockTriangular
import IPRADerivations.Combinatorics.ParabolicFlags
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Foundations.GridStep
import IPRADerivations.Foundations.FilteredParameters
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! # Masked block-upper-triangular matrices over `𝔽_p` in iPRA

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
extending `FiniteFieldBlockTriangular` and `Combinatorics.ParabolicFlags`:

1. **Section 1 — Row-masked vectors and rectangles over `𝔽_p`** (5 theorems):
   - `rowMaskVecInd_cases`, `rowMaskVecInd_eq_one_iff`, `rowMaskRectInd_eq_one_iff`,
     `rowMaskVec_card`, `rowMaskRect_card`.
2. **Section 2 — Composition block index `blockOf` and masked upper area** (5 theorems):
   - `blockOf_lt`, `blockOf_eq_of_interval`, `blockOf_succ_lt`, `blockOf_succ_ge`,
     `sum_colRowMask_eq_maskedColRows`.
3. **Section 3 — Masked block-upper-triangular matrices & exact `GL` cardinality** (4 theorems):
   - `maskedBlockUpperInd_eq_one_iff`, `maskedBlockUpper_succ_iff`,
     `maskedBlockUpper_gl_card`, `parabolic_gl_card`.
4. **Section 4 — Subgroup closure under transitive masks (`unit`, `mul`, `inv`)** (3 theorems):
   - `maskedBlockUpper_unit`, `maskedBlockUpper_mul`, `maskedBlockUpper_inv`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size size_eq entry subst_entry entry_lt unit subst_unit unit_lt unit_at
   add subst_add add_at add_lt mul subst_mul mul_at dot subst_dot args subst_args factor factor_at
   horizontal subst_horizontal horizontal_left horizontal_right horizontal_lt horizontal_parts horizontal_eq
   vertical subst_vertical vertical_top vertical_bottom vertical_lt vertical_parts vertical_eq
   upperPart subst_upperPart upperPart_at upperPart_lt
   lowerPart subst_lowerPart lowerPart_at lowerPart_lt
   triangular subst_triangular
   frameTest subst_frameTest frameTest_cases frameInverse subst_frameInverse frameInverse_spec
   reverse_inverse zero_lt add_eq mul_eq mul_unit unit_mul mul_assoc mul_zero zero_mul_matrix)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting (frameTest_zero)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_of_left_inv isGL_iff_basisChange
   frameCount subst_frameCount glCount_eq_glOrder
   topLeftBlock botLeftBlock topRightBlock botRightBlock isBlockUpper2
   triangular_mul_triangular triangular_unit triangular_blocks
   blockUpper2_iff_triangular triangular_isGL_iff)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq sum_const_of)
open LeanProofs.IPRA.Common (monus_le_self)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum upperArea upperAreaStep upperAreaStep_at
   compProdGLOrder compGLBody compGLBody_at parabolicStabOrder glOrder subst_glOrder)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (sgB inst2_sgB allB allB_zero allB_succ all_cases all_elim all_intro)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_fst pair_snd pair_eta fst_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_neg pneg_lt)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and entry helpers -/

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem inst2_one_eq (a b : PTm n) :
    inst2 (one : PTm 2) a b = one := by
  simp [inst2, one]

private theorem minus_congr_local {p N a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] minus p N a ≐ minus p N b := by
  ipra_rw [h] using [subst_minus]

private theorem subst_sg_local {k r : ℕ} (σ : Fin k → PTm r) (a : PTm k) :
    Syn.subst σ (sg a) = sg (Syn.subst σ a) := by
  simp [sg, PTm.subst_monus]

private theorem subst_allB_local {k r : ℕ} (σ : Fin k → PTm r) (f : PTm 2) (N x : PTm k) :
    Syn.subst σ (allB f N x) = allB f (Syn.subst σ N) (Syn.subst σ x) := by
  simp [allB, subst_ap2]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem subst_compProdGLOrder_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (Q s x : PTm k) :
    Syn.subst σ (compProdGLOrder w Q s x) = compProdGLOrder w (Syn.subst σ Q) (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compProdGLOrder, subst_ap2, subst_pairT]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem subst_topLeftBlock {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (topLeftBlock p N m t A) = topLeftBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp [topLeftBlock, subst_upperPart, subst_size]

private theorem subst_botLeftBlock {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (botLeftBlock p N m t A) = botLeftBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp [botLeftBlock, subst_lowerPart, subst_size]

private theorem subst_topRightBlock {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (topRightBlock p N m t A) = topRightBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp [topRightBlock, subst_upperPart, subst_size]

private theorem subst_botRightBlock {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (botRightBlock p N m t A) = botRightBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp [botRightBlock, subst_lowerPart, subst_size]

private theorem not_lt_zero_local (a : PTm n) (h : Γ ⊢[PRAAx] lt a zero) : Γ ⊢[PRAAx] Fm.bot :=
  succ_ne_zero (a := a) ((monus_zero (succ a)).eqSymm.eqTrans h)

private theorem lt_succ_self (a : PTm n) : Γ ⊢[PRAAx] lt a (succ a) :=
  Common.lt_succ_of_le (le_refl a)

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  (monus_zero a).eqSymm.eqTrans ((succ_monus_succ a zero).eqSymm.eqTrans h)

private theorem le_not_lt {a b : PTm n} (hle : Γ ⊢[PRAAx] le a b) (hlt : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl b Fm.bot (lt_of_lt_of_le hlt hle)

private theorem succ_le_succ {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (succ a) (succ b) :=
  (succ_monus_succ a b).eqTrans h

private theorem sg_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sg a ≐ sg b :=
  congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)

private theorem eq_zero_of_sg_zero {a : PTm n} (h : Γ ⊢[PRAAx] sg a ≐ zero) :
    Γ ⊢[PRAAx] a ≐ zero := by
  refine .orE (lt_or_le a one) (eq_zero_of_lt_one Prf.hyp0) ?_
  let Δ := le one a :: Γ
  have hpos : Δ ⊢[PRAAx] a ≐ succ (pred a) := Common.pos_of_one_le Prf.hyp0
  exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ ((sg_succ (pred a)).eqSymm.eqTrans ((sg_congr hpos.eqSymm).eqTrans h.wk)))

private theorem eqb_zero_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] eqb a b ≐ zero := by
  refine .orE (Common.eqb_zero_or_one a b) Prf.hyp0 ?_
  exact .botE _ (h.wk.impE (Common.eq_of_eqb Prf.hyp0))

private theorem monus_eq_zero_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus a b ≐ zero := h

private theorem succ_le_of_lt_monus {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] le one (monus a b) := by
  refine .orE (lt_or_le (monus a b) one) ?_ Prf.hyp0
  let Δ := lt (monus a b) one :: Γ
  have hz : Δ ⊢[PRAAx] monus a b ≐ zero := eq_zero_of_lt_one Prf.hyp0
  exact .botE _ (le_not_lt hz h.wk)

private theorem minus_lt_size_local {p m k A : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (minus p (k * m) A) (size p m k) :=
  lt_congr (.eqRefl _) (size_eq p m k).eqSymm (pneg_lt p (k * m) h1 A)

private theorem add_zero_left_local {p m k A : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] add p m k zero A ≐ A :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m k zero A h1).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hA)

private theorem add_minus_add_cancel {p m k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] add p m k (add p m k A B) (minus p (k * m) B) ≐ A := by
  have h1' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_assoc m k A B (minus p (k * m) B) h1
  have h2' := add_eq p m k (.eqRefl A) (padd_neg p (k * m) h1 B)
  exact h1'.eqTrans (h2'.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hA))

private theorem mul_minus_left_local {p m l k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k (minus p (l * m) A) B ≐ minus p (k * m) (mul p m l k A B) := by
  have hz : Γ ⊢[PRAAx] add p m l (minus p (l * m) A) A ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m l (minus p (l * m) A) A h1).eqTrans (padd_neg p (l * m) h1 A)
  have hsum : Γ ⊢[PRAAx] add p m k (mul p m l k (minus p (l * m) A) B) (mul p m l k A B) ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_mul m l k (minus p (l * m) A) A B h1).eqSymm.eqTrans
      ((mul_eq p m l k hz (.eqRefl B)).eqTrans (zero_mul_matrix m l k B h1))
  have hcancel := add_eq p m k hsum (.eqRefl (minus p (k * m) (mul p m l k A B)))
  exact (add_minus_add_cancel h1 (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_lt m l k _ B h1)).eqSymm.eqTrans
    (hcancel.eqTrans (add_zero_left_local h1 (minus_lt_size_local h1)))

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem sg_cases_local (a : PTm n) :
    Γ ⊢[PRAAx] sg a ≐ zero ⋎ sg a ≐ one :=
  Common.sg_zero_or_one a

private theorem size_one_eq_pw (p m : PTm n) :
    Γ ⊢[PRAAx] size p m one ≐ pw p m :=
  (size_eq p m one).eqTrans (congrAp2 powF (one_mul m) (.eqRefl p))

private theorem size_one_rows_eq_pw (p m : PTm n) :
    Γ ⊢[PRAAx] size p one m ≐ pw p m :=
  (size_eq p one m).eqTrans (congrAp2 powF (Common.mul_one_right m) (.eqRefl p))

private theorem size_zero_cols (p m : PTm n) :
    Γ ⊢[PRAAx] size p m zero ≐ one :=
  (size_eq p m zero).eqTrans ((congrAp2 powF (zero_mul m) (.eqRefl p)).eqTrans (pw_zero p))

private theorem size_zero_rows (p k : PTm n) :
    Γ ⊢[PRAAx] size p zero k ≐ one :=
  (size_eq p zero k).eqTrans ((congrAp2 powF (mul_zero k) (.eqRefl p)).eqTrans (pw_zero p))

private theorem size_cols_succ (p m k : PTm n) :
    Γ ⊢[PRAAx] size p m (succ k) ≐ pw p m * size p m k :=
  (size_eq p m (succ k)).eqTrans
    ((congrAp2 powF (succ_mul k m) (.eqRefl p)).eqTrans
      ((pw_add p (k * m) m).eqTrans
        ((mul_comm (pw p (k * m)) (pw p m)).eqTrans
          (congrMul (.eqRefl (pw p m)) (size_eq p m k).eqSymm))))

private theorem size_rows_succ (p m : PTm n) :
    Γ ⊢[PRAAx] size p (succ m) one ≐ p * size p m one :=
  (size_one_eq_pw p (succ m)).eqTrans
    ((pw_succ p m).eqTrans
      ((mul_comm (pw p m) p).eqTrans
        (congrMul (.eqRefl p) (size_one_eq_pw p m).eqSymm)))

private theorem size_pos_succ (p m k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] size p m k ≐ succ (pred (size p m k)) :=
  Common.pos_of_one_le (pw_one_le (pw_one_le h1 m) k)

private theorem size_congr_cols {p m k₁ k₂ : PTm n} (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p m k₁ ≐ size p m k₂ := by
  ipra_rw [hk] using [subst_size]

private theorem size_congr_rows {p m₁ m₂ k : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] size p m₁ k ≐ size p m₂ k := by
  ipra_rw [hm] using [subst_size]

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_size {p N₁ N₂ M r c : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] entry p N₁ M r c ≐ entry p N₂ M r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_row {p N M r₁ r₂ c : PTm n} (h : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] entry p N M r₁ c ≐ entry p N M r₂ c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_col' {p N M r c₁ c₂ : PTm n} (h : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p N M r c₁ ≐ entry p N M r c₂ := by
  ipra_rw [h] using [subst_entry]

private theorem frameTest_congr_mat {p m k M₁ M₂ : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p m k M₁ ≐ frameTest p m k M₂ := by
  ipra_rw [h] using [subst_frameTest]

private theorem compSum_zero (w : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] compSum w zero x ≐ zero :=
  sum_zero w x

private theorem compSum_succ (w : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] compSum w (succ k) x ≐ compSum w k x + inst2 w k x :=
  sum_succ w k x

private theorem compSum_mono_le (w : PTm 2) {a b x : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (compSum w a x) (compSum w b x) := by
  have hsp := sum_split_of_eq w (x := x) (eq_add_of_le hab)
  exact le_congr (.eqRefl _) hsp.eqSymm (le_add_right _ _)

private theorem entry_col_eq_row (p m v r : PTm n) :
    Γ ⊢[PRAAx] entry p m v r zero ≐ entry p one v zero r := by
  unfold entry digit
  have h1 : Γ ⊢[PRAAx] zero * m + r ≐ r :=
    (congrAdd (zero_mul m) (.eqRefl r)).eqTrans (zero_add r)
  have h2 : Γ ⊢[PRAAx] r * one + zero ≐ r :=
    (add_zero (r * one)).eqTrans (Common.mul_one_right r)
  exact (congrAp2 remF (congrAp2 quoF (.eqRefl v) (congrAp2 powF h1 (.eqRefl p))) (.eqRefl p)).eqTrans
    (congrAp2 remF (congrAp2 quoF (.eqRefl v) (congrAp2 powF h2 (.eqRefl p))) (.eqRefl p)).eqSymm

private theorem entry_zero_mat_local {p N r c : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entry p N zero r c ≐ zero := by
  have hpos : Γ ⊢[PRAAx] pw p (c * N + r) ≐ succ (pred (pw p (c * N + r))) :=
    Common.pos_of_one_le (pw_one_le h1 (c * N + r))
  have hq0 : Γ ⊢[PRAAx] quo zero (pw p (c * N + r)) ≐ zero := by
    have h0 : Γ ⊢[PRAAx] zero ≐ zero * pw p (c * N + r) + zero :=
      ((congrAdd (zero_mul _) (.eqRefl zero)).eqTrans (add_zero zero)).eqSymm
    exact (congrAp2 quoF h0 (.eqRefl _)).eqTrans
      (pair_fst hpos (le_congr (.eqRefl (succ zero)) hpos.eqSymm (succ_le_succ (zero_le _))))
  unfold entry digit
  exact (congrAp2 remF hq0 (.eqRefl p)).eqTrans (rem_zero p)

private theorem entry_minus_zero {p m k A r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c k)
    (hz : Γ ⊢[PRAAx] entry p m A r c ≐ zero) :
    Γ ⊢[PRAAx] entry p m (minus p (k * m) A) r c ≐ zero := by
  have hneg := padd_neg p (k * m) h1 A
  have hsum : Γ ⊢[PRAAx] rem (entry p m A r c + entry p m (minus p (k * m) A) r c) p ≐ zero :=
    (add_at A (minus p (k * m) A) h1 hr hc).eqSymm.eqTrans
      ((entry_congr_mat hneg).eqTrans (entry_zero_mat_local h1))
  have hlt := entry_lt m (minus p (k * m) A) r c h1
  exact ((rem_of_lt (Common.pos_of_one_le h1) hlt).eqSymm.eqTrans
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl p))).eqTrans
    ((congrAp2 remF (congrAdd hz.eqSymm (.eqRefl _)) (.eqRefl p)).eqTrans hsum)

private theorem maskTest_eq_one_iff (b e : PTm n) :
    (Γ ⊢[PRAAx] monus one (eqb b zero * sg e) ≐ one) ↔
    (Γ ⊢[PRAAx] (b ≐ zero) ⟶ (e ≐ zero)) := by
  constructor
  · intro hone
    refine .impI ?_
    let Δ := (b ≐ zero) :: Γ
    refine .orE (sg_cases_local e) ?_ ?_
    · exact eq_zero_of_sg_zero Prf.hyp0
    · let Δ1 := (sg e ≐ one) :: Δ
      have hprod : Δ1 ⊢[PRAAx] eqb b zero * sg e ≐ one :=
        (congrMul (eqb_of_eq Prf.hyp1) Prf.hyp0).eqTrans (one_mul one)
      have h0 : Δ1 ⊢[PRAAx] monus one (eqb b zero * sg e) ≐ zero :=
        (congrMonus (.eqRefl one) hprod).eqTrans (monus_self one)
      exact LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hone.wk.wk.eqSymm.eqTrans h0)
  · intro himp
    refine .orE (Common.eqb_zero_or_one b zero) ?_ ?_
    · let Δ0 := (eqb b zero ≐ zero) :: Γ
      have h0 : Δ0 ⊢[PRAAx] eqb b zero * sg e ≐ zero :=
        (congrMul Prf.hyp0 (.eqRefl (sg e))).eqTrans (zero_mul (sg e))
      exact (congrMonus (.eqRefl one) h0).eqTrans (monus_zero one)
    · let Δ1 := (eqb b zero ≐ one) :: Γ
      have he : Δ1 ⊢[PRAAx] e ≐ zero := himp.wk.impE (Common.eq_of_eqb Prf.hyp0)
      have hs0 := (sg_congr he).eqTrans sg_zero
      have h0 := (congrMul Prf.hyp0 hs0).eqTrans (mul_zero one)
      exact (congrMonus (.eqRefl one) h0).eqTrans (monus_zero one)

private theorem maskTest_le_one (b e : PTm n) :
    Γ ⊢[PRAAx] le (monus one (eqb b zero * sg e)) one :=
  monus_le_self _ _

private theorem maskTest_cases (b e : PTm n) :
    Γ ⊢[PRAAx] monus one (eqb b zero * sg e) ≐ zero ⋎
      monus one (eqb b zero * sg e) ≐ one := by
  refine .orE (Common.eqb_zero_or_one b zero) ?_ ?_
  · let Δ0 := (eqb b zero ≐ zero) :: Γ
    have h0 : Δ0 ⊢[PRAAx] eqb b zero * sg e ≐ zero :=
      (congrMul Prf.hyp0 (.eqRefl (sg e))).eqTrans (zero_mul (sg e))
    exact .orI₂ ((congrMonus (.eqRefl one) h0).eqTrans (monus_zero one))
  · let Δ1 := (eqb b zero ≐ one) :: Γ
    refine .orE (sg_cases_local e) ?_ ?_
    · let Δ10 := (sg e ≐ zero) :: Δ1
      have h0 : Δ10 ⊢[PRAAx] eqb b zero * sg e ≐ zero :=
        (congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one)
      exact .orI₂ ((congrMonus (.eqRefl one) h0).eqTrans (monus_zero one))
    · let Δ11 := (sg e ≐ one) :: Δ1
      have h1 : Δ11 ⊢[PRAAx] eqb b zero * sg e ≐ one :=
        (congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)
      exact .orI₁ ((congrMonus (.eqRefl one) h1).eqTrans (monus_self one))

/-! ## Section 1 — Row-masked vectors and rectangles over `𝔽_p` -/

/-- Boolean-value hypothesis for a row mask `R(r, u) ∈ {0, 1}` on `r < m`. -/
def isBoolRowMask (R : PTm 2) (m u : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    inst2 R (var 0) (Syn.shift u) ≐ zero ⋎ inst2 R (var 0) (Syn.shift u) ≐ one)

ipra_subst isBoolRowMask [subst_lt, subst_inst2, subst_one_local]

def rowMaskVecData (p m u : PTm n) : PTm n := pairT (pairT p m) u
def rowMaskRectData (p m t u : PTm n) : PTm n := pairT (pairT p (pairT m t)) u

ipra_subst rowMaskVecData
ipra_subst rowMaskRectData

/-- Entry test `(r, ⟨⟨p, m⟩, ⟨u, v⟩⟩) ↦ 1 ∸ (eqb (R r u) 0 · sg (entry p m v r 0))`. -/
def rowMaskVecEntryBody (R : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := sndT (fstT a)
  let u := fstT (sndT a)
  let v := sndT (sndT a)
  monus one (eqb (inst2 R (var 0) u) zero * sg (entry p m v (var 0) zero))

private theorem rowMaskVecEntryBody_at (R : PTm 2) (p m u v r : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskVecEntryBody R) r (pairT (pairT p m) (pairT u v)) ≐
      monus one (eqb (inst2 R r u) zero * sg (entry p m v r zero)) := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowMaskVecEntryBody R) r (pairT (pairT p m) (pairT u v)) ≐
      monus one (eqb (inst2 R r (fstT (sndT (pairT (pairT p m) (pairT u v))))) zero *
        sg (entry (fstT (fstT (pairT (pairT p m) (pairT u v)))) (sndT (fstT (pairT (pairT p m) (pairT u v))))
          (sndT (sndT (pairT (pairT p m) (pairT u v)))) r zero)) := by
    have hEq : inst2 (rowMaskVecEntryBody R) r (pairT (pairT p m) (pairT u v)) =
      monus one (eqb (inst2 R r (fstT (sndT (pairT (pairT p m) (pairT u v))))) zero *
        sg (entry (fstT (fstT (pairT (pairT p m) (pairT u v)))) (sndT (fstT (pairT (pairT p m) (pairT u v))))
          (sndT (sndT (pairT (pairT p m) (pairT u v)))) r zero)) := by
      rw [inst2_unfold]
      simp only [rowMaskVecEntryBody, subst_inst2, PTm.subst_monus, subst_one_local, subst_eqb,
        PTm.subst_mul, subst_entry, subst_fstT, subst_sndT,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq]; exact .eqRefl _
  have hu : Γ ⊢[PRAAx] fstT (sndT (pairT (pairT p m) (pairT u v))) ≐ u :=
    (fst_congr (snd_pair _ _)).eqTrans (fst_pair u v)
  have hL : Γ ⊢[PRAAx] eqb (inst2 R r (fstT (sndT (pairT (pairT p m) (pairT u v))))) zero ≐ eqb (inst2 R r u) zero :=
    Common.congrEqb (congrInst2 R (.eqRefl r) hu) (.eqRefl zero)
  have hR : Γ ⊢[PRAAx] entry (fstT (fstT (pairT (pairT p m) (pairT u v))))
      (sndT (fstT (pairT (pairT p m) (pairT u v)))) (sndT (sndT (pairT (pairT p m) (pairT u v)))) r zero ≐
      entry p m v r zero := by
    ipra_eval [subst_entry]
  exact h1.eqTrans (congrMonus (.eqRefl one) (congrMul hL (sg_congr hR)))

/-- Indicator `v ↦ allB ... m ⟨⟨p, m⟩, ⟨u, v⟩⟩` for row-masked vectors `v ∈ 𝔽_p^m`. -/
def rowMaskVecInd (R : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := sndT (fstT a)
  let u := sndT a
  allB (rowMaskVecEntryBody R) m (pairT (pairT p m) (pairT u (var 0)))

private theorem rowMaskVecInd_at (R : PTm 2) (p m u v : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskVecInd R) v (rowMaskVecData p m u) ≐
      allB (rowMaskVecEntryBody R) m (pairT (pairT p m) (pairT u v)) := by
  ipra_eval [rowMaskVecInd, rowMaskVecData, subst_allB_local]

/-- Entry test `(r, ⟨⟨⟨p, m⟩, ⟨u, X⟩⟩, c⟩) ↦ 1 ∸ (eqb (R r u) 0 · sg (entry p m X r c))`. -/
def rowMaskRectRowBody (R : PTm 2) : PTm 2 :=
  let q := var 1
  let d := fstT q
  let p := fstT (fstT d)
  let m := sndT (fstT d)
  let u := fstT (sndT d)
  let X := sndT (sndT d)
  let c := sndT q
  monus one (eqb (inst2 R (var 0) u) zero * sg (entry p m X (var 0) c))

private theorem rowMaskRectRowBody_at (R : PTm 2) (p m u X c r : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskRectRowBody R) r (pairT (pairT (pairT p m) (pairT u X)) c) ≐
      monus one (eqb (inst2 R r u) zero * sg (entry p m X r c)) := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowMaskRectRowBody R) r (pairT (pairT (pairT p m) (pairT u X)) c) ≐
      monus one (eqb (inst2 R r (fstT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))) zero *
        sg (entry (fstT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
          (sndT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
          (sndT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c)))) r
          (sndT (pairT (pairT (pairT p m) (pairT u X)) c)))) := by
    have hEq : inst2 (rowMaskRectRowBody R) r (pairT (pairT (pairT p m) (pairT u X)) c) =
      monus one (eqb (inst2 R r (fstT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))) zero *
        sg (entry (fstT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
          (sndT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
          (sndT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c)))) r
          (sndT (pairT (pairT (pairT p m) (pairT u X)) c)))) := by
      rw [inst2_unfold]
      simp only [rowMaskRectRowBody, subst_inst2, PTm.subst_monus, subst_one_local, subst_eqb,
        PTm.subst_mul, subst_entry, subst_fstT, subst_sndT,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq]; exact .eqRefl _
  have hu : Γ ⊢[PRAAx] fstT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))) ≐ u :=
    (fst_congr ((snd_congr (fst_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair u X)
  have hL : Γ ⊢[PRAAx] eqb (inst2 R r (fstT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))) zero ≐
      eqb (inst2 R r u) zero :=
    Common.congrEqb (congrInst2 R (.eqRefl r) hu) (.eqRefl zero)
  have hR : Γ ⊢[PRAAx] entry (fstT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
      (sndT (fstT (fstT (pairT (pairT (pairT p m) (pairT u X)) c))))
      (sndT (sndT (fstT (pairT (pairT (pairT p m) (pairT u X)) c)))) r
      (sndT (pairT (pairT (pairT p m) (pairT u X)) c)) ≐
      entry p m X r c := by
    ipra_eval [subst_entry]
  exact h1.eqTrans (congrMonus (.eqRefl one) (congrMul hL (sg_congr hR)))

/-- Column test `(c, ⟨⟨p, ⟨m, t⟩⟩, ⟨u, X⟩⟩) ↦ allB (rowMaskRectRowBody R) m ⟨⟨⟨p, m⟩, ⟨u, X⟩⟩, c⟩`. -/
def rowMaskRectColBody (R : PTm 2) : PTm 2 :=
  let q := var 1
  let a := fstT q
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let u := sndT a
  let X := sndT q
  allB (rowMaskRectRowBody R) m (pairT (pairT (pairT p m) (pairT u X)) (var 0))

private theorem rowMaskRectColBody_at (R : PTm 2) (p m t u X c : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskRectColBody R) c (pairT (rowMaskRectData p m t u) X) ≐
      allB (rowMaskRectRowBody R) m (pairT (pairT (pairT p m) (pairT u X)) c) := by
  ipra_eval [rowMaskRectColBody, rowMaskRectData, subst_allB_local]

/-- Indicator for row-masked `m × t` matrices over `𝔽_p`. -/
def rowMaskRectInd (R : PTm 2) : PTm 2 :=
  let a := var 1
  let t := sndT (sndT (fstT a))
  allB (rowMaskRectColBody R) t (pairT a (var 0))

private theorem rowMaskRectInd_at (R : PTm 2) (p m t u X : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskRectInd R) X (rowMaskRectData p m t u) ≐
      allB (rowMaskRectColBody R) t (pairT (rowMaskRectData p m t u) X) := by
  ipra_eval [rowMaskRectInd, rowMaskRectData, subst_allB_local]

/-- Predicate that every entry `(r, c)` (`r < m`, `c < t`) in a masked row (`R r u = 0`) vanishes. -/
def isRowMaskedRect (R : PTm 2) (p m t u X : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
      inst2 R (var 1) (Syn.shift (Syn.shift u)) ≐ zero ⟶
      entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift X))
        (var 1) (var 0) ≐ zero))

ipra_subst isRowMaskedRect [subst_lt, subst_inst2, subst_entry, subst_up_shift_raw]

/-- 1. `rowMaskVecInd` takes values in `{0, 1}`. -/
theorem rowMaskVecInd_cases (R : PTm 2) (p m u v : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskVecInd R) v (rowMaskVecData p m u) ≐ zero ⋎
      inst2 (rowMaskVecInd R) v (rowMaskVecData p m u) ≐ one := by
  have hat := rowMaskVecInd_at (Γ := Γ) R p m u v
  exact .orE (all_cases (rowMaskVecEntryBody R) m (pairT (pairT p m) (pairT u v)))
    (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))

/-- 2. Reflection equivalence for `rowMaskVecInd`. -/
theorem rowMaskVecInd_eq_one_iff (R : PTm 2) (p m u v : PTm n) :
    (Γ ⊢[PRAAx] inst2 (rowMaskVecInd R) v (rowMaskVecData p m u) ≐ one) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 R (var 0) (Syn.shift u) ≐ zero ⟶
      entry (Syn.shift p) (Syn.shift m) (Syn.shift v) (var 0) zero ≐ zero)) := by
  have hat := rowMaskVecInd_at (Γ := Γ) R p m u v
  constructor
  · intro hone
    have hall : Γ ⊢[PRAAx] allB (rowMaskVecEntryBody R) m (pairT (pairT p m) (pairT u v)) ≐ one :=
      hat.eqSymm.eqTrans hone
    ipra_enter [hr, hz] with [hall]
      using [subst_lt, subst_inst2, subst_entry, subst_pairT, subst_allB_local]
    let p' := Syn.shift p; let m' := Syn.shift m; let u' := Syn.shift u; let v' := Syn.shift v
    let r : PTm (n + 1) := var 0
    let Δ := (inst2 R r u' ≐ zero) :: lt r m' :: List.map Fm.shift Γ
    have hne := all_elim (rowMaskVecEntryBody R) hall hr
    have hb_eq : Δ ⊢[PRAAx] monus one (eqb (inst2 R r u') zero * sg (entry p' m' v' r zero)) ≐ one := by
      refine .orE (maskTest_cases (inst2 R r u') (entry p' m' v' r zero)) ?_ Prf.hyp0
      exact .botE _ (hne.wk.impE ((rowMaskVecEntryBody_at R p' m' u' v' r).eqTrans Prf.hyp0))
    exact ((maskTest_eq_one_iff _ _).mp hb_eq).impE hz
  · intro hspec
    refine hat.eqTrans (all_intro (rowMaskVecEntryBody R) ?_)
    ipra_enter [hr] with [hspec]
      using [subst_lt, subst_inst2, subst_entry, subst_pairT]
    let p' := Syn.shift p; let m' := Syn.shift m; let u' := Syn.shift u; let v' := Syn.shift v
    let r : PTm (n + 1) := var 0
    have hspec_r := Prf.allE r hspec
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
      Syn.subst_var, Syn.inst, Fin.cases_zero, subst_up_shift_raw,
      subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hspec_r
    let Δ := lt r m' :: List.map Fm.shift Γ
    have hb1 : Δ ⊢[PRAAx] monus one (eqb (inst2 R r u') zero * sg (entry p' m' v' r zero)) ≐ one :=
      (maskTest_eq_one_iff _ _).mpr (hspec_r.impE hr)
    have hval := (rowMaskVecEntryBody_at R p' m' u' v' r).eqTrans hb1
    exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))

/-- 3. Reflection equivalence for `rowMaskRectInd`. -/
theorem rowMaskRectInd_eq_one_iff (R : PTm 2) (p m t u X : PTm n) :
    (Γ ⊢[PRAAx] inst2 (rowMaskRectInd R) X (rowMaskRectData p m t u) ≐ one) ↔
    (Γ ⊢[PRAAx] isRowMaskedRect R p m t u X) := by
  have hat := rowMaskRectInd_at (Γ := Γ) R p m t u X
  constructor
  · intro hone
    have hallc : Γ ⊢[PRAAx] allB (rowMaskRectColBody R) t (pairT (rowMaskRectData p m t u) X) ≐ one :=
      hat.eqSymm.eqTrans hone
    unfold isRowMaskedRect
    ipra_enter [hr, hc, hz] with [hallc]
      using [subst_lt, subst_inst2, subst_entry, subst_pairT, subst_allB_local, subst_rowMaskRectData]
    let p'' := Syn.shift (Syn.shift p); let m'' := Syn.shift (Syn.shift m)
    let u'' := Syn.shift (Syn.shift u); let X'' := Syn.shift (Syn.shift X)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := (inst2 R r u'' ≐ zero) :: lt c (Syn.shift (Syn.shift t)) :: lt r m'' :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hcol_ne := all_elim (rowMaskRectColBody R) hallc hc
    have hcol_one : Δ ⊢[PRAAx] allB (rowMaskRectRowBody R) m'' (pairT (pairT (pairT p'' m'') (pairT u'' X'')) c) ≐ one := by
      refine .orE (all_cases (rowMaskRectRowBody R) m'' (pairT (pairT (pairT p'' m'') (pairT u'' X'')) c)) ?_ Prf.hyp0
      exact .botE _ (hcol_ne.wk.impE ((rowMaskRectColBody_at R p'' m'' (Syn.shift (Syn.shift t)) u'' X'' c).eqTrans Prf.hyp0))
    have hrow_ne := all_elim (rowMaskRectRowBody R) hcol_one hr
    have hb_eq : Δ ⊢[PRAAx] monus one (eqb (inst2 R r u'') zero * sg (entry p'' m'' X'' r c)) ≐ one := by
      refine .orE (maskTest_cases (inst2 R r u'') (entry p'' m'' X'' r c)) ?_ Prf.hyp0
      exact .botE _ (hrow_ne.wk.impE ((rowMaskRectRowBody_at R p'' m'' u'' X'' c r).eqTrans Prf.hyp0))
    exact ((maskTest_eq_one_iff _ _).mp hb_eq).impE hz
  · intro hspec
    refine hat.eqTrans (all_intro (rowMaskRectColBody R) ?_)
    ipra_enter [hc] with [hspec]
      using [subst_lt, subst_isRowMaskedRect, subst_pairT, subst_rowMaskRectData]
    let p' := Syn.shift p; let m' := Syn.shift m; let t' := Syn.shift t
    let u' := Syn.shift u; let X' := Syn.shift X; let c : PTm (n + 1) := var 0
    have hcol_one : (lt c t' :: List.map Fm.shift Γ) ⊢[PRAAx] allB (rowMaskRectRowBody R) m' (pairT (pairT (pairT p' m') (pairT u' X')) c) ≐ one := by
      refine all_intro (rowMaskRectRowBody R) ?_
      ipra_enter [hr] with [hspec, hc]
        using [subst_lt, subst_isRowMaskedRect, subst_pairT]
      let p'' := Syn.shift p'; let m'' := Syn.shift m'; let u'' := Syn.shift u'
      let X'' := Syn.shift X'; let c' : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
      have hrow_q := Prf.allE r hspec
      simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
        subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at hrow_q
      have hcol_q := Prf.allE c' (hrow_q.impE hr)
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
        subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst, Fin.cases_zero] at hcol_q
      have hidx_eq : Syn.subst (Syn.inst c')
          (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r var i_1)) 1) = r := by
        change Syn.subst (Syn.inst c') (Syn.subst (fun i => var i.succ) r) = r
        exact subst_inst_shift_raw c' r
      have hspec_rc : (lt r m'' :: lt c' (Syn.shift t') :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
          (inst2 R r u'' ≐ zero) ⟶ (entry p'' m'' X'' r c' ≐ zero) := by
        have htmp := hcol_q.impE hc
        rw [hidx_eq] at htmp
        exact htmp
      have hb1 : (lt r m'' :: lt c' (Syn.shift t') :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
          monus one (eqb (inst2 R r u'') zero * sg (entry p'' m'' X'' r c')) ≐ one :=
        (maskTest_eq_one_iff _ _).mpr hspec_rc
      have hval := (rowMaskRectRowBody_at R p'' m'' u'' X'' c' r).eqTrans hb1
      exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
    have hval := (rowMaskRectColBody_at R p' m' t' u' X' c).eqTrans hcol_one
    exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))

private theorem rowMaskVecInd_zero (R : PTm 2) (p u v : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskVecInd R) v (rowMaskVecData p zero u) ≐ one :=
  (rowMaskVecInd_at R p zero u v).eqTrans (allB_zero _ _)

private theorem rowMaskRectInd_zero (R : PTm 2) (p m u X : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaskRectInd R) X (rowMaskRectData p m zero u) ≐ one :=
  (rowMaskRectInd_at R p m zero u X).eqTrans (allB_zero _ _)

private def lastBitBody : PTm 2 :=
  monus one (eqb (fstT (var 1)) zero * sg (var 0))

private theorem lastBitBody_at (b hi : PTm n) :
    Γ ⊢[PRAAx] inst2 lastBitBody hi (pairT b zero) ≐ monus one (eqb b zero * sg hi) := by
  ipra_eval [lastBitBody, PTm.subst_monus, subst_one_local, subst_eqb, subst_sg_local]

private theorem sum_lastBit_eq_pw {p b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] b ≐ zero ⋎ b ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF lastBitBody) p (pairT b zero) ≐ pw p b := by
  have h1 := le_trans Common.one_le_two hp
  refine .orE hb ?_ ?_
  · let Δ0 := (b ≐ zero) :: Γ
    have hpos : Δ0 ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le h1.wk
    have hp_eq : Δ0 ⊢[PRAAx] p ≐ one + pred p :=
      hpos.eqTrans ((congrSucc (zero_add (pred p))).eqSymm.eqTrans (succ_add zero (pred p)).eqSymm)
    have hsp := sum_split_of_eq lastBitBody (x := pairT b zero) hp_eq
    have hhead : Δ0 ⊢[PRAAx] ap2 (sumF lastBitBody) one (pairT b zero) ≐ one := by
      refine (sum_succ lastBitBody zero (pairT b zero)).eqTrans ?_
      exact (congrAdd (sum_zero lastBitBody _) ((lastBitBody_at b zero).eqTrans
        ((congrMonus (.eqRefl one) ((congrMul (eqb_of_eq Prf.hyp0) sg_zero).eqTrans (mul_zero one))).eqTrans (monus_zero one)))).eqTrans (zero_add one)
    have htail : Δ0 ⊢[PRAAx] ap2 (sumF (offB lastBitBody)) (pred p) (pairT one (pairT b zero)) ≐ zero := by
      have hb0 : Δ0 ⊢[PRAAx] b ≐ zero := Prf.hyp0
      refine sum_zero_of_bounded (offB lastBitBody) (pairT one (pairT b zero)) (pred p) ?_
      ipra_enter [_hi] with [hb0] using [subst_pairT]
      let b' := Syn.subst (fun i => var i.succ) b; let i : PTm (n + 1) := var 0
      let Δ1 := lt i (pred (Syn.subst (fun i => var i.succ) p)) :: List.map Fm.shift Δ0
      have hoff : Δ1 ⊢[PRAAx] inst2 (offB lastBitBody) i (pairT one (pairT b' zero)) ≐
          inst2 lastBitBody (one + i) (pairT b' zero) := by
        rw [inst2_offB]; exact congrInst2 lastBitBody (congrAdd (fst_pair _ _) (.eqRefl i)) (snd_pair _ _)
      have hs1 : Δ1 ⊢[PRAAx] sg (one + i) ≐ one :=
        (sg_congr (succ_add zero i |>.eqTrans (congrSucc (zero_add i)))).eqTrans (sg_succ i)
      have hb1 : Δ1 ⊢[PRAAx] eqb b' zero ≐ one := eqb_of_eq hb0
      exact hoff.eqTrans ((lastBitBody_at b' (one + i)).eqTrans
        ((congrMonus (.eqRefl one) ((congrMul hb1 hs1).eqTrans (one_mul one))).eqTrans (monus_self one)))
    have hrhs : Δ0 ⊢[PRAAx] pw p b ≐ one := (congrAp2 powF Prf.hyp0 (.eqRefl p)).eqTrans (pw_zero p)
    exact hsp.eqTrans ((congrAdd hhead htail).eqTrans ((add_zero one).eqTrans hrhs.eqSymm))
  · let Δ1 := (b ≐ one) :: Γ
    have hb1 : Δ1 ⊢[PRAAx] b ≐ one := Prf.hyp0
    have hcongr : Δ1 ⊢[PRAAx] ap2 (sumF lastBitBody) p (pairT b zero) ≐ ap2 (sumF (one : PTm 2)) p zero := by
      refine sum_congr_bounded lastBitBody (one : PTm 2) (pairT b zero) zero p ?_
      ipra_enter [_hi] with [hb1] using [subst_pairT]
      let b' := Syn.subst (fun i => var i.succ) b; let i : PTm (n + 1) := var 0
      have heq0 : (lt i (Syn.subst (fun i => var i.succ) p) :: List.map Fm.shift Δ1) ⊢[PRAAx] eqb b' zero ≐ zero :=
        eqb_zero_of_ne (.impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hb1.wk.eqSymm.eqTrans Prf.hyp0)))
      rw [inst2_one_eq]
      exact (lastBitBody_at b' i).eqTrans
        ((congrMonus (.eqRefl one) ((congrMul heq0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (monus_zero one))
    have hrhs : Δ1 ⊢[PRAAx] pw p b ≐ p := (congrAp2 powF hb1 (.eqRefl p)).eqTrans (pw_one p)
    exact hcongr.eqTrans ((sum_one_body p zero).eqTrans hrhs.eqSymm)

/-- 4. Exact cardinality of row-masked vectors `v ∈ 𝔽_p^m` equals `p^(∑_{r < m} R(r, u))`. -/
private theorem rowMaskVec_card_upto (R : PTm 2) {p M m u : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbool : Γ ⊢[PRAAx] isBoolRowMask R M u) :
    Γ ⊢[PRAAx] le m M ⟶
      rank (rowMaskVecInd R) (size p m one) (rowMaskVecData p m u) ≐
        pw p (ap2 (sumF R) m u) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct m using [subst_size, subst_rowMaskVecData, subst_pw_local, subst_ap2,
    subst_one_local, subst_le]
  · refine .impI ?_
    have hsz0 : le zero M :: Γ ⊢[PRAAx] size p zero one ≐ one := size_zero_rows p one
    have hsum0 : le zero M :: Γ ⊢[PRAAx] ap2 (sumF R) zero u ≐ zero := sum_zero R u
    have hL : le zero M :: Γ ⊢[PRAAx] rank (rowMaskVecInd R) (size p zero one) (rowMaskVecData p zero u) ≐ one := by
      unfold rank
      refine (congrAp2 (sumF (sgB (rowMaskVecInd R))) hsz0 (.eqRefl _)).eqTrans ?_
      refine (sum_succ (sgB (rowMaskVecInd R)) zero (rowMaskVecData p zero u)).eqTrans ?_
      have h0 := sum_zero (Γ := le zero M :: Γ) (sgB (rowMaskVecInd R)) (rowMaskVecData p zero u)
      have hv0 : le zero M :: Γ ⊢[PRAAx] inst2 (sgB (rowMaskVecInd R)) zero (rowMaskVecData p zero u) ≐ one := by
        rw [inst2_sgB]
        exact (sg_congr (rowMaskVecInd_zero R p u zero)).eqTrans (sg_succ zero)
      exact (congrAdd h0 hv0).eqTrans (zero_add one)
    have hR : _ ⊢[PRAAx] pw p (ap2 (sumF R) zero u) ≐ one :=
      (congrAp2 powF hsum0 (.eqRefl p)).eqTrans (pw_zero p)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hp, h1, hbool] using [subst_size, subst_rowMaskVecData, subst_pw_local, subst_ap2,
      subst_one_local, subst_le]
    ipra_scope m' sh Δ shifting [p, M, u]
    refine .impI ?_
    let Δs := le (succ m') M' :: Δ
    have hsm : Δs ⊢[PRAAx] le m' M' := le_trans (le_succ_self m') Prf.hyp0
    have hlt_M : Δs ⊢[PRAAx] lt m' M' := Prf.hyp0
    have hbool_last : Δs ⊢[PRAAx] inst2 R m' u' ≐ zero ⋎ inst2 R m' u' ≐ one := by
      have hbool_s : Δs ⊢[PRAAx] isBoolRowMask R M' u' := hbool.wk
      have hq := Prf.allE m' hbool_s
      simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2,
        subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.shift, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq
      exact hq.impE hlt_M
    have h1s : Δs ⊢[PRAAx] le one p' := h1.wk
    have hps : Δs ⊢[PRAAx] le two p' := hp.wk
    have hsz := size_rows_succ (Γ := Δs) p' m'
    have hpos_sz : Δs ⊢[PRAAx] _ := size_pos_succ p' m' one h1s
    have hsz_comm : Δs ⊢[PRAAx] size p' (succ m') one ≐ p' * size p' m' one := hsz
    have hstep := LeanProofs.IPRA.Foundations.Grid.step
      (F := sgB (rowMaskVecInd R)) (G := sgB (rowMaskVecInd R)) (H := lastBitBody)
      (N := p') (m := size p' m' one)
      (x := rowMaskVecData p' m' u') (y := pairT (inst2 R m' u') zero) (z := rowMaskVecData p' (succ m') u')
      (pw_one_le (pw_one_le h1s m') one) ?_
    · have hsum_last := sum_lastBit_eq_pw hps hbool_last
      have hih := ih.wk.impE hsm
      have hrhs : Δs ⊢[PRAAx] pw p' (ap2 (sumF R) (succ m') u') ≐
          pw p' (ap2 (sumF R) m' u') * pw p' (inst2 R m' u') :=
        (congrAp2 powF (sum_succ R m' u') (.eqRefl p')).eqTrans (pw_add p' _ _)
      exact (congrAp2 (sumF (sgB (rowMaskVecInd R))) hsz_comm (.eqRefl _)).eqTrans
        (hstep.eqTrans ((congrMul hih hsum_last).eqTrans hrhs.eqSymm))
    · have h1' := h1s
      ipra_enter [hv] with [h1', hpos_sz]
        using [subst_size, subst_rowMaskVecData, subst_inst2, subst_pairT, subst_one_local]
      let p'' := Syn.shift p'; let m'' := Syn.shift m'; let u'' := Syn.shift u'
      let v : PTm (n + 2) := var 0
      let lo := rem v (size p'' m'' one)
      let hi := quo v (size p'' m'' one)
      let Δ2 := lt v (p'' * size p'' m'' one) :: List.map Fm.shift Δs
      have hlo_lt : Δ2 ⊢[PRAAx] lt lo (size p'' m'' one) := (div_mod_at (x := v) hpos_sz).andE₂
      have hlo_lt1 : Δ2 ⊢[PRAAx] lt lo (size p'' one m'') :=
        lt_congr (.eqRefl lo) ((size_one_eq_pw p'' m'').eqTrans (size_one_rows_eq_pw p'' m'').eqSymm) hlo_lt
      have hv_eq : Δ2 ⊢[PRAAx] horizontal p'' one m'' lo hi ≐ v := by
        unfold horizontal append
        have hp_eq : Δ2 ⊢[PRAAx] hi * pw (pw p'' one) m'' + lo ≐ hi * size p'' m'' one + lo :=
          congrAdd (congrMul (.eqRefl hi) ((size_one_rows_eq_pw p'' m'').eqTrans (size_one_eq_pw p'' m'').eqSymm)) (.eqRefl lo)
        exact (add_comm lo (hi * pw (pw p'' one) m'')).eqTrans (hp_eq.eqTrans (pair_eta hpos_sz v).eqSymm)
      have hhi_lt : Δ2 ⊢[PRAAx] lt hi p'' := fst_lt hpos_sz hv
      have h01 : Δ2 ⊢[PRAAx] lt zero one := lt_succ_self zero
      have hl_entry : ∀ {r : PTm (n + 2)}, (hr : Δ2 ⊢[PRAAx] lt r m'') →
          Δ2 ⊢[PRAAx] entry p'' (succ m'') v r zero ≐ entry p'' m'' lo r zero := by
        intro r hr
        exact (entry_congr_mat hv_eq.eqSymm).eqTrans
          ((entry_col_eq_row p'' (succ m'') _ r).eqTrans
            ((horizontal_left lo hi h1' h01 hr).eqTrans (entry_col_eq_row p'' m'' lo r).eqSymm))
      have hlast_entry : Δ2 ⊢[PRAAx] entry p'' (succ m'') v m'' zero ≐ hi := by
        have hhr := horizontal_right (p := p'') (N := one) (m := m'') (i := zero) (L := lo) hi zero h1' hlo_lt1 h01
        have hhi_e : Δ2 ⊢[PRAAx] entry p'' one hi zero zero ≐ hi := by
          unfold entry digit
          have hidx0 : Δ2 ⊢[PRAAx] zero * one + zero ≐ zero := (add_zero _).eqTrans (zero_mul one)
          have hpow0 : Δ2 ⊢[PRAAx] pw p'' (zero * one + zero) ≐ one :=
            (congrAp2 powF hidx0 (.eqRefl p'')).eqTrans (pw_zero p'')
          have hmul1 : Δ2 ⊢[PRAAx] hi * one ≐ hi :=
            (mul_succ hi zero).eqTrans ((congrAdd (mul_zero hi) (.eqRefl hi)).eqTrans (zero_add hi))
          have h1pos : Δ2 ⊢[PRAAx] one ≐ (pred one).succ := (congrSucc (pred_succ zero)).eqSymm
          have hq1 : Δ2 ⊢[PRAAx] quo hi one ≐ hi :=
            (congrAp2 quoF ((add_zero (hi * one)).eqTrans hmul1).eqSymm (.eqRefl one)).eqTrans
              (pair_fst h1pos h01)
          exact (congrAp2 remF ((congrAp2 quoF (.eqRefl hi) hpow0).eqTrans hq1) (.eqRefl p'')).eqTrans
            (rem_of_lt (Common.pos_of_one_le h1') hhi_lt)
        exact (entry_congr_mat hv_eq.eqSymm).eqTrans
          ((entry_col_eq_row p'' (succ m'') _ m'').eqTrans
            ((entry_congr_col' (add_zero m'').eqSymm).eqTrans (hhr.eqTrans hhi_e)))
      have hlhs_eq : Δ2 ⊢[PRAAx] inst2 (rowMaskVecInd R) v (rowMaskVecData p'' (succ m'') u'') ≐
          inst2 (rowMaskVecInd R) lo (rowMaskVecData p'' m'' u'') *
          monus one (eqb (inst2 R m'' u'') zero * sg hi) := by
        have h1s := rowMaskVecInd_at (Γ := Δ2) R p'' (succ m'') u'' v
        have h2s := allB_succ (Γ := Δ2) (rowMaskVecEntryBody R) m'' (pairT (pairT p'' (succ m'')) (pairT u'' v))
        have hprefix : Δ2 ⊢[PRAAx]
            allB (rowMaskVecEntryBody R) m'' (pairT (pairT p'' (succ m'')) (pairT u'' v)) ≐
            allB (rowMaskVecEntryBody R) m'' (pairT (pairT p'' m'') (pairT u'' lo)) := by
          unfold allB
          refine prod_congr_bounded (sgB (rowMaskVecEntryBody R)) (sgB (rowMaskVecEntryBody R)) _ _ m'' ?_
          ipra_enter [hr] with [h1', hv_eq]
            using [subst_lt, subst_pairT, subst_one_local, subst_horizontal]
          rw [inst2_sgB, inst2_sgB]
          let p3 := Syn.shift p''; let m3 := Syn.shift m''; let u3 := Syn.shift u''
          let v3 := Syn.shift v; let lo3 := Syn.shift lo; let r : PTm (n + 3) := var 0
          have hent : (lt r m3 :: List.map Fm.shift Δ2) ⊢[PRAAx] entry p3 (succ m3) v3 r zero ≐ entry p3 m3 lo3 r zero :=
            (entry_congr_mat hv_eq.eqSymm).eqTrans
              ((entry_col_eq_row p3 (succ m3) _ r).eqTrans
                ((horizontal_left lo3 (Syn.shift hi) h1' (lt_succ_self zero) hr).eqTrans
                  (entry_col_eq_row p3 m3 lo3 r).eqSymm))
          exact sg_congr ((rowMaskVecEntryBody_at R p3 (succ m3) u3 v3 r).eqTrans
            ((congrMonus (.eqRefl one) (congrMul (.eqRefl _) (sg_congr hent))).eqTrans
              (rowMaskVecEntryBody_at R p3 m3 u3 lo3 r).eqSymm))
        have hlast_sg : Δ2 ⊢[PRAAx]
            sg (inst2 (rowMaskVecEntryBody R) m'' (pairT (pairT p'' (succ m'')) (pairT u'' v))) ≐
            monus one (eqb (inst2 R m'' u'') zero * sg hi) := by
          have hb := (rowMaskVecEntryBody_at (Γ := Δ2) R p'' (succ m'') u'' v m'').eqTrans
            (congrMonus (.eqRefl one) (congrMul (.eqRefl _) (sg_congr hlast_entry)))
          refine (sg_congr hb).eqTrans ?_
          refine .orE (maskTest_cases (inst2 R m'' u'') hi) ?_ ?_
          · exact (sg_congr Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm)
          · exact (sg_congr Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm)
        exact h1s.eqTrans (h2s.eqTrans (congrMul (hprefix.eqTrans (rowMaskVecInd_at R p'' m'' u'' lo).eqSymm) hlast_sg))
      have hsg_lhs : Δ2 ⊢[PRAAx] inst2 (sgB (rowMaskVecInd R)) v (rowMaskVecData p'' (succ m'') u'') ≐
          inst2 (rowMaskVecInd R) v (rowMaskVecData p'' (succ m'') u'') := by
        rw [inst2_sgB]
        exact .orE (rowMaskVecInd_cases R p'' (succ m'') u'' v)
          ((sg_congr Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm))
          ((sg_congr Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm))
      have hsg_lo : Δ2 ⊢[PRAAx] inst2 (sgB (rowMaskVecInd R)) lo (rowMaskVecData p'' m'' u'') ≐
          inst2 (rowMaskVecInd R) lo (rowMaskVecData p'' m'' u'') := by
        rw [inst2_sgB]
        exact .orE (rowMaskVecInd_cases R p'' m'' u'' lo)
          ((sg_congr Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm))
          ((sg_congr Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm))
      exact hsg_lhs.eqTrans (hlhs_eq.eqTrans (congrMul hsg_lo.eqSymm (lastBitBody_at _ hi).eqSymm))

/-- 4. Exact cardinality of row-masked vectors `v ∈ 𝔽_p^m` equals `p^(∑_{r < m} R(r, u))`. -/
theorem rowMaskVec_card (R : PTm 2) {p m u : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbool : Γ ⊢[PRAAx] isBoolRowMask R m u) :
    Γ ⊢[PRAAx] rank (rowMaskVecInd R) (size p m one) (rowMaskVecData p m u) ≐
      pw p (ap2 (sumF R) m u) :=
  (rowMaskVec_card_upto R hp hbool).impE (le_refl m)

/-- 5. Exact cardinality of row-masked `m × t` matrices over `𝔽_p` equals
`p^((∑_{r < m} R(r, u)) · t)`. -/
theorem rowMaskRect_card (R : PTm 2) {p m t u : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbool : Γ ⊢[PRAAx] isBoolRowMask R m u) :
    Γ ⊢[PRAAx] rank (rowMaskRectInd R) (size p m t) (rowMaskRectData p m t u) ≐
      pw p (ap2 (sumF R) m u * t) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct t using [subst_size, subst_rowMaskRectData, subst_pw_local, PTm.subst_mul, subst_ap2]
  · have hsz0 := size_zero_cols (Γ := Γ) p m
    have hmul0 : Γ ⊢[PRAAx] ap2 (sumF R) m u * zero ≐ zero := mul_zero _
    have hL : Γ ⊢[PRAAx] rank (rowMaskRectInd R) (size p m zero) (rowMaskRectData p m zero u) ≐ one := by
      unfold rank
      refine (congrAp2 (sumF (sgB (rowMaskRectInd R))) hsz0 (.eqRefl _)).eqTrans ?_
      refine (sum_succ (sgB (rowMaskRectInd R)) zero (rowMaskRectData p m zero u)).eqTrans ?_
      have hv0 : Γ ⊢[PRAAx] inst2 (sgB (rowMaskRectInd R)) zero (rowMaskRectData p m zero u) ≐ one := by
        rw [inst2_sgB]
        exact (sg_congr (rowMaskRectInd_zero R p m u zero)).eqTrans (sg_succ zero)
      exact (congrAdd (sum_zero _ _) hv0).eqTrans (zero_add one)
    have hR : Γ ⊢[PRAAx] pw p (ap2 (sumF R) m u * zero) ≐ one :=
      (congrAp2 powF hmul0 (.eqRefl p)).eqTrans (pw_zero p)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hp, h1, hbool] using [subst_size, subst_rowMaskRectData, subst_pw_local, PTm.subst_mul, subst_ap2]
    ipra_scope t' sh Δ shifting [p, m, u]
    have hp' : Δ ⊢[PRAAx] le two p' := hp
    have h1' : Δ ⊢[PRAAx] le one p' := h1
    have hbool' : Δ ⊢[PRAAx] isBoolRowMask R m' u' := hbool
    have hsz := size_cols_succ (Γ := Δ) p' m' t'
    have hsz' : Δ ⊢[PRAAx] size p' m' (succ t') ≐ size p' m' one * size p' m' t' :=
      hsz.eqTrans (congrMul (size_one_eq_pw p' m').eqSymm (.eqRefl _))
    have hpos_sz := size_pos_succ p' m' t' h1'
    have hstep := LeanProofs.IPRA.Foundations.Grid.step
      (F := sgB (rowMaskRectInd R)) (G := sgB (rowMaskRectInd R)) (H := sgB (rowMaskVecInd R))
      (N := size p' m' one) (m := size p' m' t')
      (x := rowMaskRectData p' m' t' u') (y := rowMaskVecData p' m' u')
      (z := rowMaskRectData p' m' (succ t') u')
      (pw_one_le (pw_one_le h1' m') t') ?_
    · have hv_card := rowMaskVec_card R hp' hbool'
      have hrhs : Δ ⊢[PRAAx] pw p' (ap2 (sumF R) m' u' * succ t') ≐
          pw p' (ap2 (sumF R) m' u' * t') * pw p' (ap2 (sumF R) m' u') :=
        (congrAp2 powF (mul_succ _ t') (.eqRefl p')).eqTrans (pw_add p' _ _)
      exact (congrAp2 (sumF (sgB (rowMaskRectInd R))) hsz' (.eqRefl _)).eqTrans
        (hstep.eqTrans ((congrMul ih hv_card).eqTrans hrhs.eqSymm))
    · ipra_enter [hX] with [h1', hpos_sz]
        using [subst_size, subst_rowMaskRectData, subst_rowMaskVecData, subst_inst2]
      let p'' := Syn.shift p'; let m'' := Syn.shift m'; let t'' := Syn.shift t'; let u'' := Syn.shift u'
      let X : PTm (n + 2) := var 0
      let L := rem X (size p'' m'' t'')
      let V := quo X (size p'' m'' t'')
      let Δ2 := lt X (size p'' m'' one * size p'' m'' t'') :: List.map Fm.shift Δ
      have hL_lt : Δ2 ⊢[PRAAx] lt L (size p'' m'' t'') := (div_mod_at (x := X) hpos_sz).andE₂
      have hX_eq : Δ2 ⊢[PRAAx] horizontal p'' m'' t'' L V ≐ X := by
        unfold horizontal append
        exact (add_comm L (V * size p'' m'' t'')).eqTrans (pair_eta hpos_sz X).eqSymm
      have hlast_eq : Δ2 ⊢[PRAAx]
          inst2 (rowMaskRectColBody R) t'' (pairT (rowMaskRectData p'' m'' (succ t'') u'') X) ≐
          inst2 (rowMaskVecInd R) V (rowMaskVecData p'' m'' u'') := by
        refine (rowMaskRectColBody_at R p'' m'' (succ t'') u'' X t'').eqTrans (.eqTrans ?_
          (rowMaskVecInd_at R p'' m'' u'' V).eqSymm)
        unfold allB
        refine prod_congr_bounded (sgB (rowMaskRectRowBody R)) (sgB (rowMaskVecEntryBody R)) _ _ m'' ?_
        ipra_enter [hr] with [h1', hX_eq, hL_lt] using [subst_lt, subst_pairT]
        rw [inst2_sgB, inst2_sgB]
        let r : PTm (n + 3) := var 0
        have hent : _ ⊢[PRAAx] entry (Syn.shift p'') (Syn.shift m'') (Syn.shift X) r (Syn.shift t'') ≐
            entry (Syn.shift p'') (Syn.shift m'') (Syn.shift V) r zero :=
          (entry_congr_mat hX_eq.eqSymm).eqTrans
            ((entry_congr_col' (add_zero _).eqSymm).eqTrans
              (horizontal_right (Syn.shift V) zero h1' hL_lt hr))
        exact sg_congr ((rowMaskRectRowBody_at R _ _ _ _ _ r).eqTrans
          ((congrMonus (.eqRefl one) (congrMul (.eqRefl _) (sg_congr hent))).eqTrans
            (rowMaskVecEntryBody_at R _ _ _ _ r).eqSymm))
      have h1s := rowMaskRectInd_at (Γ := Δ2) R p'' m'' (succ t'') u'' X
      have h2s := allB_succ (Γ := Δ2) (rowMaskRectColBody R) t'' (pairT (rowMaskRectData p'' m'' (succ t'') u'') X)
      have hpref : Δ2 ⊢[PRAAx]
          allB (rowMaskRectColBody R) t'' (pairT (rowMaskRectData p'' m'' (succ t'') u'') X) ≐
          allB (rowMaskRectColBody R) t'' (pairT (rowMaskRectData p'' m'' t'' u'') L) := by
        unfold allB
        refine prod_congr_bounded (sgB (rowMaskRectColBody R)) (sgB (rowMaskRectColBody R)) _ _ t'' ?_
        ipra_enter [hc] with [h1', hX_eq] using [subst_lt, subst_pairT]
        rw [inst2_sgB, inst2_sgB]
        let p3 := Syn.shift p''; let m3 := Syn.shift m''; let t3 := Syn.shift t''
        let u3 := Syn.shift u''; let X3 := Syn.shift X; let L3 := Syn.shift L; let V3 := Syn.shift V
        let c : PTm (n + 3) := var 0
        refine sg_congr ((rowMaskRectColBody_at R p3 m3 (succ t3) u3 X3 c).eqTrans (.eqTrans ?_
          (rowMaskRectColBody_at R p3 m3 t3 u3 L3 c).eqSymm))
        unfold allB
        refine prod_congr_bounded (sgB (rowMaskRectRowBody R)) (sgB (rowMaskRectRowBody R)) _ _ m3 ?_
        ipra_enter [hr] with [h1', hX_eq, hc] using [subst_lt, subst_pairT]
        rw [inst2_sgB, inst2_sgB]
        let r : PTm (n + 4) := var 0
        have hent : _ ⊢[PRAAx] entry (Syn.shift p3) (Syn.shift m3) (Syn.shift X3) r (Syn.shift c) ≐
            entry (Syn.shift p3) (Syn.shift m3) (Syn.shift L3) r (Syn.shift c) :=
          (entry_congr_mat hX_eq.eqSymm).eqTrans (horizontal_left (Syn.shift L3) (Syn.shift V3) h1' hr hc)
        exact sg_congr ((rowMaskRectRowBody_at R _ _ _ _ _ r).eqTrans
          ((congrMonus (.eqRefl one) (congrMul (.eqRefl _) (sg_congr hent))).eqTrans
            (rowMaskRectRowBody_at R _ _ _ _ _ r).eqSymm))
      have hsg_all : ∀ {f : PTm 2} {N x : PTm (n + 2)},
          Δ2 ⊢[PRAAx] sg (allB f N x) ≐ allB f N x := fun {f N x} =>
        .orE (all_cases f N x)
          ((sg_congr Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm))
          ((sg_congr Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm))
      rw [inst2_sgB, inst2_sgB, inst2_sgB]
      refine (sg_congr h1s).eqTrans (hsg_all.eqTrans (h2s.eqTrans ?_))
      exact congrMul
        (hpref.eqTrans (((sg_congr (rowMaskRectInd_at R p'' m'' t'' u'' L)).eqTrans hsg_all).eqSymm))
        (sg_congr hlast_eq)

/-! ## Section 2 — Composition block index `blockOf` and masked upper area -/

/-- Step function `a ↦ [compSum w (succ a) x ≤ r] ∈ {0, 1}`. -/
def blockOfStep (w : PTm 2) : PTm 2 :=
  eqb (monus (compSum w (succ (var 0)) (fstT (var 1))) (sndT (var 1))) zero

private theorem blockOfStep_at (w : PTm 2) (x r a : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockOfStep w) a (pairT x r) ≐
      eqb (monus (compSum w (succ a) x) r) zero := by
  ipra_eval [blockOfStep, subst_eqb, PTm.subst_monus, subst_compSum_local]

/-- Block index `a < k` of row/column `r < compSum w k x` in a `k`-block composition `w`. -/
def blockOf (w : PTm 2) (k x r : PTm n) : PTm n :=
  ap2 (sumF (blockOfStep w)) k (pairT x r)

ipra_subst blockOf [subst_ap2, subst_pairT]

private theorem blockOfStep_one_of_le (w : PTm 2) {x r a : PTm n}
    (h : Γ ⊢[PRAAx] le (compSum w (succ a) x) r) :
    Γ ⊢[PRAAx] inst2 (blockOfStep w) a (pairT x r) ≐ one :=
  (blockOfStep_at w x r a).eqTrans (eqb_of_eq (monus_eq_zero_of_le h))

private theorem blockOfStep_zero_of_lt (w : PTm 2) {x r a : PTm n}
    (h : Γ ⊢[PRAAx] lt r (compSum w (succ a) x)) :
    Γ ⊢[PRAAx] inst2 (blockOfStep w) a (pairT x r) ≐ zero := by
  refine (blockOfStep_at w x r a).eqTrans (eqb_zero_of_ne ?_)
  exact .impI (le_not_lt (Prf.hyp0) h.wk)

private theorem blockOf_lt_imp (w : PTm 2) (k x r : PTm n) :
    Γ ⊢[PRAAx] lt r (compSum w k x) ⟶
      lt (blockOf w k x r) k ⋏
      le (compSum w (blockOf w k x r) x) r ⋏
      lt r (compSum w (succ (blockOf w k x r)) x) := by
  ipra_induct k using [subst_blockOf, subst_lt, subst_le, subst_compSum_local]
  · refine .impI ?_
    exact .botE _ (not_lt_zero_local r (lt_congr (.eqRefl r) (compSum_zero w x) Prf.hyp0))
  · ipra_step [ih] using [subst_blockOf, subst_lt, subst_le, subst_compSum_local]
    ipra_scope k' sh Δ shifting [x, r]
    refine .impI ?_
    let Δs := lt r' (compSum w (succ k') x') :: Δ
    have hsum_k : Δs ⊢[PRAAx] compSum w (succ k') x' ≐ compSum w k' x' + inst2 w k' x' :=
      compSum_succ w k' x'
    have hstep : Δs ⊢[PRAAx] blockOf w (succ k') x' r' ≐
        blockOf w k' x' r' + inst2 (blockOfStep w) k' (pairT x' r') :=
      sum_succ (blockOfStep w) k' (pairT x' r')
    refine .orE (lt_or_le r' (compSum w k' x')) ?_ ?_
    · have hr_lt : (lt r' (compSum w k' x') :: Δs) ⊢[PRAAx] lt r' (compSum w k' x') := Prf.hyp0
      have hih : (lt r' (compSum w k' x') :: Δs) ⊢[PRAAx] _ := ih.wk.wk.impE hr_lt
      have hz := blockOfStep_zero_of_lt w (lt_of_lt_of_le hr_lt (compSum_mono_le w (le_succ_self k')))
      have hb_eq : (lt r' (compSum w k' x') :: Δs) ⊢[PRAAx] blockOf w (succ k') x' r' ≐ blockOf w k' x' r' :=
        hstep.wk.eqTrans ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _))
      exact .andI (lt_congr hb_eq.eqSymm (.eqRefl _) (LeanProofs.IPRA.Order.lt_trans hih.andE₁ (lt_succ_self k')))
        (.andI (le_congr (congrAp2 (sumF w) hb_eq.eqSymm (.eqRefl _)) (.eqRefl _) hih.andE₂.andE₁)
          (lt_congr (.eqRefl _) (congrAp2 (sumF w) (congrSucc hb_eq.eqSymm) (.eqRefl _)) hih.andE₂.andE₂))
    · have hle_mr : (le (compSum w k' x') r' :: Δs) ⊢[PRAAx] le (compSum w k' x') r' := Prf.hyp0
      have hpref : (le (compSum w k' x') r' :: Δs) ⊢[PRAAx] blockOf w k' x' r' ≐ k' := by
        refine (sum_congr_bounded (blockOfStep w) (one : PTm 2) (pairT x' r') zero k' ?_).eqTrans (sum_one_body k' zero)
        ipra_enter [ha] with [hle_mr] using [subst_lt, subst_pairT, subst_compSum_local]
        rw [inst2_one_eq]
        exact blockOfStep_one_of_le w (le_trans (compSum_mono_le w (x := Syn.subst (fun i => var i.succ) x') ha) hle_mr)
      have hz : (le (compSum w k' x') r' :: Δs) ⊢[PRAAx] inst2 (blockOfStep w) k' (pairT x' r') ≐ zero :=
        blockOfStep_zero_of_lt w Prf.hyp1
      have hb_eq : (le (compSum w k' x') r' :: Δs) ⊢[PRAAx] blockOf w (succ k') x' r' ≐ k' :=
        hstep.wk.eqTrans ((congrAdd hpref hz).eqTrans (add_zero k'))
      exact .andI (lt_congr hb_eq.eqSymm (.eqRefl _) (lt_succ_self k'))
        (.andI (le_congr (congrAp2 (sumF w) hb_eq.eqSymm (.eqRefl _)) (.eqRefl _) Prf.hyp0)
          (lt_congr (.eqRefl _) (congrAp2 (sumF w) (congrSucc hb_eq.eqSymm) (.eqRefl _)) Prf.hyp1))

/-- 6. Unique interval specification of `blockOf`: for `r < compSum w k x`,
`b = blockOf w k x r` satisfies `b < k` and `compSum w b x ≤ r < compSum w (succ b) x`. -/
theorem blockOf_lt (w : PTm 2) {k x r : PTm n} (hr : Γ ⊢[PRAAx] lt r (compSum w k x)) :
    Γ ⊢[PRAAx] lt (blockOf w k x r) k ⋏
      le (compSum w (blockOf w k x r) x) r ⋏
      lt r (compSum w (succ (blockOf w k x r)) x) :=
  (blockOf_lt_imp w k x r).impE hr

/-- 7. Interval uniqueness: `a < k` and `compSum w a x ≤ r < compSum w (succ a) x` imply `blockOf w k x r = a`. -/
theorem blockOf_eq_of_interval (w : PTm 2) {k x r a : PTm n}
    (ha : Γ ⊢[PRAAx] lt a k)
    (hlo : Γ ⊢[PRAAx] le (compSum w a x) r)
    (hhi : Γ ⊢[PRAAx] lt r (compSum w (succ a) x)) :
    Γ ⊢[PRAAx] blockOf w k x r ≐ a := by
  have hsp := sum_split_of_eq (blockOfStep w) (x := pairT x r) (eq_add_of_le (le_of_lt ha))
  have hpref : Γ ⊢[PRAAx] ap2 (sumF (blockOfStep w)) a (pairT x r) ≐ a := by
    refine (sum_congr_bounded (blockOfStep w) (one : PTm 2) (pairT x r) zero a ?_).eqTrans (sum_one_body a zero)
    ipra_enter [hj] with [hlo] using [subst_lt, subst_pairT, subst_compSum_local]
    have hle_ja : (lt (var 0) (Syn.subst (fun i => var i.succ) a) :: List.map Fm.shift Γ) ⊢[PRAAx]
        le (succ (var 0)) (Syn.subst (fun i => var i.succ) a) := hj
    exact (blockOfStep_one_of_le w (le_trans (compSum_mono_le w (x := Syn.subst (fun i => var i.succ) x) hle_ja) hlo)).eqTrans
      (by simp [inst2]; exact .eqRefl _)
  have htail : Γ ⊢[PRAAx] ap2 (sumF (offB (blockOfStep w))) (monus k a) (pairT a (pairT x r)) ≐ zero := by
    refine sum_zero_of_bounded (offB (blockOfStep w)) (pairT a (pairT x r)) (monus k a) ?_
    ipra_enter [_hj] with [hhi] using [subst_pairT]
    simp only [subst_compSum_local, PTm.subst_succ] at hhi
    refine Prf.eqTrans ?_ (blockOfStep_zero_of_lt w (lt_of_lt_of_le hhi (compSum_mono_le w (succ_le_succ (le_add_right (Syn.subst (fun i => var i.succ) a) (var 0))))))
    rw [inst2_offB]
    exact congrInst2 (blockOfStep w) (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)
  exact hsp.eqTrans ((congrAdd hpref htail).eqTrans (add_zero a))

/-- 8. `blockOf` is unchanged on indices `< compSum w k x` when extending `k` to `succ k`. -/
theorem blockOf_succ_lt (w : PTm 2) {k x r : PTm n}
    (hr : Γ ⊢[PRAAx] lt r (compSum w k x)) :
    Γ ⊢[PRAAx] blockOf w (succ k) x r ≐ blockOf w k x r := by
  have hlt := blockOf_lt w hr
  exact blockOf_eq_of_interval w (LeanProofs.IPRA.Order.lt_trans hlt.andE₁ (lt_succ_self k)) hlt.andE₂.andE₁ hlt.andE₂.andE₂

/-- 9. `blockOf` evaluates to `k` on the newly appended block `[compSum w k x, compSum w (succ k) x)`. -/
theorem blockOf_succ_ge (w : PTm 2) {k x r : PTm n}
    (hlo : Γ ⊢[PRAAx] le (compSum w k x) r)
    (hhi : Γ ⊢[PRAAx] lt r (compSum w (succ k) x)) :
    Γ ⊢[PRAAx] blockOf w (succ k) x r ≐ k :=
  blockOf_eq_of_interval w (lt_succ_self k) hlo hhi

/-- Body for `a ↦ M(⟨a, b⟩, zM) · w(a, x)`, packed with `⟨b, ⟨x, zM⟩⟩`. -/
def colMaskRowBody (w M : PTm 2) : PTm 2 :=
  inst2 M (pairT (var 0) (fstT (var 1))) (sndT (sndT (var 1))) *
    inst2 w (var 0) (fstT (sndT (var 1)))

theorem colMaskRowBody_at (w M : PTm 2) (b x zM a : PTm n) :
    Γ ⊢[PRAAx] inst2 (colMaskRowBody w M) a (pairT b (pairT x zM)) ≐
      inst2 M (pairT a b) zM * inst2 w a x := by
  have hEq : inst2 (colMaskRowBody w M) a (pairT b (pairT x zM)) =
      inst2 M (pairT a (fstT (pairT b (pairT x zM)))) (sndT (sndT (pairT b (pairT x zM)))) *
        inst2 w a (fstT (sndT (pairT b (pairT x zM)))) := by
    rw [inst2_unfold]
    simp only [colMaskRowBody, subst_inst2, PTm.subst_mul, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  exact congrMul
    (congrInst2 M (congrPairT (.eqRefl a) (fst_pair b _)) ((snd_congr (snd_pair b _)).eqTrans (snd_pair x zM)))
    (congrInst2 w (.eqRefl a) ((fst_congr (snd_pair b _)).eqTrans (fst_pair x zM)))

/-- Free rows above column block `b`: `∑_{a < b} M(⟨a, b⟩, zM) · w(a, x)`. -/
def maskedColRows (w M : PTm 2) (b x zM : PTm n) : PTm n :=
  ap2 (sumF (colMaskRowBody w M)) b (pairT b (pairT x zM))

ipra_subst maskedColRows [subst_ap2, subst_pairT]

/-- Step `b ↦ maskedColRows w M b x zM · w(b, x)` for the masked strict-upper area. -/
def maskedUpperAreaStep (w M : PTm 2) : PTm 2 :=
  maskedColRows w M (var 0) (fstT (var 1)) (sndT (var 1)) *
    inst2 w (var 0) (fstT (var 1))

/-- Masked strict-upper block dimension `∑_{a < b < k} M(⟨a, b⟩, zM) · w(a, x) · w(b, x)`. -/
def maskedUpperArea (w M : PTm 2) (k x zM : PTm n) : PTm n :=
  ap2 (sumF (maskedUpperAreaStep w M)) k (pairT x zM)

ipra_subst maskedUpperArea [subst_ap2, subst_pairT]

theorem maskedUpperAreaStep_at (w M : PTm 2) (x zM b : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedUpperAreaStep w M) b (pairT x zM) ≐
      maskedColRows w M b x zM * inst2 w b x := by
  have hEq : inst2 (maskedUpperAreaStep w M) b (pairT x zM) =
      maskedColRows w M b (fstT (pairT x zM)) (sndT (pairT x zM)) *
        inst2 w b (fstT (pairT x zM)) := by
    rw [inst2_unfold]
    simp only [maskedUpperAreaStep, subst_inst2, PTm.subst_mul, subst_maskedColRows, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hL : Γ ⊢[PRAAx] maskedColRows w M b (fstT (pairT x zM)) (sndT (pairT x zM)) ≐
      maskedColRows w M b x zM := by
    ipra_rw [fst_pair x zM, snd_pair x zM] using [subst_maskedColRows]
  exact congrMul hL (congrInst2 w (.eqRefl b) (fst_pair x zM))

def colRowMaskData (k b x zM : PTm n) : PTm n := pairT (pairT k b) (pairT x zM)

ipra_subst colRowMaskData

/-- Row mask `r ↦ M(⟨blockOf w k x r, b⟩, zM)` induced by block mask `M` on column block `b`. -/
def colRowMask (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let k := fstT (fstT a)
  let b := sndT (fstT a)
  let x := fstT (sndT a)
  let zM := sndT (sndT a)
  inst2 M (pairT (blockOf w k x (var 0)) b) zM

theorem colRowMask_at (w M : PTm 2) (k b x zM r : PTm n) :
    Γ ⊢[PRAAx] inst2 (colRowMask w M) r (colRowMaskData k b x zM) ≐
      inst2 M (pairT (blockOf w k x r) b) zM := by
  let d := colRowMaskData k b x zM
  have hEq : inst2 (colRowMask w M) r d =
      inst2 M (pairT (blockOf w (fstT (fstT d)) (fstT (sndT d)) r) (sndT (fstT d))) (sndT (sndT d)) := by
    rw [inst2_unfold]
    simp only [colRowMask, subst_inst2, subst_pairT, subst_blockOf, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hk : Γ ⊢[PRAAx] fstT (fstT d) ≐ k := (fst_congr (fst_pair _ _)).eqTrans (fst_pair k b)
  have hb : Γ ⊢[PRAAx] sndT (fstT d) ≐ b := (snd_congr (fst_pair _ _)).eqTrans (snd_pair k b)
  have hx : Γ ⊢[PRAAx] fstT (sndT d) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hz : Γ ⊢[PRAAx] sndT (sndT d) ≐ zM := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x zM)
  have hblk : Γ ⊢[PRAAx] blockOf w (fstT (fstT d)) (fstT (sndT d)) r ≐ blockOf w k x r := by
    ipra_rw [hk, hx] using [subst_blockOf]
  exact congrInst2 M (congrPairT hblk hb) hz

/-- 10. Exact row-mask sum identity:
`∑_{r < compSum w k x} M(⟨blockOf w k x r, b⟩, zM) ≐ ∑_{a < k} M(⟨a, b⟩, zM) · w(a, x)`. -/
theorem sum_colRowMask_eq_maskedColRows (w M : PTm 2) (k b x zM : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (colRowMask w M)) (compSum w k x) (colRowMaskData k b x zM) ≐
      ap2 (sumF (colMaskRowBody w M)) k (pairT b (pairT x zM)) := by
  ipra_induct k using [subst_ap2, subst_compSum_local, subst_colRowMaskData, subst_pairT]
  · exact (congrAp2 (sumF (colRowMask w M)) (compSum_zero w x) (.eqRefl _)).eqTrans
      ((sum_zero _ _).eqTrans (sum_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_ap2, subst_compSum_local, subst_colRowMaskData, subst_pairT]
    ipra_scope k' sh Δ shifting [b, x, zM]
    have hsp := sum_split_of_eq (Γ := Δ) (colRowMask w M) (x := colRowMaskData (succ k') b' x' zM') (compSum_succ (Γ := Δ) w k' x')
    have hpref : Δ ⊢[PRAAx]
        ap2 (sumF (colRowMask w M)) (compSum w k' x') (colRowMaskData (succ k') b' x' zM') ≐
        ap2 (sumF (colRowMask w M)) (compSum w k' x') (colRowMaskData k' b' x' zM') := by
      refine sum_congr_bounded (colRowMask w M) (colRowMask w M) _ _ (compSum w k' x') ?_
      ipra_enter [hr] using [subst_colRowMaskData, subst_inst2, subst_compSum_local]
      let k'' := Syn.shift k'; let b'' := Syn.shift b'; let x'' := Syn.shift x'
      let zM'' := Syn.shift zM'; let r : PTm (n + 2) := var 0
      have hb_eq := blockOf_succ_lt w hr
      exact (colRowMask_at w M (succ k'') b'' x'' zM'' r).eqTrans
        ((congrInst2 M (congrPairT hb_eq (.eqRefl b'')) (.eqRefl zM'')).eqTrans
          (colRowMask_at w M k'' b'' x'' zM'' r).eqSymm)
    have htail : Δ ⊢[PRAAx]
        ap2 (sumF (offB (colRowMask w M))) (inst2 w k' x')
          (pairT (compSum w k' x') (colRowMaskData (succ k') b' x' zM')) ≐
        inst2 M (pairT k' b') zM' * inst2 w k' x' := by
      refine (sum_const_of (offB (colRowMask w M)) (inst2 w k' x') (inst2 M (pairT k' b') zM') _ ?_).eqTrans
        (mul_comm (inst2 w k' x') (inst2 M (pairT k' b') zM'))
      ipra_enter [hi] using [subst_inst2, subst_pairT, subst_colRowMaskData, subst_compSum_local]
      let k'' := Syn.shift k'; let b'' := Syn.shift b'; let x'' := Syn.shift x'
      let zM'' := Syn.shift zM'; let i : PTm (n + 2) := var 0
      have hoff : (lt i (inst2 w k'' x'') :: List.map Fm.shift Δ) ⊢[PRAAx]
          inst2 (offB (colRowMask w M)) i (pairT (compSum w k'' x'') (colRowMaskData (succ k'') b'' x'' zM'')) ≐
          inst2 (colRowMask w M) (compSum w k'' x'' + i) (colRowMaskData (succ k'') b'' x'' zM'') := by
        rw [inst2_offB]
        exact congrInst2 (colRowMask w M) (congrAdd (fst_pair _ _) (.eqRefl i)) (snd_pair _ _)
      have hhi : _ ⊢[PRAAx] lt (compSum w k'' x'' + i) (compSum w (succ k'') x'') :=
        lt_congr (.eqRefl _) (compSum_succ w k'' x'').eqSymm (LeanProofs.IPRA.Order.add_lt_add_left (compSum w k'' x'') hi)
      have hb_eq := blockOf_succ_ge w (le_add_right (compSum w k'' x'') i) hhi
      exact hoff.eqTrans ((colRowMask_at w M (succ k'') b'' x'' zM'' _).eqTrans
        (congrInst2 M (congrPairT hb_eq (.eqRefl b'')) (.eqRefl zM'')))
    have hrhs : Δ ⊢[PRAAx] ap2 (sumF (colMaskRowBody w M)) (succ k') (pairT b' (pairT x' zM')) ≐
        ap2 (sumF (colMaskRowBody w M)) k' (pairT b' (pairT x' zM')) + inst2 M (pairT k' b') zM' * inst2 w k' x' :=
      (sum_succ (colMaskRowBody w M) k' (pairT b' (pairT x' zM'))).eqTrans
      (congrAdd (.eqRefl _) (colMaskRowBody_at w M b' x' zM' k'))
    exact hsp.eqTrans ((congrAdd (hpref.eqTrans ih) htail).eqTrans hrhs.eqSymm)

/-! ## Section 3 — Masked block-upper-triangular matrices & exact `GL` cardinality -/

/-- Boolean hypothesis for the strict-upper block mask `M(⟨a, b⟩, zM) ∈ {0, 1}` (`a < b < k`). -/
def isBoolBlockMask (M : PTm 2) (k zM : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
      lt (var 1) (var 0) ⟶
      inst2 M (pairT (var 1) (var 0)) (Syn.shift (Syn.shift zM)) ≐ zero ⋎
        inst2 M (pairT (var 1) (var 0)) (Syn.shift (Syn.shift zM)) ≐ one))

ipra_subst isBoolBlockMask [subst_lt, subst_inst2, subst_pairT, subst_one_local, subst_up_shift_raw]

private theorem isBoolBlockMask_prev {M : PTm 2} {k zM : PTm n}
    (h : Γ ⊢[PRAAx] isBoolBlockMask M (succ k) zM) :
    Γ ⊢[PRAAx] isBoolBlockMask M k zM := by
  unfold isBoolBlockMask
  ipra_enter [ha, hb, hab] with [h] using [subst_lt, subst_inst2, subst_pairT, subst_one_local]
  let k'' := Syn.shift (Syn.shift k); let zM'' := Syn.shift (Syn.shift zM)
  let a : PTm (n + 2) := var 1; let b : PTm (n + 2) := var 0
  have h1 := Prf.allE a h
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_eq, subst_lt,
    subst_inst2, subst_pairT, subst_one_local, subst_up_shift_raw, subst_inst_shift_raw,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1
  have h2 := Prf.allE b (h1.impE (LeanProofs.IPRA.Order.lt_trans ha (lt_succ_self k'')))
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
    subst_one_local, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst, Fin.cases_zero] at h2
  have hidx_eq : Syn.subst (Syn.inst b)
      (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases a var i_1)) 1) = a := by
    change Syn.subst (Syn.inst b) (Syn.subst (fun i => var i.succ) a) = a
    exact subst_inst_shift_raw b a
  rw [hidx_eq] at h2
  exact (h2.impE (LeanProofs.IPRA.Order.lt_trans hb (lt_succ_self k''))).impE hab

private theorem isBoolBlockMask_at {M : PTm 2} {k zM a b : PTm n}
    (h : Γ ⊢[PRAAx] isBoolBlockMask M k zM)
    (ha : Γ ⊢[PRAAx] lt a k) (hb : Γ ⊢[PRAAx] lt b k) (hab : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] inst2 M (pairT a b) zM ≐ zero ⋎ inst2 M (pairT a b) zM ≐ one := by
  have h1 := Prf.allE a h
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_eq, subst_lt,
    subst_inst2, subst_pairT, subst_one_local, subst_up_shift_raw, subst_inst_shift_raw,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1
  have h2 := Prf.allE b (h1.impE ha)
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
    subst_one_local, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst, Fin.cases_zero] at h2
  have hidx_eq : Syn.subst (Syn.inst b)
      (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases a var i_1)) 1) = a := by
    change Syn.subst (Syn.inst b) (Syn.subst (fun i => var i.succ) a) = a
    exact subst_inst_shift_raw b a
  rw [hidx_eq] at h2
  exact (h2.impE hb).impE hab

/-- Predicate that `A` is block-upper-triangular for composition `w` and zero on all
strict-upper blocks `(a, b)` where `M(⟨a, b⟩, zM) = 0`. -/
def isMaskedBlockUpper (w M : PTm 2) (p k x zM A : PTm n) : Fm PTm n :=
  let N := compSum w k x
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0))
            (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1)) ⋎
        (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)) ⋏
          inst2 M (pairT
            (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
            (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)))
            (Syn.shift (Syn.shift zM)) ≐ zero)) ⟶
      entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift A))
        (var 1) (var 0) ≐ zero))

ipra_subst isMaskedBlockUpper
  [subst_lt, subst_inst2, subst_pairT, subst_blockOf, subst_compSum_local, subst_entry, subst_up_shift_raw]

private theorem isMaskedBlockUpper_at {w M : PTm 2} {p k x zM A r c : PTm n}
    (h : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A)
    (hr : Γ ⊢[PRAAx] lt r (compSum w k x))
    (hc : Γ ⊢[PRAAx] lt c (compSum w k x))
    (hforb : Γ ⊢[PRAAx]
      lt (blockOf w k x c) (blockOf w k x r) ⋎
        (lt (blockOf w k x r) (blockOf w k x c) ⋏
          inst2 M (pairT (blockOf w k x r) (blockOf w k x c)) zM ≐ zero)) :
    Γ ⊢[PRAAx] entry p (compSum w k x) A r c ≐ zero := by
  have h1 := Prf.allE r h
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, subst_blockOf, subst_compSum_local, subst_entry,
    subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1
  have h2 := Prf.allE c (h1.impE hr)
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, subst_blockOf, subst_compSum_local, subst_entry,
    subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst, Fin.cases_zero] at h2
  have hidx_eq : Syn.subst (Syn.inst c)
      (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r var i_1)) 1) = r := by
    change Syn.subst (Syn.inst c) (Syn.subst (fun i => var i.succ) r) = r
    exact subst_inst_shift_raw c r
  rw [hidx_eq] at h2
  exact (h2.impE hc).impE hforb

def mbuData (p k x zM : PTm n) : PTm n := pairT (pairT p k) (pairT x zM)

ipra_subst mbuData

private theorem mbuEntryTest_eq_one_iff (br bc m e : PTm n) :
    (Γ ⊢[PRAAx] monus one (sg (sg (monus br bc) + sg (monus bc br) * eqb m zero) * sg e) ≐ one) ↔
    (Γ ⊢[PRAAx] (lt bc br ⋎ (lt br bc ⋏ m ≐ zero)) ⟶ (e ≐ zero)) := by
  let f := sg (monus br bc) + sg (monus bc br) * eqb m zero
  let forb := lt bc br ⋎ (lt br bc ⋏ m ≐ zero)
  have hf_to : ∀ {Δ : List (Fm PTm n)}, (Δ ⊢[PRAAx] neg (f ≐ zero)) → (Δ ⊢[PRAAx] forb) := by
    intro Δ hne
    refine .orE (lt_or_le bc br) (.orI₁ Prf.hyp0) ?_
    refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · let Δ1 := lt br bc :: le br bc :: Δ
      refine .orE (Common.eqb_zero_or_one m zero) ?_ (.orI₂ (.andI Prf.hyp1 (Common.eq_of_eqb Prf.hyp0)))
      let Δ2 := (eqb m zero ≐ zero) :: Δ1
      have h1z : Δ2 ⊢[PRAAx] monus br bc ≐ zero := monus_eq_zero_of_le (le_of_lt Prf.hyp1)
      have h0 : Δ2 ⊢[PRAAx] f ≐ zero := (congrAdd ((sg_congr h1z).eqTrans sg_zero)
        ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans (add_zero zero)
      exact .botE _ (hne.wk.wk.wk.impE h0)
    · let Δ1 := (br ≐ bc) :: le br bc :: Δ
      have h1z : Δ1 ⊢[PRAAx] monus br bc ≐ zero := (congrMonus Prf.hyp0 (.eqRefl bc)).eqTrans (monus_self bc)
      have h2z : Δ1 ⊢[PRAAx] monus bc br ≐ zero := (congrMonus (.eqRefl bc) Prf.hyp0).eqTrans (monus_self bc)
      have h0 : Δ1 ⊢[PRAAx] f ≐ zero := (congrAdd ((sg_congr h1z).eqTrans sg_zero)
        ((congrMul ((sg_congr h2z).eqTrans sg_zero) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero zero)
      exact .botE _ (hne.wk.wk.impE h0)
  have hf_from : ∀ {Δ : List (Fm PTm n)}, (Δ ⊢[PRAAx] forb) → (Δ ⊢[PRAAx] neg (f ≐ zero)) := by
    intro Δ hforb
    refine .impI ?_
    refine .orE hforb.wk ?_ ?_
    · let Δ1 := lt bc br :: (f ≐ zero) :: Δ
      have hpos : Δ1 ⊢[PRAAx] sg (monus br bc) ≐ one :=
        (sg_congr (Common.pos_of_one_le (succ_le_of_lt_monus Prf.hyp0))).eqTrans (sg_succ _)
      have hge : Δ1 ⊢[PRAAx] le one f := le_congr hpos (.eqRefl f) (le_add_right _ _)
      exact not_lt_zero_local zero (lt_of_lt_of_le (lt_succ_self zero) (le_congr (.eqRefl one) Prf.hyp1 hge))
    · let Δ1 := (lt br bc ⋏ m ≐ zero) :: (f ≐ zero) :: Δ
      have hpos : Δ1 ⊢[PRAAx] sg (monus bc br) ≐ one :=
        (sg_congr (Common.pos_of_one_le (succ_le_of_lt_monus Prf.hyp0.andE₁))).eqTrans (sg_succ _)
      have hm1 : Δ1 ⊢[PRAAx] sg (monus bc br) * eqb m zero ≐ one :=
        (congrMul hpos (eqb_of_eq Prf.hyp0.andE₂)).eqTrans (one_mul one)
      have hge : Δ1 ⊢[PRAAx] le one f := le_congr hm1 (.eqRefl f) (le_add_left _ _)
      exact not_lt_zero_local zero (lt_of_lt_of_le (lt_succ_self zero) (le_congr (.eqRefl one) Prf.hyp1 hge))
  constructor
  · intro hone
    refine .impI ?_
    let Δ := forb :: Γ
    have hne : Δ ⊢[PRAAx] neg (f ≐ zero) := hf_from Prf.hyp0
    have hsgf : Δ ⊢[PRAAx] sg f ≐ one := by
      refine .orE (sg_cases_local f) ?_ Prf.hyp0
      exact .botE _ (hne.wk.impE (eq_zero_of_sg_zero Prf.hyp0))
    refine .orE (sg_cases_local e) ?_ ?_
    · exact eq_zero_of_sg_zero Prf.hyp0
    · let Δ1 := (sg e ≐ one) :: Δ
      have hp1 : Δ1 ⊢[PRAAx] sg f * sg e ≐ one := (congrMul hsgf.wk Prf.hyp0).eqTrans (one_mul one)
      have hz : Δ1 ⊢[PRAAx] monus one (sg f * sg e) ≐ zero := (congrMonus (.eqRefl one) hp1).eqTrans (monus_self one)
      exact LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hone.wk.wk.eqSymm.eqTrans hz)
  · intro himp
    refine .orE (sg_cases_local f) ?_ ?_
    · let Δ0 := (sg f ≐ zero) :: Γ
      have h0 : Δ0 ⊢[PRAAx] sg f * sg e ≐ zero := (congrMul Prf.hyp0 (.eqRefl (sg e))).eqTrans (zero_mul _)
      exact (congrMonus (.eqRefl one) h0).eqTrans (monus_zero one)
    · let Δ1 := (sg f ≐ one) :: Γ
      have hne : Δ1 ⊢[PRAAx] neg (f ≐ zero) :=
        .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (Prf.hyp1.eqSymm.eqTrans ((sg_congr Prf.hyp0).eqTrans sg_zero)))
      have he : Δ1 ⊢[PRAAx] e ≐ zero := himp.wk.impE (hf_to hne)
      have hs0 := (sg_congr he).eqTrans sg_zero
      have h0 := (congrMul Prf.hyp0 hs0).eqTrans (mul_zero one)
      exact (congrMonus (.eqRefl one) h0).eqTrans (monus_zero one)

/-- Inner column test for `maskedBlockUpperInd`. -/
def mbuColBody (w M : PTm 2) : PTm 2 :=
  let q := var 1
  let d := fstT q
  let p := fstT (fstT d)
  let k := sndT (fstT d)
  let x := fstT (fstT (sndT d))
  let zM := sndT (fstT (sndT d))
  let A := sndT (sndT d)
  let r := sndT q
  let c := var 0
  let N := compSum w k x
  let br := blockOf w k x r
  let bc := blockOf w k x c
  let forb := sg (monus br bc) + sg (monus bc br) * eqb (inst2 M (pairT br bc) zM) zero
  monus one (sg forb * sg (entry p N A r c))

/-- Outer row test for `maskedBlockUpperInd`. -/
def mbuRowBody (w M : PTm 2) : PTm 2 :=
  let d := var 1
  let k := sndT (fstT d)
  let x := fstT (fstT (sndT d))
  let N := compSum w k x
  allB (mbuColBody w M) N (pairT d (var 0))

/-- Data packing for `mbuRowBody` / `mbuColBody`: `⟨⟨p, k⟩, ⟨⟨x, zM⟩, A⟩⟩`. -/
private def mbuPack (p k x zM A : PTm n) : PTm n :=
  pairT (pairT p k) (pairT (pairT x zM) A)

ipra_subst mbuPack

private theorem mbuColBody_at (w M : PTm 2) (p k x zM A r c : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuColBody w M) c (pairT (mbuPack p k x zM A) r) ≐
      monus one (sg (sg (monus (blockOf w k x r) (blockOf w k x c)) +
        sg (monus (blockOf w k x c) (blockOf w k x r)) *
          eqb (inst2 M (pairT (blockOf w k x r) (blockOf w k x c)) zM) zero) *
        sg (entry p (compSum w k x) A r c)) := by
  let q := pairT (mbuPack p k x zM A) r
  let d := fstT q
  let p' := fstT (fstT d)
  let k' := sndT (fstT d)
  let x' := fstT (fstT (sndT d))
  let zM' := sndT (fstT (sndT d))
  let A' := sndT (sndT d)
  let r' := sndT q
  let N' := compSum w k' x'
  let br' := blockOf w k' x' r'
  let bc' := blockOf w k' x' c
  have hEq : inst2 (mbuColBody w M) c q =
      monus one (sg (sg (monus br' bc') + sg (monus bc' br') * eqb (inst2 M (pairT br' bc') zM') zero) *
        sg (entry p' N' A' r' c)) := by
    rw [inst2_unfold]
    simp only [mbuColBody, subst_inst2, PTm.subst_monus, subst_one_local,
      PTm.subst_add, PTm.subst_mul, subst_eqb, subst_pairT, subst_blockOf,
      subst_compSum_local, subst_entry, subst_fstT, subst_sndT,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [br', bc', N', p', k', x', zM', A', r', d, sg]
  rw [hEq]
  have hd : Γ ⊢[PRAAx] d ≐ mbuPack p k x zM A := fst_pair _ _
  have hr : Γ ⊢[PRAAx] r' ≐ r := snd_pair _ _
  have hp : Γ ⊢[PRAAx] p' ≐ p := (fst_congr ((fst_congr hd).eqTrans (fst_pair _ _))).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] k' ≐ k := (snd_congr ((fst_congr hd).eqTrans (fst_pair _ _))).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] x' ≐ x := (fst_congr ((fst_congr ((snd_congr hd).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _))).eqTrans (fst_pair x zM)
  have hz : Γ ⊢[PRAAx] zM' ≐ zM := (snd_congr ((fst_congr ((snd_congr hd).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _))).eqTrans (snd_pair x zM)
  have hA : Γ ⊢[PRAAx] A' ≐ A := (snd_congr ((snd_congr hd).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ A)
  have hN : Γ ⊢[PRAAx] N' ≐ compSum w k x := by dsimp only [N']; ipra_rw [hk, hx] using [subst_compSum_local]
  have hbr : Γ ⊢[PRAAx] br' ≐ blockOf w k x r := by dsimp only [br']; ipra_rw [hk, hx, hr] using [subst_blockOf]
  have hbc : Γ ⊢[PRAAx] bc' ≐ blockOf w k x c := by dsimp only [bc']; ipra_rw [hk, hx] using [subst_blockOf]
  have hent : Γ ⊢[PRAAx] entry p' N' A' r' c ≐ entry p (compSum w k x) A r c := by
    ipra_rw [hp, hN, hA, hr] using [subst_entry]
  exact congrMonus (.eqRefl one) (congrMul
    (sg_congr (congrAdd (sg_congr (congrMonus hbr hbc))
      (congrMul (sg_congr (congrMonus hbc hbr))
        (Common.congrEqb (congrInst2 M (congrPairT hbr hbc) hz) (.eqRefl zero)))))
    (sg_congr hent))

private theorem mbuRowBody_at (w M : PTm 2) (p k x zM A r : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuRowBody w M) r (mbuPack p k x zM A) ≐
      allB (mbuColBody w M) (compSum w k x) (pairT (mbuPack p k x zM A) r) := by
  let d := mbuPack p k x zM A
  have hk : Γ ⊢[PRAAx] sndT (fstT d) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (fstT (sndT d)) ≐ x := (fst_congr ((fst_congr (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (fst_pair x zM)
  have hN : Γ ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (fstT (sndT d))) ≐ compSum w k x := by
    ipra_rw [hk, hx] using [subst_compSum_local]
  have hEq : inst2 (mbuRowBody w M) r d =
      allB (mbuColBody w M) (compSum w (sndT (fstT d)) (fstT (fstT (sndT d)))) (pairT d r) := by
    rw [inst2_unfold]
    simp only [mbuRowBody, subst_allB_local, subst_compSum_local, subst_pairT,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hN] using [subst_allB_local]

/-- Indicator `A ↦ [isMaskedBlockUpper w M p k x zM A] ∈ {0, 1}`. -/
def maskedBlockUpperInd (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let zM := sndT (sndT a)
  let N := compSum w k x
  allB (mbuRowBody w M) N (pairT (pairT p k) (pairT (pairT x zM) (var 0)))

private theorem maskedBlockUpperInd_at (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐
      allB (mbuRowBody w M) (compSum w k x) (mbuPack p k x zM A) := by
  ipra_eval [maskedBlockUpperInd, mbuData, mbuPack, subst_allB_local, subst_compSum_local]

/-- Indicator for invertible masked block-upper-triangular matrices in `GL_N(𝔽_p)`. -/
def maskedBlockUpperGLInd (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let N := compSum w k x
  frameTest p N N (var 0) * inst2 (maskedBlockUpperInd w M) (var 0) a

private theorem maskedBlockUpperGLInd_at (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM) ≐
      frameTest p (compSum w k x) (compSum w k x) A *
        inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hN : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by
    ipra_rw [hk, hx] using [subst_compSum_local]
  have hEq : inst2 (maskedBlockUpperGLInd w M) A a =
      frameTest (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)))
        (compSum w (sndT (fstT a)) (fstT (sndT a))) A *
      inst2 (maskedBlockUpperInd w M) A a := by
    rw [inst2_unfold]
    simp only [maskedBlockUpperGLInd, subst_inst2, PTm.subst_mul, subst_frameTest, subst_compSum_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hft : Γ ⊢[PRAAx] frameTest (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)))
      (compSum w (sndT (fstT a)) (fstT (sndT a))) A ≐
      frameTest p (compSum w k x) (compSum w k x) A := by
    ipra_rw [hp, hN] using [subst_frameTest]
  exact congrMul hft (.eqRefl _)

private theorem maskedBlockUpperInd_cases (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ zero ⋎
      inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ one := by
  have hat := maskedBlockUpperInd_at (Γ := Γ) w M p k x zM A
  exact .orE (all_cases (mbuRowBody w M) (compSum w k x) (mbuPack p k x zM A))
    (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))

/-- 11. Reflection equivalence for `maskedBlockUpperInd`. -/
theorem maskedBlockUpperInd_eq_one_iff (w M : PTm 2) (p k x zM A : PTm n) :
    (Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ one) ↔
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A) := by
  have hat := maskedBlockUpperInd_at (Γ := Γ) w M p k x zM A
  constructor
  · intro hone
    have hallr := hat.eqSymm.eqTrans hone
    unfold isMaskedBlockUpper
    ipra_enter [hr, hc, hforb] with [hallr]
      using [subst_lt, subst_blockOf, subst_compSum_local, subst_inst2, subst_pairT, subst_entry,
        subst_allB_local, subst_mbuPack]
    let p'' := Syn.shift (Syn.shift p); let k'' := Syn.shift (Syn.shift k)
    let x'' := Syn.shift (Syn.shift x); let zM'' := Syn.shift (Syn.shift zM)
    let A'' := Syn.shift (Syn.shift A); let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := (lt (blockOf w k'' x'' c) (blockOf w k'' x'' r) ⋎
        (lt (blockOf w k'' x'' r) (blockOf w k'' x'' c) ⋏
          inst2 M (pairT (blockOf w k'' x'' r) (blockOf w k'' x'' c)) zM'' ≐ zero)) ::
      lt c (compSum w k'' x'') :: lt r (compSum w k'' x'') :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hrow_ne := all_elim (mbuRowBody w M) hallr hr
    have hrow_one : Δ ⊢[PRAAx] allB (mbuColBody w M) (compSum w k'' x'') (pairT (mbuPack p'' k'' x'' zM'' A'') r) ≐ one := by
      refine .orE (all_cases (mbuColBody w M) (compSum w k'' x'') (pairT (mbuPack p'' k'' x'' zM'' A'') r)) ?_ Prf.hyp0
      exact .botE _ (hrow_ne.wk.impE ((mbuRowBody_at w M p'' k'' x'' zM'' A'' r).eqTrans Prf.hyp0))
    have hcol_ne := all_elim (mbuColBody w M) hrow_one hc
    have htest_one : Δ ⊢[PRAAx]
        monus one (sg (sg (monus (blockOf w k'' x'' r) (blockOf w k'' x'' c)) +
          sg (monus (blockOf w k'' x'' c) (blockOf w k'' x'' r)) *
            eqb (inst2 M (pairT (blockOf w k'' x'' r) (blockOf w k'' x'' c)) zM'') zero) *
          sg (entry p'' (compSum w k'' x'') A'' r c)) ≐ one := by
      let br := blockOf w k'' x'' r; let bc := blockOf w k'' x'' c
      let fm := sg (monus br bc) + sg (monus bc br) * eqb (inst2 M (pairT br bc) zM'') zero
      let e := entry p'' (compSum w k'' x'') A'' r c
      have hcases : Δ ⊢[PRAAx] monus one (sg fm * sg e) ≐ zero ⋎ monus one (sg fm * sg e) ≐ one := by
        refine .orE (sg_cases_local fm) ?_ ?_
        · exact .orI₂ ((congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (monus_zero one))
        · refine .orE (sg_cases_local e) ?_ ?_
          · exact .orI₂ ((congrMonus (.eqRefl one) ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one))).eqTrans (monus_zero one))
          · exact .orI₁ ((congrMonus (.eqRefl one) ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))).eqTrans (monus_self one))
      refine .orE hcases ?_ Prf.hyp0
      exact .botE _ (hcol_ne.wk.impE ((mbuColBody_at w M p'' k'' x'' zM'' A'' r c).eqTrans Prf.hyp0))
    exact ((mbuEntryTest_eq_one_iff _ _ _ _).mp htest_one).impE hforb
  · intro hspec
    refine hat.eqTrans (all_intro (mbuRowBody w M) ?_)
    ipra_enter [hr] with [hspec]
      using [subst_lt, subst_isMaskedBlockUpper, subst_compSum_local, subst_mbuPack]
    let p' := Syn.shift p; let k' := Syn.shift k; let x' := Syn.shift x
    let zM' := Syn.shift zM; let A' := Syn.shift A; let r : PTm (n + 1) := var 0
    have hrow_one : (lt r (compSum w k' x') :: List.map Fm.shift Γ) ⊢[PRAAx]
        allB (mbuColBody w M) (compSum w k' x') (pairT (mbuPack p' k' x' zM' A') r) ≐ one := by
      refine all_intro (mbuColBody w M) ?_
      ipra_enter [hc] with [hspec, hr]
        using [subst_lt, subst_isMaskedBlockUpper, subst_compSum_local, subst_mbuPack, subst_pairT]
      let p'' := Syn.shift p'; let k'' := Syn.shift k'; let x'' := Syn.shift x'
      let zM'' := Syn.shift zM'; let A'' := Syn.shift A'; let r' : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
      have htest := (mbuEntryTest_eq_one_iff
        (blockOf w k'' x'' r') (blockOf w k'' x'' c)
        (inst2 M (pairT (blockOf w k'' x'' r') (blockOf w k'' x'' c)) zM'')
        (entry p'' (compSum w k'' x'') A'' r' c)).mpr (.impI (isMaskedBlockUpper_at hspec.wk hr.wk hc.wk Prf.hyp0))
      have hval := (mbuColBody_at w M p'' k'' x'' zM'' A'' r' c).eqTrans htest
      exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
    have hval := (mbuRowBody_at w M p' k' x' zM' A' r).eqTrans hrow_one
    exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))

/-- 12. Block-splitting characterization of `isMaskedBlockUpper` at `succ k`. -/
theorem maskedBlockUpper_succ_iff (w M : PTm 2) {p N k x zM A : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ compSum w k x + inst2 w k x)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p (succ k) x zM A) ↔
    (Γ ⊢[PRAAx] botLeftBlock p N (compSum w k x) (inst2 w k x) A ≐ zero ⋏
      isMaskedBlockUpper w M p k x zM (topLeftBlock p N (compSum w k x) (inst2 w k x) A) ⋏
      isRowMaskedRect (colRowMask w M) p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM)
        (topRightBlock p N (compSum w k x) (inst2 w k x) A)) := by
  let m := compSum w k x
  let t := inst2 w k x
  have hsum_eq : Γ ⊢[PRAAx] compSum w (succ k) x ≐ N := (compSum_succ w k x).eqTrans hn.eqSymm
  have hparts := horizontal_parts h1 hn hA
  let L := rem A (size p N m)
  let R := quo A (size p N m)
  have hL_vp := vertical_parts h1 hn hparts.andE₁
  have hR_vp := vertical_parts h1 hn hparts.andE₂.andE₁
  constructor
  · intro hM
    have hbl : Γ ⊢[PRAAx] botLeftBlock p N m t A ≐ zero := by
      refine (blockUpper2_iff_triangular h1 hn hA).1.mp ?_
      unfold isBlockUpper2; dsimp only [m, t]
      ipra_enter [hr, hmr, hc] with [h1, hn, hsum_eq, hM]
        using [subst_lt, subst_le, subst_entry, subst_compSum_local]
      let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
      let k'' := Syn.shift (Syn.shift k); let x'' := Syn.shift (Syn.shift x)
      let zM'' := Syn.shift (Syn.shift zM); let A'' := Syn.shift (Syn.shift A)
      let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
      have hr_s : (lt c (compSum w k'' x'') :: le (compSum w k'' x'') r :: lt r N'' :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
          lt r (compSum w (succ k'') x'') :=
        lt_congr (.eqRefl r) hsum_eq.eqSymm hr
      have hc_s : (lt c (compSum w k'' x'') :: le (compSum w k'' x'') r :: lt r N'' :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
          lt c (compSum w (succ k'') x'') :=
        lt_congr (.eqRefl c) hsum_eq.eqSymm
          (lt_of_lt_of_le hc (le_congr (.eqRefl _) hn.eqSymm (le_add_right _ _)))
      have hbr := blockOf_succ_ge w hmr hr_s
      have hbc_eq := blockOf_succ_lt w hc
      have hbc_lt := (blockOf_lt w hc).andE₁
      have hforb : (lt c (compSum w k'' x'') :: le (compSum w k'' x'') r :: lt r N'' :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
          lt (blockOf w (succ k'') x'' c) (blockOf w (succ k'') x'' r) ⋎
          (lt (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c) ⋏
            inst2 M (pairT (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c)) zM'' ≐ zero) :=
        .orI₁ (lt_congr hbc_eq.eqSymm hbr.eqSymm hbc_lt)
      exact (entry_congr_size hsum_eq.eqSymm).eqTrans (isMaskedBlockUpper_at hM hr_s hc_s hforb)
    have hD : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM (topLeftBlock p N m t A) := by
      unfold isMaskedBlockUpper; dsimp only [m, t]
      ipra_enter [hr, hc, hforb] with [h1, hn, hsum_eq, hM, hparts, hL_vp]
        using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_topLeftBlock]
      let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
      let k'' := Syn.shift (Syn.shift k); let x'' := Syn.shift (Syn.shift x)
      let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''
      let A'' := Syn.shift (Syn.shift A); let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
      have hr_s : _ ⊢[PRAAx] lt r (compSum w (succ k'') x'') :=
        lt_of_lt_of_le hr (le_congr (.eqRefl _) (compSum_succ w k'' x'').eqSymm (le_add_right m'' t''))
      have hc_s : _ ⊢[PRAAx] lt c (compSum w (succ k'') x'') :=
        lt_of_lt_of_le hc (le_congr (.eqRefl _) (compSum_succ w k'' x'').eqSymm (le_add_right m'' t''))
      have hbr := blockOf_succ_lt w hr
      have hbc := blockOf_succ_lt w hc
      have hforb' : _ ⊢[PRAAx]
          lt (blockOf w (succ k'') x'' c) (blockOf w (succ k'') x'' r) ⋎
          (lt (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c) ⋏
            inst2 M (pairT (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c)) (Syn.shift (Syn.shift zM)) ≐ zero) :=
        .orE hforb (.orI₁ (lt_congr hbc.wk.eqSymm hbr.wk.eqSymm Prf.hyp0))
          (.orI₂ (.andI (lt_congr hbr.wk.eqSymm hbc.wk.eqSymm Prf.hyp0.andE₁)
            ((congrInst2 M (congrPairT hbr.wk hbc.wk) (.eqRefl _)).eqTrans Prf.hyp0.andE₂)))
      have hA0 := isMaskedBlockUpper_at hM hr_s hc_s hforb'
      have hrN : _ ⊢[PRAAx] lt r N'' := lt_congr (.eqRefl r) hsum_eq hr_s
      have h1e := upperPart_at h1 hn hparts.andE₁ hr hc
      have h2e := horizontal_left (rem A'' (size p'' N'' m'')) (quo A'' (size p'' N'' m'')) h1 hrN hc
      have h3e := entry_congr_mat (p := p'') (N := N'') (r := r) (c := c) hparts.andE₂.andE₂
      have hN_s : _ ⊢[PRAAx] entry p'' N'' A'' r c ≐ entry p'' (compSum w (succ k'') x'') A'' r c :=
        entry_congr_size hsum_eq.eqSymm
      exact h1e.eqTrans (h2e.eqSymm.eqTrans (h3e.eqTrans (hN_s.eqTrans hA0)))
    have hX : Γ ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p m t (colRowMaskData k k x zM) (topRightBlock p N m t A) := by
      unfold isRowMaskedRect; dsimp only [m, t]
      ipra_enter [hr, hc, hz] with [h1, hn, hsum_eq, hM, hparts]
        using [subst_lt, subst_inst2, subst_entry, subst_colRowMaskData, subst_topRightBlock, subst_compSum_local]
      let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
      let k'' := Syn.shift (Syn.shift k); let x'' := Syn.shift (Syn.shift x)
      let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''
      let zM'' := Syn.shift (Syn.shift zM); let A'' := Syn.shift (Syn.shift A)
      let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
      have hr_s : _ ⊢[PRAAx] lt r (compSum w (succ k'') x'') :=
        lt_of_lt_of_le hr (le_congr (.eqRefl _) (compSum_succ w k'' x'').eqSymm (le_add_right m'' t''))
      have hmc_s : _ ⊢[PRAAx] lt (m'' + c) (compSum w (succ k'') x'') :=
        lt_congr (.eqRefl _) (compSum_succ w k'' x'').eqSymm (LeanProofs.IPRA.Order.add_lt_add_left m'' hc)
      have hbr := blockOf_succ_lt w hr
      have hbc := blockOf_succ_ge w (le_add_right m'' c) hmc_s
      have hbr_lt := (blockOf_lt w hr).andE₁
      have hm0 : _ ⊢[PRAAx] inst2 M (pairT (blockOf w k'' x'' r) k'') zM'' ≐ zero :=
        (colRowMask_at w M k'' k'' x'' zM'' r).eqSymm.eqTrans hz
      have hA0 := isMaskedBlockUpper_at hM hr_s hmc_s
        (.orI₂ (.andI (lt_congr hbr.eqSymm hbc.eqSymm hbr_lt)
          ((congrInst2 M (congrPairT hbr hbc) (.eqRefl zM'')).eqTrans hm0)))
      have hrN : _ ⊢[PRAAx] lt r N'' := lt_congr (.eqRefl r) hsum_eq hr_s
      have h1e := upperPart_at h1 hn hparts.andE₂.andE₁ hr hc
      have h2e := horizontal_right (quo A'' (size p'' N'' m'')) c h1 hparts.andE₁ hrN
      have h3e := entry_congr_mat (p := p'') (N := N'') (r := r) (c := m'' + c) hparts.andE₂.andE₂
      exact h1e.eqTrans (h2e.eqSymm.eqTrans (h3e.eqTrans ((entry_congr_size hsum_eq.eqSymm).eqTrans hA0)))
    exact .andI hbl (.andI hD hX)
  · intro htriple
    have hbl := htriple.andE₁
    have hD := htriple.andE₂.andE₁
    have hX := htriple.andE₂.andE₂
    have hbu := (blockUpper2_iff_triangular h1 hn hA).1.mpr hbl
    unfold isBlockUpper2 at hbu; dsimp only [m, t] at hbu
    unfold isMaskedBlockUpper
    ipra_enter [hr, hc, hforb] with [h1, hn, hsum_eq, hbu, hD, hX, hparts]
      using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_up_shift_raw,
        subst_isMaskedBlockUpper, subst_isRowMaskedRect, subst_topLeftBlock, subst_topRightBlock,
        subst_colRowMaskData, subst_size, subst_horizontal]
    let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
    let k'' := Syn.shift (Syn.shift k); let x'' := Syn.shift (Syn.shift x)
    let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''
    let zM'' := Syn.shift (Syn.shift zM); let A'' := Syn.shift (Syn.shift A)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ0 := (lt (blockOf w (succ k'') x'' c) (blockOf w (succ k'') x'' r) ⋎
      (lt (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c) ⋏
        inst2 M (pairT (blockOf w (succ k'') x'' r) (blockOf w (succ k'') x'' c)) zM'' ≐ zero)) ::
      lt c (compSum w (succ k'') x'') :: lt r (compSum w (succ k'') x'') :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hrN : Δ0 ⊢[PRAAx] lt r N'' := lt_congr (.eqRefl r) hsum_eq hr
    have hcN : Δ0 ⊢[PRAAx] lt c N'' := lt_congr (.eqRefl c) hsum_eq hc
    refine .orE (lt_or_le r m'') ?_ ?_
    · refine .orE (lt_or_le c m'') ?_ ?_
      · let Δ2 := lt c m'' :: lt r m'' :: Δ0
        have hr2 : Δ2 ⊢[PRAAx] lt r m'' := Prf.hyp1
        have hc2 : Δ2 ⊢[PRAAx] lt c m'' := Prf.hyp0
        have hbr : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' r ≐ blockOf w k'' x'' r := blockOf_succ_lt w hr2
        have hbc : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' c ≐ blockOf w k'' x'' c := blockOf_succ_lt w hc2
        have hforb' : Δ2 ⊢[PRAAx]
            lt (blockOf w k'' x'' c) (blockOf w k'' x'' r) ⋎
            (lt (blockOf w k'' x'' r) (blockOf w k'' x'' c) ⋏
              inst2 M (pairT (blockOf w k'' x'' r) (blockOf w k'' x'' c)) zM'' ≐ zero) :=
          .orE hforb.wk.wk (.orI₁ (lt_congr hbc.wk hbr.wk Prf.hyp0))
            (.orI₂ (.andI (lt_congr hbr.wk hbc.wk Prf.hyp0.andE₁)
              ((congrInst2 M (congrPairT hbr.wk.eqSymm hbc.wk.eqSymm) (.eqRefl zM'')).eqTrans Prf.hyp0.andE₂)))
        have hD0 := isMaskedBlockUpper_at hD.wk.wk hr2 hc2 hforb'
        have h1e : Δ2 ⊢[PRAAx] entry p'' N'' A'' r c ≐ entry p'' N'' (horizontal p'' N'' m'' (rem A'' (size p'' N'' m'')) (quo A'' (size p'' N'' m''))) r c :=
          entry_congr_mat (p := p'') (N := N'') (r := r) (c := c) hparts.wk.wk.andE₂.andE₂.eqSymm
        have h2e := horizontal_left (rem A'' (size p'' N'' m'')) (quo A'' (size p'' N'' m'')) h1.wk.wk hrN.wk.wk hc2
        have h3e := upperPart_at h1.wk.wk hn.wk.wk hparts.wk.wk.andE₁ hr2 hc2
        exact (entry_congr_size hsum_eq.wk.wk).eqTrans (h1e.eqTrans (h2e.eqTrans (h3e.eqSymm.eqTrans hD0)))
      · let Δ2 := le m'' c :: lt r m'' :: Δ0
        have hr2 : Δ2 ⊢[PRAAx] lt r m'' := Prf.hyp1
        have hcm : Δ2 ⊢[PRAAx] le m'' c := Prf.hyp0
        have hbr : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' r ≐ blockOf w k'' x'' r := blockOf_succ_lt w hr2
        have hbc : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' c ≐ k'' := blockOf_succ_ge w hcm hc.wk.wk
        have hbr_lt : Δ2 ⊢[PRAAx] lt (blockOf w k'' x'' r) k'' := (blockOf_lt w hr2).andE₁
        have hm0 : Δ2 ⊢[PRAAx] inst2 M (pairT (blockOf w k'' x'' r) k'') zM'' ≐ zero := by
          refine .orE hforb.wk.wk ?_ ?_
          · exact .botE _ (lt_irrefl k'' Fm.bot (LeanProofs.IPRA.Order.lt_trans (lt_congr hbc.wk hbr.wk Prf.hyp0) hbr_lt.wk))
          · exact (congrInst2 M (congrPairT hbr.wk.eqSymm hbc.wk.eqSymm) (.eqRefl zM'')).eqTrans Prf.hyp0.andE₂
        let j := monus c m''
        have hc_eq : Δ2 ⊢[PRAAx] c ≐ m'' + j := eq_add_of_le hcm
        have hj_lt : Δ2 ⊢[PRAAx] lt j t'' := LeanProofs.IPRA.Order.lt_of_add_lt_add_left (lt_congr hc_eq hn.wk.wk hcN.wk.wk)
        have hz_mask : Δ2 ⊢[PRAAx] inst2 (colRowMask w M) r (colRowMaskData k'' k'' x'' zM'') ≐ zero :=
          (colRowMask_at w M k'' k'' x'' zM'' r).eqTrans hm0
        have hX0 : Δ2 ⊢[PRAAx] entry p'' m'' (topRightBlock p'' N'' m'' t'' A'') r j ≐ zero := by
          have hX2 : Δ2 ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p'' m'' t'' (colRowMaskData k'' k'' x'' zM'') (topRightBlock p'' N'' m'' t'' A'') := hX.wk.wk
          have h1q := Prf.allE r hX2
          simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst2,
            subst_entry, subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
            Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1q
          have h2q := Prf.allE j (h1q.impE hr2)
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
            subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
            Syn.subst_var, Syn.inst, Fin.cases_zero] at h2q
          have hidx_eq : Syn.subst (Syn.inst j)
              (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r var i_1)) 1) = r := by
            change Syn.subst (Syn.inst j) (Syn.subst (fun i => var i.succ) r) = r
            exact subst_inst_shift_raw j r
          rw [hidx_eq] at h2q
          exact (h2q.impE hj_lt).impE hz_mask
        have h1e : Δ2 ⊢[PRAAx] entry p'' N'' A'' r c ≐ entry p'' N'' (horizontal p'' N'' m'' (rem A'' (size p'' N'' m'')) (quo A'' (size p'' N'' m''))) r c :=
          entry_congr_mat (p := p'') (N := N'') (r := r) (c := c) hparts.wk.wk.andE₂.andE₂.eqSymm
        have h2e := (entry_congr_col' hc_eq).eqTrans (horizontal_right (quo A'' (size p'' N'' m'')) j h1.wk.wk hparts.wk.wk.andE₁ hrN.wk.wk)
        have h3e := upperPart_at h1.wk.wk hn.wk.wk hparts.wk.wk.andE₂.andE₁ hr2 hj_lt
        exact (entry_congr_size hsum_eq.wk.wk).eqTrans (h1e.eqTrans (h2e.eqTrans (h3e.eqSymm.eqTrans hX0)))
    · refine .orE (lt_or_le c m'') ?_ ?_
      · let Δ2 := lt c m'' :: le m'' r :: Δ0
        have hbu2 : Δ2 ⊢[PRAAx] _ := hbu.wk.wk
        have h1q := Prf.allE r hbu2
        simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_le, subst_entry,
          subst_compSum_local, subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1q
        have hle_mr : Δ2 ⊢[PRAAx] le (compSum w k'' x'') r := Prf.hyp1
        have h2q := Prf.allE c ((h1q.impE hrN.wk.wk).impE hle_mr)
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_compSum_local,
          subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Syn.inst, Fin.cases_zero] at h2q
        have hidx_eq : Syn.subst (Syn.inst c)
            (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r var i_1)) 1) = r := by
          change Syn.subst (Syn.inst c) (Syn.subst (fun i => var i.succ) r) = r
          exact subst_inst_shift_raw c r
        rw [hidx_eq] at h2q
        exact (entry_congr_size hsum_eq.wk.wk).eqTrans (h2q.impE Prf.hyp0)
      · let Δ2 := le m'' c :: le m'' r :: Δ0
        have hbr : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' r ≐ k'' := blockOf_succ_ge w Prf.hyp1 hr.wk.wk
        have hbc : Δ2 ⊢[PRAAx] blockOf w (succ k'') x'' c ≐ k'' := blockOf_succ_ge w Prf.hyp0 hc.wk.wk
        exact .orE hforb.wk.wk
          (.botE _ (lt_irrefl k'' Fm.bot (lt_congr hbc.wk hbr.wk Prf.hyp0)))
          (.botE _ (lt_irrefl k'' Fm.bot (lt_congr hbr.wk hbc.wk Prf.hyp0.andE₁)))

private def mbuTripleInd (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let zM := sndT (sndT a)
  let m := compSum w k x
  let t := inst2 w k x
  let smm := size p m m
  let smt := size p m t
  let D := rem (var 0) smm
  let q := quo (var 0) smm
  let X := rem q smt
  let T := quo q smt
  inst2 (maskedBlockUpperGLInd w M) D (mbuData p k x zM) *
    (inst2 (rowMaskRectInd (colRowMask w M)) X (rowMaskRectData p m t (colRowMaskData k k x zM)) *
      frameTest p t t T)

private def mbuTailInd (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let zM := sndT (sndT a)
  let m := compSum w k x
  let t := inst2 w k x
  let smt := size p m t
  let X := rem (var 0) smt
  let T := quo (var 0) smt
  inst2 (rowMaskRectInd (colRowMask w M)) X (rowMaskRectData p m t (colRowMaskData k k x zM)) *
    frameTest p t t T

private theorem mbuTripleInd_at (w M : PTm 2) (p k x zM c : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuTripleInd w M) c (mbuData p k x zM) ≐
      inst2 (maskedBlockUpperGLInd w M) (rem c (size p (compSum w k x) (compSum w k x))) (mbuData p k x zM) *
        (inst2 (rowMaskRectInd (colRowMask w M))
            (rem (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x)))
            (rowMaskRectData p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM)) *
          frameTest p (inst2 w k x) (inst2 w k x)
            (quo (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x)))) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hz : Γ ⊢[PRAAx] sndT (sndT a) ≐ zM := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x zM)
  have hm : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by ipra_rw [hk, hx] using [subst_compSum_local]
  have ht : Γ ⊢[PRAAx] inst2 w (sndT (fstT a)) (fstT (sndT a)) ≐ inst2 w k x := congrInst2 w hk hx
  have hsmm : Γ ⊢[PRAAx] size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) ≐ size p (compSum w k x) (compSum w k x) := by ipra_rw [hp, hm] using [subst_size]
  have hsmt : Γ ⊢[PRAAx] size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) ≐ size p (compSum w k x) (inst2 w k x) := by ipra_rw [hp, hm, ht] using [subst_size]
  have hmbu : Γ ⊢[PRAAx] mbuData (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) ≐ a := by
    ipra_rw [hp, hk, hx, hz] using [subst_mbuData]
  have hEq : inst2 (mbuTripleInd w M) c a =
      inst2 (maskedBlockUpperGLInd w M) (rem c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a)))))
        (mbuData (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))) *
        (inst2 (rowMaskRectInd (colRowMask w M))
            (rem (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))))
            (rowMaskRectData (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (colRowMaskData (sndT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)))) *
          frameTest (fstT (fstT a)) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))
            (quo (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))))) := by
    rw [inst2_unfold]
    simp only [mbuTripleInd, subst_inst2, subst_mbuData, PTm.subst_mul, subst_compSum_local, subst_size,
      subst_rem_local, subst_quo_local, subst_rowMaskRectData, subst_colRowMaskData,
      subst_frameTest, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hEq]
  have hr1 : Γ ⊢[PRAAx] rem c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a)))) ≐ rem c (size p (compSum w k x) (compSum w k x)) := congrAp2 remF (.eqRefl c) hsmm
  have hq1 : Γ ⊢[PRAAx] quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a)))) ≐ quo c (size p (compSum w k x) (compSum w k x)) := congrAp2 quoF (.eqRefl c) hsmm
  have hX : Γ ⊢[PRAAx] rem (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))) ≐ rem (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x)) := congrAp2 remF hq1 hsmt
  have hT : Γ ⊢[PRAAx] quo (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))) ≐ quo (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x)) := congrAp2 quoF hq1 hsmt
  have hdata : Γ ⊢[PRAAx] rowMaskRectData (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (colRowMaskData (sndT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))) ≐ rowMaskRectData p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM) := by
    ipra_rw [hp, hm, ht, hk, hx, hz] using [subst_rowMaskRectData, subst_colRowMaskData]
  have hft : Γ ⊢[PRAAx] frameTest (fstT (fstT a)) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (quo (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))))) ≐ frameTest p (inst2 w k x) (inst2 w k x) (quo (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x))) := by
    ipra_rw [hT, hp, ht] using [subst_frameTest]
  exact congrMul (congrInst2 (maskedBlockUpperGLInd w M) hr1 hmbu)
    (congrMul (congrInst2 (rowMaskRectInd (colRowMask w M)) hX hdata) hft)

private theorem mbuTailInd_at (w M : PTm 2) (p k x zM q : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuTailInd w M) q (mbuData p k x zM) ≐
      inst2 (rowMaskRectInd (colRowMask w M))
          (rem q (size p (compSum w k x) (inst2 w k x)))
          (rowMaskRectData p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM)) *
        frameTest p (inst2 w k x) (inst2 w k x)
          (quo q (size p (compSum w k x) (inst2 w k x))) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hz : Γ ⊢[PRAAx] sndT (sndT a) ≐ zM := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x zM)
  have hm : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by ipra_rw [hk, hx] using [subst_compSum_local]
  have ht : Γ ⊢[PRAAx] inst2 w (sndT (fstT a)) (fstT (sndT a)) ≐ inst2 w k x := congrInst2 w hk hx
  have hsmt : Γ ⊢[PRAAx] size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) ≐ size p (compSum w k x) (inst2 w k x) := by ipra_rw [hp, hm, ht] using [subst_size]
  have hEq : inst2 (mbuTailInd w M) q a =
      inst2 (rowMaskRectInd (colRowMask w M))
          (rem q (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))))
          (rowMaskRectData (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (colRowMaskData (sndT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)))) *
        frameTest (fstT (fstT a)) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))
          (quo q (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))))) := by
    rw [inst2_unfold]
    simp only [mbuTailInd, subst_inst2, PTm.subst_mul, subst_compSum_local, subst_size,
      subst_rem_local, subst_quo_local, subst_rowMaskRectData, subst_colRowMaskData,
      subst_frameTest, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hEq]
  have hX : Γ ⊢[PRAAx] rem q (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))) ≐ rem q (size p (compSum w k x) (inst2 w k x)) := congrAp2 remF (.eqRefl q) hsmt
  have hT : Γ ⊢[PRAAx] quo q (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))) ≐ quo q (size p (compSum w k x) (inst2 w k x)) := congrAp2 quoF (.eqRefl q) hsmt
  have hdata : Γ ⊢[PRAAx] rowMaskRectData (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (colRowMaskData (sndT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))) ≐ rowMaskRectData p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM) := by
    ipra_rw [hp, hm, ht, hk, hx, hz] using [subst_rowMaskRectData, subst_colRowMaskData]
  have hft : Γ ⊢[PRAAx] frameTest (fstT (fstT a)) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) (quo q (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))))) ≐ frameTest p (inst2 w k x) (inst2 w k x) (quo q (size p (compSum w k x) (inst2 w k x))) := by
    ipra_rw [hT, hp, ht] using [subst_frameTest]
  exact congrMul (congrInst2 (rowMaskRectInd (colRowMask w M)) hX hdata) hft

private def mbuEncBody (w : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let m := compSum w k x
  let t := inst2 w k x
  let N := m + t
  topLeftBlock p N m t (var 0) +
    size p m m * (topRightBlock p N m t (var 0) + size p m t * botRightBlock p N m t (var 0))

private def mbuDecBody (w : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let m := compSum w k x
  let t := inst2 w k x
  let N := m + t
  let smm := size p m m
  let smt := size p m t
  let D := rem (var 0) smm
  let q := quo (var 0) smm
  let X := rem q smt
  let T := quo q smt
  triangular p N m t D X T

private theorem mbuEncBody_at (w : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuEncBody w) A (mbuData p k x zM) ≐
      topLeftBlock p (compSum w k x + inst2 w k x) (compSum w k x) (inst2 w k x) A +
        size p (compSum w k x) (compSum w k x) *
          (topRightBlock p (compSum w k x + inst2 w k x) (compSum w k x) (inst2 w k x) A +
            size p (compSum w k x) (inst2 w k x) *
              botRightBlock p (compSum w k x + inst2 w k x) (compSum w k x) (inst2 w k x) A) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hm : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by ipra_rw [hk, hx] using [subst_compSum_local]
  have ht : Γ ⊢[PRAAx] inst2 w (sndT (fstT a)) (fstT (sndT a)) ≐ inst2 w k x := congrInst2 w hk hx
  have hEq : inst2 (mbuEncBody w) A a =
      topLeftBlock (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)) + inst2 w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) A +
        size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) *
          (topRightBlock (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)) + inst2 w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) A +
            size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) *
              botRightBlock (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)) + inst2 w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))) A) := by
    rw [inst2_unfold]
    simp only [mbuEncBody, subst_inst2, PTm.subst_add, PTm.subst_mul, subst_compSum_local, subst_size,
      subst_topLeftBlock, subst_topRightBlock, subst_botRightBlock, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hp, hm, ht] using [subst_topLeftBlock, subst_topRightBlock, subst_botRightBlock, subst_size]

private theorem mbuDecBody_at (w : PTm 2) (p k x zM c : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuDecBody w) c (mbuData p k x zM) ≐
      triangular p (compSum w k x + inst2 w k x) (compSum w k x) (inst2 w k x)
        (rem c (size p (compSum w k x) (compSum w k x)))
        (rem (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x)))
        (quo (quo c (size p (compSum w k x) (compSum w k x))) (size p (compSum w k x) (inst2 w k x))) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hm : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by ipra_rw [hk, hx] using [subst_compSum_local]
  have ht : Γ ⊢[PRAAx] inst2 w (sndT (fstT a)) (fstT (sndT a)) ≐ inst2 w k x := congrInst2 w hk hx
  have hEq : inst2 (mbuDecBody w) c a =
      triangular (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)) + inst2 w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))
        (rem c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a)))))
        (rem (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a)))))
        (quo (quo c (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (compSum w (sndT (fstT a)) (fstT (sndT a))))) (size (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a))) (inst2 w (sndT (fstT a)) (fstT (sndT a))))) := by
    rw [inst2_unfold]
    simp only [mbuDecBody, subst_inst2, PTm.subst_add, subst_compSum_local, subst_size,
      subst_triangular, subst_rem_local, subst_quo_local, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hp, hm, ht] using [subst_triangular, subst_rem_local, subst_quo_local, subst_size]

private def frameIndBody_local : PTm 2 :=
  let a := var 1
  frameTest (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0)

private theorem frameIndBody_local_at (p N k M : PTm n) :
    Γ ⊢[PRAAx] inst2 frameIndBody_local M (pairT p (pairT N k)) ≐ frameTest p N k M := by
  ipra_eval [frameIndBody_local, subst_frameTest]

private theorem sg_mul_sg (a b : PTm n) :
    Γ ⊢[PRAAx] sg (a * b) ≐ sg a * sg b := by
  refine .orE (sg_cases_local a) ?_ ?_
  · let Δ0 := (sg a ≐ zero) :: Γ
    have ha0 : Δ0 ⊢[PRAAx] a ≐ zero := eq_zero_of_sg_zero Prf.hyp0
    exact (sg_congr ((congrMul ha0 (.eqRefl b)).eqTrans (zero_mul b))).eqTrans
      (sg_zero.eqTrans ((congrMul Prf.hyp0 (.eqRefl (sg b))).eqTrans (zero_mul (sg b))).eqSymm)
  · let Δ1 := (sg a ≐ one) :: Γ
    refine .orE (sg_cases_local b) ?_ ?_
    · let Δ10 := (sg b ≐ zero) :: Δ1
      have hb0 : Δ10 ⊢[PRAAx] b ≐ zero := eq_zero_of_sg_zero Prf.hyp0
      exact (sg_congr ((congrMul (.eqRefl a) hb0).eqTrans (mul_zero a))).eqTrans
        (sg_zero.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one)).eqSymm)
    · let Δ11 := (sg b ≐ one) :: Δ1
      have ha1 : Δ11 ⊢[PRAAx] le one a := by
        refine .orE (lt_or_le a one) ?_ Prf.hyp0
        exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (Prf.hyp2.eqSymm.eqTrans ((sg_congr (eq_zero_of_lt_one Prf.hyp0)).eqTrans sg_zero)))
      have hb1 : Δ11 ⊢[PRAAx] le one b := by
        refine .orE (lt_or_le b one) ?_ Prf.hyp0
        exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (Prf.hyp1.eqSymm.eqTrans ((sg_congr (eq_zero_of_lt_one Prf.hyp0)).eqTrans sg_zero)))
      have hab1 : Δ11 ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
        Common.pos_of_one_le (le_congr (one_mul one) (.eqRefl (a * b)) (Common.mul_le_mul ha1 hb1))
      exact (sg_congr hab1).eqTrans ((sg_succ _).eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)).eqSymm)

/-- 13. Exact `GL_N(𝔽_p)` cardinality of masked block-upper-triangular matrices (inductive `.QF` form). -/
private theorem maskedBlockUpper_gl_card_upto (w M : PTm 2) {p K k x zM : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M K zM) :
    Γ ⊢[PRAAx] le k K ⟶
      rank (maskedBlockUpperGLInd w M) (size p (compSum w k x) (compSum w k x)) (mbuData p k x zM) ≐
        pw p (maskedUpperArea w M k x zM) * compProdGLOrder w p k x := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  ipra_induct k using [subst_le, subst_size, subst_compSum_local, subst_mbuData,
    subst_pw_local, subst_maskedUpperArea, subst_compProdGLOrder_local]
  · refine .impI ?_
    have hN0 := compSum_zero (Γ := le zero K :: Γ) w x
    have hsz0 : le zero K :: Γ ⊢[PRAAx] size p (compSum w zero x) (compSum w zero x) ≐ one := by
      ipra_rw [hN0] using [subst_size]
      exact size_zero_cols p zero
    have harea0 : le zero K :: Γ ⊢[PRAAx] maskedUpperArea w M zero x zM ≐ zero := sum_zero _ _
    have hprod0 : le zero K :: Γ ⊢[PRAAx] compProdGLOrder w p zero x ≐ one := prod_zero _ _
    have hL : le zero K :: Γ ⊢[PRAAx] rank (maskedBlockUpperGLInd w M) (size p (compSum w zero x) (compSum w zero x)) (mbuData p zero x zM) ≐ one := by
      unfold rank
      refine (congrAp2 (sumF (sgB (maskedBlockUpperGLInd w M))) hsz0 (.eqRefl _)).eqTrans ?_
      refine (sum_succ (sgB (maskedBlockUpperGLInd w M)) zero (mbuData p zero x zM)).eqTrans ?_
      have hft0 : le zero K :: Γ ⊢[PRAAx] frameTest p (compSum w zero x) (compSum w zero x) zero ≐ one := by
        ipra_rw [hN0] using [subst_frameTest]
        exact frameTest_zero p zero h1.wk
      have hmb0 : le zero K :: Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w M) zero (mbuData p zero x zM) ≐ one := by
        refine (maskedBlockUpperInd_at w M p zero x zM zero).eqTrans ?_
        ipra_rw [hN0] using [subst_allB_local]
        exact allB_zero _ _
      have hv0 : le zero K :: Γ ⊢[PRAAx] inst2 (sgB (maskedBlockUpperGLInd w M)) zero (mbuData p zero x zM) ≐ one := by
        rw [inst2_sgB]
        exact (sg_congr ((maskedBlockUpperGLInd_at w M p zero x zM zero).eqTrans
          ((congrMul hft0 hmb0).eqTrans (one_mul one)))).eqTrans (sg_succ zero)
      exact (congrAdd (sum_zero _ _) hv0).eqTrans (zero_add one)
    have hR : _ ⊢[PRAAx] pw p (maskedUpperArea w M zero x zM) * compProdGLOrder w p zero x ≐ one :=
      (congrMul ((congrAp2 powF harea0 (.eqRefl p)).eqTrans (pw_zero p)) hprod0).eqTrans (one_mul one)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hp, h1, hbool] using [subst_le, subst_size, subst_compSum_local, subst_mbuData,
      subst_pw_local, subst_maskedUpperArea, subst_compProdGLOrder_local]
    ipra_scope k' sh Δ shifting [p, K, x, zM]
    refine .impI ?_
    let Δs := le (succ k') K' :: Δ
    have hle_k : Δs ⊢[PRAAx] le k' K' := le_trans (le_succ_self k') Prf.hyp0
    have hlt_K : Δs ⊢[PRAAx] lt k' K' := Prf.hyp0
    have hp' : Δs ⊢[PRAAx] prime p' := hp.wk
    have h1' : Δs ⊢[PRAAx] le one p' := h1.wk
    have hbool_s : Δs ⊢[PRAAx] isBoolBlockMask M K' zM' := hbool.wk
    have hbool' : Δs ⊢[PRAAx] isBoolBlockMask M (succ k') zM' := by
      unfold isBoolBlockMask
      ipra_enter [ha, hb, hab] with [hbool_s, hlt_K] using [subst_lt, subst_inst2, subst_pairT]
      let k'' := Syn.shift (Syn.shift k')
      exact isBoolBlockMask_at hbool_s
        (lt_of_lt_of_le ha hlt_K)
        (lt_of_lt_of_le hb hlt_K) hab
    let ih_eq := ih.wk.impE hle_k
    let m := compSum w k' x'
    let t := inst2 w k' x'
    let N := m + t
    have hn : Δs ⊢[PRAAx] compSum w (succ k') x' ≐ N := compSum_succ w k' x'
    have hsz_succ : Δs ⊢[PRAAx] size p' (compSum w (succ k') x') (compSum w (succ k') x') ≐ size p' N N := by
      ipra_rw [hn] using [subst_size]
    have hrow_bool : Δs ⊢[PRAAx] isBoolRowMask (colRowMask w M) m (colRowMaskData k' k' x' zM') := by
      unfold isBoolRowMask; dsimp only [m]
      ipra_enter [hr] with [hbool'] using [subst_lt, subst_inst2, subst_colRowMaskData, subst_compSum_local]
      let k'' := Syn.shift k'; let x'' := Syn.shift x'; let zM'' := Syn.shift zM'
      let r : PTm (n + 2) := var 0
      have hblt := (blockOf_lt w hr).andE₁
      have hbc := isBoolBlockMask_at hbool' (LeanProofs.IPRA.Order.lt_trans hblt (lt_succ_self k'')) (lt_succ_self k'') hblt
      have hat := colRowMask_at (Γ := lt r (compSum w k'' x'') :: List.map Fm.shift Δs) w M k'' k'' x'' zM'' r
      exact .orE hbc (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))
    have hreidx : Δs ⊢[PRAAx]
        rank (maskedBlockUpperGLInd w M) (size p' N N) (mbuData p' (succ k') x' zM') ≐
        rank (mbuTripleInd w M) (size p' m m * (size p' m t * size p' t t)) (mbuData p' k' x' zM') := by
      dsimp only [N, m, t]
      refine rank_eq_via (F := mbuEncBody w) (G := mbuDecBody w)
        (u := mbuData p' k' x' zM') (v := mbuData p' k' x' zM') ?_ ?_
      · unfold retractsVia; dsimp only [m, t, N]
        ipra_enter [hA, hne] with [hp', h1', hn]
          using [subst_size, subst_mbuData, subst_inst2, subst_compSum_local, PTm.subst_add]
        let p'' := Syn.shift p'; let k'' := Syn.shift k'; let x'' := Syn.shift x'; let zM'' := Syn.shift zM'
        let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''; let N'' := m'' + t''
        let smm := size p'' m'' m''; let smt := size p'' m'' t''; let stt := size p'' t'' t''
        let A : PTm (n + 2) := var 0
        let Δ2 := neg (inst2 (maskedBlockUpperGLInd w M) A (mbuData p'' (succ k'') x'' zM'') ≐ zero) ::
          lt A (size p'' N'' N'') :: List.map Fm.shift Δs
        have hat := maskedBlockUpperGLInd_at (Γ := Δ2) w M p'' (succ k'') x'' zM'' A
        have hboth : Δ2 ⊢[PRAAx] frameTest p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A ≐ one ⋏
            inst2 (maskedBlockUpperInd w M) A (mbuData p'' (succ k'') x'' zM'') ≐ one := by
          refine .orE (frameTest_cases p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A) ?_ ?_
          · exact .botE _ (hne.wk.impE (hat.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))))
          · refine .orE (maskedBlockUpperInd_cases w M p'' (succ k'') x'' zM'' A) ?_ (.andI Prf.hyp1 Prf.hyp0)
            exact .botE _ (hne.wk.wk.impE (hat.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one))))
        have hn2 : Δ2 ⊢[PRAAx] compSum w (succ k'') x'' ≐ N'' := compSum_succ w k'' x''
        have hftN : Δ2 ⊢[PRAAx] frameTest p'' N'' N'' A ≐ one := by
          have he := hboth.andE₁
          ipra_rw [hn2] at he using [subst_frameTest]
          exact he
        have hM_succ := (maskedBlockUpperInd_eq_one_iff w M p'' (succ k'') x'' zM'' A).mp hboth.andE₂
        have hsplit := (maskedBlockUpper_succ_iff w M h1' (.eqRefl N'') hA).mp hM_succ
        have hA_tri := (blockUpper2_iff_triangular h1' (.eqRefl N'') hA).2 hsplit.andE₁
        let D := topLeftBlock p'' N'' m'' t'' A
        let X := topRightBlock p'' N'' m'' t'' A
        let T := botRightBlock p'' N'' m'' t'' A
        have hD_lt : Δ2 ⊢[PRAAx] lt D smm := upperPart_lt m'' t'' m'' (rem A (size p'' N'' m'')) h1'
        have hX_lt : Δ2 ⊢[PRAAx] lt X smt := upperPart_lt m'' t'' t'' (quo A (size p'' N'' m'')) h1'
        have hT_lt : Δ2 ⊢[PRAAx] lt T stt := lowerPart_lt m'' t'' t'' (quo A (size p'' N'' m'')) h1'
        have hDT_gl := (triangular_isGL_iff hp' (.eqRefl N'') hD_lt hX_lt hT_lt).mp
          (.andI (lt_congr hA_tri (.eqRefl _) hA) ((frameTest_congr_mat hA_tri).eqSymm.eqTrans hftN))
        have hD_ind := (maskedBlockUpperInd_eq_one_iff w M p'' k'' x'' zM'' D).mpr hsplit.andE₂.andE₁
        have hX_ind := (rowMaskRectInd_eq_one_iff (colRowMask w M) p'' m'' t'' (colRowMaskData k'' k'' x'' zM'') X).mpr hsplit.andE₂.andE₂
        have henc := mbuEncBody_at (Γ := Δ2) w p'' k'' x'' zM'' A
        let q := X + smt * T
        let c := D + smm * q
        have hq_lt : Δ2 ⊢[PRAAx] lt q (smt * stt) := by
          have hstep : Δ2 ⊢[PRAAx] lt (X + smt * T) (smt + smt * T) :=
            le_congr (succ_add X (smt * T)) (.eqRefl _) (add_le_add_right (smt * T) hX_lt)
          have hbound : Δ2 ⊢[PRAAx] le (smt * succ T) (smt * stt) := mul_le_mul_left smt hT_lt
          exact lt_of_lt_of_le (lt_congr (.eqRefl _) ((add_comm smt (smt * T)).eqTrans (mul_succ smt T).eqSymm) hstep) hbound
        have hc_lt : Δ2 ⊢[PRAAx] lt c (smm * (smt * stt)) := by
          have hstep : Δ2 ⊢[PRAAx] lt (D + smm * q) (smm + smm * q) :=
            le_congr (succ_add D (smm * q)) (.eqRefl _) (add_le_add_right (smm * q) hD_lt)
          have hbound : Δ2 ⊢[PRAAx] le (smm * succ q) (smm * (smt * stt)) := mul_le_mul_left smm hq_lt
          exact lt_of_lt_of_le (lt_congr (.eqRefl _) ((add_comm smm (smm * q)).eqTrans (mul_succ smm q).eqSymm) hstep) hbound
        have hp_smm := size_pos_succ p'' m'' m'' h1'
        have hp_smt := size_pos_succ p'' m'' t'' h1'
        have hc_eq : Δ2 ⊢[PRAAx] c ≐ q * smm + D :=
          (add_comm D (smm * q)).eqTrans (congrAdd (mul_comm smm q) (.eqRefl D))
        have hq_eq : Δ2 ⊢[PRAAx] q ≐ T * smt + X :=
          (add_comm X (smt * T)).eqTrans (congrAdd (mul_comm smt T) (.eqRefl X))
        have hrem_c : Δ2 ⊢[PRAAx] rem c smm ≐ D := (congrAp2 remF hc_eq (.eqRefl _)).eqTrans (pair_snd hp_smm hD_lt)
        have hquo_c : Δ2 ⊢[PRAAx] quo c smm ≐ q := (congrAp2 quoF hc_eq (.eqRefl _)).eqTrans (pair_fst hp_smm hD_lt)
        have hrem_q : Δ2 ⊢[PRAAx] rem (quo c smm) smt ≐ X :=
          (congrAp2 remF hquo_c (.eqRefl _)).eqTrans ((congrAp2 remF hq_eq (.eqRefl _)).eqTrans (pair_snd hp_smt hX_lt))
        have hquo_q : Δ2 ⊢[PRAAx] quo (quo c smm) smt ≐ T :=
          (congrAp2 quoF hquo_c (.eqRefl _)).eqTrans ((congrAp2 quoF hq_eq (.eqRefl _)).eqTrans (pair_fst hp_smt hX_lt))
        have hL_ne : Δ2 ⊢[PRAAx] neg (inst2 (mbuTripleInd w M) c (mbuData p'' k'' x'' zM'') ≐ zero) := by
          have hd_val := (maskedBlockUpperGLInd_at (Γ := Δ2) w M p'' k'' x'' zM'' (rem c smm)).eqTrans
            ((congrMul ((frameTest_congr_mat hrem_c).eqTrans hDT_gl.andE₁.andE₂)
              ((congrInst2 (maskedBlockUpperInd w M) hrem_c (.eqRefl _)).eqTrans hD_ind)).eqTrans (one_mul one))
          have hx_val := (congrInst2 (rowMaskRectInd (colRowMask w M)) hrem_q (.eqRefl _)).eqTrans hX_ind
          have ht_val := (frameTest_congr_mat hquo_q).eqTrans hDT_gl.andE₂.andE₂
          have hval := (mbuTripleInd_at (Γ := Δ2) w M p'' k'' x'' zM'' c).eqTrans
            ((congrMul hd_val ((congrMul hx_val ht_val).eqTrans (one_mul one))).eqTrans (one_mul one))
          exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
        have hdec := (congrInst2 (mbuDecBody w) henc (.eqRefl _)).eqTrans
          ((mbuDecBody_at (Γ := Δ2) w p'' k'' x'' zM'' c).eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.horizontal_eq p'' N'' m''
              (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p'' m'' t'' m'' hrem_c (.eqRefl zero))
              (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p'' m'' t'' t'' hrem_q hquo_q)).eqTrans hA_tri.eqSymm))
        exact .andI (lt_congr henc.eqSymm (.eqRefl _) hc_lt)
          (.andI (.impI (hL_ne.wk.impE ((congrInst2 (mbuTripleInd w M) henc.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))) hdec)
      · unfold retractsVia; dsimp only [m, t, N]
        ipra_enter [hc, hne] with [hp', h1', hn]
          using [subst_size, subst_mbuData, subst_inst2, subst_compSum_local, PTm.subst_mul, PTm.subst_add]
        let p'' := Syn.shift p'; let k'' := Syn.shift k'; let x'' := Syn.shift x'; let zM'' := Syn.shift zM'
        let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''; let N'' := m'' + t''
        let smm := size p'' m'' m''; let smt := size p'' m'' t''; let stt := size p'' t'' t''
        let c : PTm (n + 2) := var 0
        let D := rem c smm; let q := quo c smm; let X := rem q smt; let T := quo q smt
        let Δ2 := neg (inst2 (mbuTripleInd w M) c (mbuData p'' k'' x'' zM'') ≐ zero) ::
          lt c (smm * (smt * stt)) :: List.map Fm.shift Δs
        have hp_smm := size_pos_succ p'' m'' m'' h1'
        have hp_smt := size_pos_succ p'' m'' t'' h1'
        have hD_lt : Δ2 ⊢[PRAAx] lt D smm := (div_mod_at (Γ := Δ2) (x := c) hp_smm).andE₂
        have hq_lt : Δ2 ⊢[PRAAx] lt q (smt * stt) := fst_lt (Γ := Δ2) hp_smm (lt_congr (.eqRefl c) (mul_comm smm (smt * stt)) hc)
        have hX_lt : Δ2 ⊢[PRAAx] lt X smt := (div_mod_at (Γ := Δ2) (x := q) hp_smt).andE₂
        have hT_lt : Δ2 ⊢[PRAAx] lt T stt := fst_lt (Γ := Δ2) hp_smt (lt_congr (.eqRefl q) (mul_comm smt stt) hq_lt)
        have hat := mbuTripleInd_at (Γ := Δ2) w M p'' k'' x'' zM'' c
        have htriple_one : Δ2 ⊢[PRAAx]
            inst2 (maskedBlockUpperGLInd w M) D (mbuData p'' k'' x'' zM'') ≐ one ⋏
            inst2 (rowMaskRectInd (colRowMask w M)) X (rowMaskRectData p'' m'' t'' (colRowMaskData k'' k'' x'' zM'')) ≐ one ⋏
            frameTest p'' t'' t'' T ≐ one := by
          have hg_cases : Δ2 ⊢[PRAAx]
              inst2 (maskedBlockUpperGLInd w M) D (mbuData p'' k'' x'' zM'') ≐ zero ⋎
              inst2 (maskedBlockUpperGLInd w M) D (mbuData p'' k'' x'' zM'') ≐ one := by
            have hg_at := maskedBlockUpperGLInd_at (Γ := Δ2) w M p'' k'' x'' zM'' D
            refine .orE (frameTest_cases p'' m'' m'' D)
              (.orI₁ (hg_at.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))) ?_
            exact .orE (maskedBlockUpperInd_cases w M p'' k'' x'' zM'' D)
              (.orI₁ (hg_at.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one))))
              (.orI₂ (hg_at.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))))
          have hx_cases : Δ2 ⊢[PRAAx]
              inst2 (rowMaskRectInd (colRowMask w M)) X (rowMaskRectData p'' m'' t'' (colRowMaskData k'' k'' x'' zM'')) ≐ zero ⋎
              inst2 (rowMaskRectInd (colRowMask w M)) X (rowMaskRectData p'' m'' t'' (colRowMaskData k'' k'' x'' zM'')) ≐ one := by
            have hx_at := rowMaskRectInd_at (Γ := Δ2) (colRowMask w M) p'' m'' t'' (colRowMaskData k'' k'' x'' zM'') X
            exact .orE (all_cases _ _ _) (.orI₁ (hx_at.wk.eqTrans Prf.hyp0)) (.orI₂ (hx_at.wk.eqTrans Prf.hyp0))
          refine .orE hg_cases ?_ ?_
          · exact .botE _ (hne.wk.impE (hat.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))))
          · refine .orE hx_cases.wk ?_ ?_
            · exact .botE _ (hne.wk.wk.impE (hat.wk.wk.eqTrans
                ((congrMul Prf.hyp1 ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (mul_zero one))))
            · refine .orE (frameTest_cases p'' t'' t'' T) ?_ (.andI Prf.hyp2 (.andI Prf.hyp1 Prf.hyp0))
              exact .botE _ (hne.wk.wk.wk.impE (hat.wk.wk.wk.eqTrans
                ((congrMul Prf.hyp2 ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one))).eqTrans (mul_zero one))))
        have hD_gl_at := maskedBlockUpperGLInd_at (Γ := Δ2) w M p'' k'' x'' zM'' D
        have hD_parts : Δ2 ⊢[PRAAx] frameTest p'' m'' m'' D ≐ one ⋏
            inst2 (maskedBlockUpperInd w M) D (mbuData p'' k'' x'' zM'') ≐ one := by
          refine .orE (frameTest_cases p'' m'' m'' D) ?_ ?_
          · exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (htriple_one.andE₁.wk.eqSymm.eqTrans
              (hD_gl_at.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))))
          · refine .orE (maskedBlockUpperInd_cases w M p'' k'' x'' zM'' D) ?_ (.andI Prf.hyp1 Prf.hyp0)
            exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (htriple_one.andE₁.wk.wk.eqSymm.eqTrans
              (hD_gl_at.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one)))))
        let A := triangular p'' N'' m'' t'' D X T
        have hA_gl := (triangular_isGL_iff hp' (.eqRefl N'') hD_lt hX_lt hT_lt).mpr
          (.andI (.andI hD_lt hD_parts.andE₁) (.andI hT_lt htriple_one.andE₂.andE₂))
        have hblks := triangular_blocks h1' (.eqRefl N'') hD_lt hX_lt hT_lt
        have hM_D := (maskedBlockUpperInd_eq_one_iff w M p'' k'' x'' zM'' D).mp hD_parts.andE₂
        have hM_X := (rowMaskRectInd_eq_one_iff (colRowMask w M) p'' m'' t'' (colRowMaskData k'' k'' x'' zM'') X).mp htriple_one.andE₂.andE₁
        have hn2 : Δ2 ⊢[PRAAx] compSum w (succ k'') x'' ≐ N'' := compSum_succ w k'' x''
        have hM_A : Δ2 ⊢[PRAAx] isMaskedBlockUpper w M p'' (succ k'') x'' zM'' A := by
          refine (maskedBlockUpper_succ_iff w M h1' (.eqRefl N'') hA_gl.andE₁).mpr ?_
          refine .andI hblks.andE₂.andE₁ (.andI ?_ ?_)
          · ipra_rw [hblks.andE₁] using [subst_isMaskedBlockUpper]; exact hM_D
          · ipra_rw [hblks.andE₂.andE₂.andE₁] using [subst_isRowMaskedRect]; exact hM_X
        have hK_ne : Δ2 ⊢[PRAAx] neg (inst2 (maskedBlockUpperGLInd w M) A (mbuData p'' (succ k'') x'' zM'') ≐ zero) := by
          have hft_s : Δ2 ⊢[PRAAx] frameTest p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A ≐ one := by
            have he := hA_gl.andE₂
            have hf : Δ2 ⊢[PRAAx] frameTest p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A ≐ frameTest p'' N'' N'' A := by
              ipra_rw [hn2] using [subst_frameTest]
            exact hf.eqTrans he
          have hval := (maskedBlockUpperGLInd_at (Γ := Δ2) w M p'' (succ k'') x'' zM'' A).eqTrans
            ((congrMul hft_s ((maskedBlockUpperInd_eq_one_iff w M p'' (succ k'') x'' zM'' A).mpr hM_A)).eqTrans (one_mul one))
          exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
        have hdec := mbuDecBody_at (Γ := Δ2) w p'' k'' x'' zM'' c
        have henc := (congrInst2 (mbuEncBody w) hdec (.eqRefl _)).eqTrans
          ((mbuEncBody_at (Γ := Δ2) w p'' k'' x'' zM'' A).eqTrans
            ((congrAdd hblks.andE₁
              (congrMul (.eqRefl smm) (congrAdd hblks.andE₂.andE₂.andE₁ (congrMul (.eqRefl smt) hblks.andE₂.andE₂.andE₂)))).eqTrans
              ((congrAdd (.eqRefl D) (congrMul (.eqRefl smm) ((add_comm X (smt * T)).eqTrans ((congrAdd (mul_comm smt T) (.eqRefl X)).eqTrans (pair_eta hp_smt q).eqSymm)))).eqTrans
                ((add_comm D (smm * q)).eqTrans ((congrAdd (mul_comm smm q) (.eqRefl D)).eqTrans (pair_eta hp_smm c).eqSymm)))))
        exact .andI (lt_congr hdec.eqSymm (.eqRefl _) hA_gl.andE₁)
          (.andI (.impI (hK_ne.wk.impE ((congrInst2 (maskedBlockUpperGLInd w M) hdec.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))) henc)
    have hfact : Δs ⊢[PRAAx]
        rank (mbuTripleInd w M) (size p' m m * (size p' m t * size p' t t)) (mbuData p' k' x' zM') ≐
        rank (maskedBlockUpperGLInd w M) (size p' m m) (mbuData p' k' x' zM') *
          (rank (rowMaskRectInd (colRowMask w M)) (size p' m t) (rowMaskRectData p' m t (colRowMaskData k' k' x' zM')) *
            frameCount p' t t) := by
      have hmul1 : Δs ⊢[PRAAx] size p' m m * (size p' m t * size p' t t) ≐ (size p' m t * size p' t t) * size p' m m := mul_comm _ _
      have h1_step := LeanProofs.IPRA.Foundations.Grid.step
        (F := sgB (mbuTripleInd w M)) (G := sgB (maskedBlockUpperGLInd w M)) (H := sgB (mbuTailInd w M))
        (N := size p' m t * size p' t t) (m := size p' m m)
        (x := mbuData p' k' x' zM') (y := mbuData p' k' x' zM') (z := mbuData p' k' x' zM')
        (pw_one_le (pw_one_le h1' m) m) ?_
      · have hmul2 : Δs ⊢[PRAAx] size p' m t * size p' t t ≐ size p' t t * size p' m t := mul_comm _ _
        have h2_step := LeanProofs.IPRA.Foundations.Grid.step
          (F := sgB (mbuTailInd w M)) (G := sgB (rowMaskRectInd (colRowMask w M))) (H := frameIndBody_local)
          (N := size p' t t) (m := size p' m t)
          (x := rowMaskRectData p' m t (colRowMaskData k' k' x' zM'))
          (y := pairT p' (pairT t t)) (z := mbuData p' k' x' zM')
          (pw_one_le (pw_one_le h1' m) t) ?_
        · exact (congrAp2 (sumF (sgB (mbuTripleInd w M))) hmul1 (.eqRefl _)).eqTrans
            (h1_step.eqTrans (congrMul (.eqRefl _)
              ((congrAp2 (sumF (sgB (mbuTailInd w M))) hmul2 (.eqRefl _)).eqTrans h2_step)))
        · dsimp only [m, t]
          ipra_enter [_hq] using [subst_mbuData, subst_rowMaskRectData, subst_colRowMaskData, subst_size, subst_compSum_local, subst_inst2]
          let p'' := Syn.shift p'; let k'' := Syn.shift k'; let x'' := Syn.shift x'; let zM'' := Syn.shift zM'
          let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''
          let q : PTm (n + 2) := var 0
          rw [inst2_sgB, inst2_sgB]
          refine (sg_congr (mbuTailInd_at w M p'' k'' x'' zM'' q)).eqTrans ((sg_mul_sg _ _).eqTrans (congrMul (.eqRefl _) ?_))
          refine (Prf.orE (frameTest_cases p'' t'' t'' (quo q (size p'' m'' t'')))
            ((sg_congr Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm))
            ((sg_congr Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm))).eqTrans
            (frameIndBody_local_at p'' t'' t'' _).eqSymm
      · dsimp only [m, t]
        ipra_enter [_hc] using [subst_mbuData, subst_size, subst_compSum_local, subst_inst2]
        let p'' := Syn.shift p'; let k'' := Syn.shift k'; let x'' := Syn.shift x'; let zM'' := Syn.shift zM'
        let m'' := compSum w k'' x''; let c : PTm (n + 2) := var 0
        rw [inst2_sgB, inst2_sgB, inst2_sgB]
        refine (sg_congr (mbuTripleInd_at w M p'' k'' x'' zM'' c)).eqTrans ?_
        exact (sg_mul_sg _ _).eqTrans (congrMul (.eqRefl _) (sg_congr (mbuTailInd_at w M p'' k'' x'' zM'' (quo c (size p'' (compSum w k'' x'') (compSum w k'' x'')))).eqSymm))
    have hrect_eq := rowMaskRect_card (colRowMask w M) (t := t) hp'.andE₁ hrow_bool
    have hsum_mask := sum_colRowMask_eq_maskedColRows (Γ := Δs) w M k' k' x' zM'
    have hgl_eq := glCount_eq_glOrder p' t hp'
    have hrhs : Δs ⊢[PRAAx]
        pw p' (maskedUpperArea w M (succ k') x' zM') * compProdGLOrder w p' (succ k') x' ≐
        (pw p' (maskedUpperArea w M k' x' zM') * compProdGLOrder w p' k' x') *
          (pw p' (maskedColRows w M k' x' zM' * t) * glOrder p' t) := by
      have ha_s : Δs ⊢[PRAAx] _ := (congrAp2 powF ((sum_succ (maskedUpperAreaStep w M) k' (pairT x' zM')).eqTrans
        (congrAdd (.eqRefl _) (maskedUpperAreaStep_at w M x' zM' k'))) (.eqRefl p')).eqTrans (pw_add p' _ _)
      have hp_s : Δs ⊢[PRAAx] _ := (prod_succ (compGLBody w) k' (pairT p' x')).eqTrans
        (congrMul (.eqRefl _) (compGLBody_at w p' x' k'))
      exact (congrMul ha_s hp_s).eqTrans
        ((mul_assoc _ _ _).eqTrans
          ((congrMul (.eqRefl _)
            ((mul_assoc _ _ _).eqSymm.eqTrans
              ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))).eqTrans
            (mul_assoc _ _ _).eqSymm))
    have hrect_eq' : Δs ⊢[PRAAx]
        rank (rowMaskRectInd (colRowMask w M)) (size p' m t) (rowMaskRectData p' m t (colRowMaskData k' k' x' zM')) ≐
        pw p' (maskedColRows w M k' x' zM' * t) :=
      hrect_eq.eqTrans (congrAp2 powF (congrMul hsum_mask (.eqRefl t)) (.eqRefl p'))
    exact (congrAp2 (sumF (sgB (maskedBlockUpperGLInd w M))) hsz_succ (.eqRefl _)).eqTrans
      (hreidx.eqTrans (hfact.eqTrans ((congrMul ih_eq (congrMul hrect_eq' hgl_eq)).eqTrans hrhs.eqSymm)))

/-- 13. Exact `GL_N(𝔽_p)` cardinality of masked block-upper-triangular matrices:
`p^(maskedUpperArea w M k x zM) · ∏_{a < k} |GL_{w(a, x)}(𝔽_p)|`. -/
theorem maskedBlockUpper_gl_card (w M : PTm 2) {p k x zM : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M k zM) :
    Γ ⊢[PRAAx] rank (maskedBlockUpperGLInd w M) (size p (compSum w k x) (compSum w k x)) (mbuData p k x zM) ≐
      pw p (maskedUpperArea w M k x zM) * compProdGLOrder w p k x :=
  (maskedBlockUpper_gl_card_upto w M hp hbool).impE (le_refl k)

/-- 14. Parabolic subgroup specialization (`M = 1`): exact cardinality equals `ParabolicFlags.parabolicStabOrder`. -/
theorem parabolic_gl_card (w : PTm 2) {p k x : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rank (maskedBlockUpperGLInd w (one : PTm 2))
        (size p (compSum w k x) (compSum w k x)) (mbuData p k x zero) ≐
      parabolicStabOrder w p k x := by
  have hbool : Γ ⊢[PRAAx] isBoolBlockMask (one : PTm 2) k zero := by
    unfold isBoolBlockMask
    ipra_enter [_ha, _hb, _hab] using [subst_lt, subst_inst2, subst_pairT, subst_one_local]
    exact .orI₂ (by simp [inst2]; exact .eqRefl _)
  have harea : Γ ⊢[PRAAx] maskedUpperArea w (one : PTm 2) k x zero ≐ upperArea w k x := by
    unfold maskedUpperArea upperArea
    refine sum_congr_bounded (maskedUpperAreaStep w (one : PTm 2)) (upperAreaStep w) _ _ k ?_
    ipra_enter [_hb] using [subst_pairT]
    let x' := Syn.shift x; let b : PTm (n + 1) := var 0
    let Δb := lt b (Syn.shift k) :: List.map Fm.shift Γ
    have hrow : Δb ⊢[PRAAx] maskedColRows w (one : PTm 2) b x' zero ≐ compSum w b x' := by
      unfold maskedColRows compSum
      refine sum_congr_bounded (colMaskRowBody w (one : PTm 2)) w _ _ b ?_
      ipra_enter [_ha] using [subst_pairT]
      let x'' := Syn.shift x'; let b'' := Syn.shift b; let a : PTm (n + 2) := var 0
      exact (colMaskRowBody_at w (one : PTm 2) b'' x'' zero a).eqTrans
        ((congrMul (by simp [inst2]; exact .eqRefl _) (.eqRefl _)).eqTrans (one_mul _))
    exact (maskedUpperAreaStep_at w (one : PTm 2) x' zero b).eqTrans
      ((congrMul hrow (.eqRefl _)).eqTrans (upperAreaStep_at w b x').eqSymm)
  exact (maskedBlockUpper_gl_card w (one : PTm 2) hp hbool).eqTrans
    (congrMul (congrAp2 powF harea (.eqRefl p)) (.eqRefl _))

/-! ## Section 4 — Subgroup closure under transitive masks (`unit`, `mul`, `inv`) -/

/-- Transitivity hypothesis for the strict-upper block mask `M`:
if `a < b < c` and both `(a, b)` and `(b, c)` are allowed (`M ≠ 0`), then `(a, c)` is allowed. -/
def isTransitiveMask (M : PTm 2) (k zM : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift k))) ⟶
        lt (var 2) (var 1) ⟶ lt (var 1) (var 0) ⟶
        neg (inst2 M (pairT (var 2) (var 1)) (Syn.shift (Syn.shift (Syn.shift zM))) ≐ zero) ⟶
        neg (inst2 M (pairT (var 1) (var 0)) (Syn.shift (Syn.shift (Syn.shift zM))) ≐ zero) ⟶
        neg (inst2 M (pairT (var 2) (var 0)) (Syn.shift (Syn.shift (Syn.shift zM))) ≐ zero))))

ipra_subst isTransitiveMask [subst_lt, subst_inst2, subst_pairT, subst_up_shift_raw]

private theorem isTransitiveMask_at {M : PTm 2} {k zM a b c : PTm n}
    (h : Γ ⊢[PRAAx] isTransitiveMask M k zM)
    (ha : Γ ⊢[PRAAx] lt a k) (hb : Γ ⊢[PRAAx] lt b k) (hc : Γ ⊢[PRAAx] lt c k)
    (hab : Γ ⊢[PRAAx] lt a b) (hbc : Γ ⊢[PRAAx] lt b c)
    (hMab : Γ ⊢[PRAAx] neg (inst2 M (pairT a b) zM ≐ zero))
    (hMbc : Γ ⊢[PRAAx] neg (inst2 M (pairT b c) zM ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 M (pairT a c) zM ≐ zero) := by
  have h1 := Prf.allE a h
  simp only [neg, Fm.subst_imp, Fm.subst_all, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_zero,
    subst_up_shift_raw, subst_inst_shift_raw,
    Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1
  have h2 := Prf.allE b (h1.impE ha)
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_zero,
    subst_up_shift_raw, subst_inst_shift_raw,
    Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h2
  have h3 := Prf.allE c (h2.impE hb)
  simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_zero,
    subst_inst_shift_raw, Syn.subst_var, Syn.inst, Fin.cases_zero] at h3
  have hidx_a : Syn.subst (Syn.inst c)
      (Syn.subst (Syn.up (Syn.inst b))
        (Fin.cases (var 0)
          (fun i => Syn.subst (fun j => var j.succ)
            (Fin.cases (var 0) (fun j => Syn.subst (fun l => var l.succ) (Fin.cases a var j)) i))
          2)) = a := by
    change Syn.subst (Syn.inst c) (Syn.subst (Syn.up (Syn.inst b))
      (Syn.subst (fun j => var j.succ) (Syn.subst (fun l => var l.succ) a))) = a
    rw [subst_up_shift_raw, subst_inst_shift_raw, subst_inst_shift_raw]
  have hidx_b : Syn.subst (Syn.inst c)
      (Syn.subst (Syn.up (Syn.inst b))
        (Fin.cases (var 0)
          (fun i => Syn.subst (fun j => var j.succ)
            (Fin.cases (var 0) (fun j => Syn.subst (fun l => var l.succ) (Fin.cases a var j)) i))
          1)) = b := by
    change Syn.subst (Syn.inst c) (Syn.subst (Syn.up (Syn.inst b)) (var 1)) = b
    simp [Syn.up, Syn.inst]
  have hidx_z : Syn.subst (Syn.inst c)
      (Syn.subst (Syn.up (Syn.inst b))
        (Fin.cases (var 0)
          (fun i => Syn.subst (fun j => var j.succ)
            (Fin.cases (var 0) (fun j => Syn.subst (fun l => var l.succ) (Fin.cases zM var j)) i))
          2)) = zM := by
    change Syn.subst (Syn.inst c) (Syn.subst (Syn.up (Syn.inst b))
      (Syn.subst (fun j => var j.succ) (Syn.subst (fun l => var l.succ) zM))) = zM
    rw [subst_up_shift_raw, subst_inst_shift_raw, subst_inst_shift_raw]
  rw [hidx_a, hidx_b] at h3
  exact (((((h3.impE hc).impE hab).impE hbc).impE hMab).impE hMbc)

private theorem isTransitiveMask_prev {M : PTm 2} {k zM : PTm n}
    (h : Γ ⊢[PRAAx] isTransitiveMask M (succ k) zM) :
    Γ ⊢[PRAAx] isTransitiveMask M k zM := by
  unfold isTransitiveMask
  ipra_enter [ha, hb, hc, hab, hbc, hMab, hMbc] with [h]
    using [subst_lt, subst_inst2, subst_pairT]
  let k3 := Syn.shift (Syn.shift (Syn.shift k))
  exact isTransitiveMask_at h
    (LeanProofs.IPRA.Order.lt_trans ha (lt_succ_self k3)) (LeanProofs.IPRA.Order.lt_trans hb (lt_succ_self k3)) (LeanProofs.IPRA.Order.lt_trans hc (lt_succ_self k3))
    hab hbc hMab hMbc

/-- 15. The identity matrix lies in every masked block-upper-triangular family. -/
theorem maskedBlockUpper_unit (w M : PTm 2) {p k x zM : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM (unit p (compSum w k x)) := by
  unfold isMaskedBlockUpper
  ipra_enter [hr, hc, hforb] with [hp]
    using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_unit]
  let p'' := Syn.shift (Syn.shift p); let k'' := Syn.shift (Syn.shift k)
  let x'' := Syn.shift (Syn.shift x); let zM'' := Syn.shift (Syn.shift zM)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := (lt (blockOf w k'' x'' c) (blockOf w k'' x'' r) ⋎
      (lt (blockOf w k'' x'' r) (blockOf w k'' x'' c) ⋏
        inst2 M (pairT (blockOf w k'' x'' r) (blockOf w k'' x'' c)) zM'' ≐ zero)) ::
    lt c (compSum w k'' x'') :: lt r (compSum w k'' x'') :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hne : Δ ⊢[PRAAx] neg (c ≐ r) := by
    refine .impI ?_
    have hcr : (c ≐ r) :: Δ ⊢[PRAAx] c ≐ r := Prf.hyp0
    have hb_eq : (c ≐ r) :: Δ ⊢[PRAAx] blockOf w k'' x'' c ≐ blockOf w k'' x'' r := by
      ipra_rw [hcr] using [subst_blockOf]
    exact .orE hforb.wk
      (lt_irrefl _ Fm.bot (lt_congr hb_eq.wk (.eqRefl _) Prf.hyp0))
      (lt_irrefl _ Fm.bot (lt_congr (.eqRefl _) hb_eq.wk Prf.hyp0.andE₁))
  exact (unit_at hp hr hc).eqTrans (eqb_zero_of_ne hne)

/-- 16. Closure under matrix multiplication for any transitive block mask `M`. -/
theorem maskedBlockUpper_mul (w M : PTm 2) {p k x zM A B : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (htr : Γ ⊢[PRAAx] isTransitiveMask M k zM)
    (hA : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A)
    (hB : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM B) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM (mul p (compSum w k x) (compSum w k x) (compSum w k x) A B) := by
  unfold isMaskedBlockUpper
  ipra_enter [hr, hc, hforb] with [h1, htr, hA, hB]
    using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_mul]
  let p'' := Syn.shift (Syn.shift p); let k'' := Syn.shift (Syn.shift k)
  let x'' := Syn.shift (Syn.shift x); let zM'' := Syn.shift (Syn.shift zM)
  let A'' := Syn.shift (Syn.shift A); let B'' := Syn.shift (Syn.shift B)
  let N'' := compSum w k'' x''; let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := (lt (blockOf w k'' x'' c) (blockOf w k'' x'' r) ⋎
      (lt (blockOf w k'' x'' r) (blockOf w k'' x'' c) ⋏
        inst2 M (pairT (blockOf w k'' x'' r) (blockOf w k'' x'' c)) zM'' ≐ zero)) ::
    lt c N'' :: lt r N'' :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hmul := mul_at N'' A'' B'' h1 hr hc
  have hdot0 : Δ ⊢[PRAAx] dot p'' N'' N'' A'' B'' r c ≐ zero := by
    unfold dot; dsimp only [N'']
    refine sum_zero_of_bounded factor (pairT (pairT r c) (args p'' (compSum w k'' x'') (compSum w k'' x'') A'' B'')) (compSum w k'' x'') ?_
    ipra_enter [hl] with [h1, htr, hA, hB, hr, hc, hforb]
      using [subst_lt, subst_pairT, subst_args, subst_blockOf, subst_compSum_local]
    let p3 := Syn.shift p''; let k3 := Syn.shift k''; let x3 := Syn.shift x''
    let zM3 := Syn.shift zM''; let A3 := Syn.shift A''; let B3 := Syn.shift B''
    let N3 := compSum w k3 x3; let r3 := Syn.shift r; let c3 := Syn.shift c; let l : PTm (n + 3) := var 0
    let br := blockOf w k3 x3 r3; let bc := blockOf w k3 x3 c3; let bl := blockOf w k3 x3 l
    let Δ3 := lt l N3 :: List.map Fm.shift Δ
    have hfac := factor_at (Γ := Δ3) p3 N3 N3 A3 B3 r3 c3 l
    refine hfac.eqTrans ?_
    refine .orE (lt_or_le bl br) ?_ ?_
    · exact (congrMul (isMaskedBlockUpper_at hA.wk hr.wk hl.wk (.orI₁ Prf.hyp0)) (.eqRefl _)).eqTrans (zero_mul _)
    · refine .orE (lt_or_le bc bl) ?_ ?_
      · exact (congrMul (.eqRefl _) (isMaskedBlockUpper_at hB.wk.wk hl.wk.wk hc.wk.wk (.orI₁ Prf.hyp0))).eqTrans (mul_zero _)
      · refine .orE hforb.wk.wk ?_ ?_
        · exact lt_irrefl bc _ (lt_of_lt_of_le (lt_of_lt_of_le Prf.hyp0 Prf.hyp2) Prf.hyp1)
        · refine .orE (lt_or_eq_of_le Prf.hyp2) ?_ ?_
          · refine .orE (lt_or_eq_of_le Prf.hyp2) ?_ ?_
            · let Δ5 := lt bl bc :: lt br bl ::
                (lt br bc ⋏ inst2 M (pairT br bc) zM3 ≐ zero) :: le bl bc :: le br bl :: Δ3
              have hA5 : Δ5 ⊢[PRAAx] _ := hA.wk.wk.wk.wk.wk
              have hB5 : Δ5 ⊢[PRAAx] _ := hB.wk.wk.wk.wk.wk
              have hr5 : Δ5 ⊢[PRAAx] _ := hr.wk.wk.wk.wk.wk
              have hl5 : Δ5 ⊢[PRAAx] _ := hl.wk.wk.wk.wk.wk
              have hc5 : Δ5 ⊢[PRAAx] _ := hc.wk.wk.wk.wk.wk
              have htr5 : Δ5 ⊢[PRAAx] _ := htr.wk.wk.wk.wk.wk
              have hMab_cases : Δ5 ⊢[PRAAx]
                  inst2 M (pairT br bl) zM3 ≐ zero ⋎ neg (inst2 M (pairT br bl) zM3 ≐ zero) :=
                .orE (Common.eqb_zero_or_one (inst2 M (pairT br bl) zM3) zero)
                  (.orI₂ (.impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
                    ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))))
                  (.orI₁ (Common.eq_of_eqb Prf.hyp0))
              refine .orE hMab_cases ?_ ?_
              · exact (congrMul (isMaskedBlockUpper_at hA5.wk hr5.wk hl5.wk (.orI₂ (.andI Prf.hyp2 Prf.hyp0))) (.eqRefl _)).eqTrans (zero_mul _)
              · have hMbc0 : (neg (inst2 M (pairT br bl) zM3 ≐ zero) :: Δ5) ⊢[PRAAx] inst2 M (pairT bl bc) zM3 ≐ zero := by
                  refine .orE (Common.eqb_zero_or_one (inst2 M (pairT bl bc) zM3) zero) ?_ (Common.eq_of_eqb Prf.hyp0)
                  have hMbc_ne : ((eqb (inst2 M (pairT bl bc) zM3) zero ≐ zero) :: neg (inst2 M (pairT br bl) zM3 ≐ zero) :: Δ5) ⊢[PRAAx]
                      neg (inst2 M (pairT bl bc) zM3 ≐ zero) :=
                    .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
                      ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))
                  have hcontr := isTransitiveMask_at htr5.wk.wk
                    (blockOf_lt w hr5.wk.wk).andE₁ (blockOf_lt w hl5.wk.wk).andE₁ (blockOf_lt w hc5.wk.wk).andE₁
                    Prf.hyp3 Prf.hyp2 Prf.hyp1 hMbc_ne
                  exact .botE _ (hcontr.impE (Prf.andE₂ Prf.hyp3.wk))
                exact (congrMul (.eqRefl _) (isMaskedBlockUpper_at hB5.wk hl5.wk hc5.wk (.orI₂ (.andI Prf.hyp1 hMbc0)))).eqTrans (mul_zero _)
            · have hm0 : ((bl ≐ bc) :: lt br bl :: (lt br bc ⋏ inst2 M (pairT br bc) zM3 ≐ zero) :: le bl bc :: le br bl :: Δ3) ⊢[PRAAx]
                  inst2 M (pairT br bl) zM3 ≐ zero :=
                (congrInst2 M (congrPairT (.eqRefl br) Prf.hyp0) (.eqRefl zM3)).eqTrans (Prf.andE₂ Prf.hyp2)
              exact (congrMul (isMaskedBlockUpper_at hA.wk.wk.wk.wk.wk hr.wk.wk.wk.wk.wk hl.wk.wk.wk.wk.wk (.orI₂ (.andI Prf.hyp1 hm0))) (.eqRefl _)).eqTrans (zero_mul _)
          · have hm0 : ((br ≐ bl) :: (lt br bc ⋏ inst2 M (pairT br bc) zM3 ≐ zero) :: le bl bc :: le br bl :: Δ3) ⊢[PRAAx]
                inst2 M (pairT bl bc) zM3 ≐ zero :=
              (congrInst2 M (congrPairT Prf.hyp0.eqSymm (.eqRefl bc)) (.eqRefl zM3)).eqTrans (Prf.andE₂ Prf.hyp1)
            exact (congrMul (.eqRefl _) (isMaskedBlockUpper_at hB.wk.wk.wk.wk hl.wk.wk.wk.wk hc.wk.wk.wk.wk (.orI₂ (.andI (lt_congr Prf.hyp0 (.eqRefl _) Prf.hyp1.andE₁) hm0)))).eqTrans (mul_zero _)
  exact hmul.eqTrans ((congrAp2 remF hdot0 (.eqRefl p'')).eqTrans (rem_zero p''))

/-- Boolean test `A ↦ (isGL p N A ∧ isMaskedBlockUpper A) → isMaskedBlockUpper (A⁻¹)` encoded as
`1 ∸ (maskedBlockUpperGLInd A · (1 ∸ maskedBlockUpperInd (frameInverse p N N A)))`. -/
private def mbuInvOkBody (w M : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let k := sndT (fstT a)
  let x := fstT (sndT a)
  let N := compSum w k x
  let g := inst2 (maskedBlockUpperGLInd w M) (var 0) a
  let gi := inst2 (maskedBlockUpperInd w M) (frameInverse p N N (var 0)) a
  monus one (sg g * monus one (sg gi))

private theorem mbuInvOkBody_at (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuInvOkBody w M) A (mbuData p k x zM) ≐
      monus one (sg (inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM)) *
        monus one (sg (inst2 (maskedBlockUpperInd w M) (frameInverse p (compSum w k x) (compSum w k x) A) (mbuData p k x zM)))) := by
  let a := mbuData p k x zM
  have hp : Γ ⊢[PRAAx] fstT (fstT a) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT a) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT a) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zM)
  have hN : Γ ⊢[PRAAx] compSum w (sndT (fstT a)) (fstT (sndT a)) ≐ compSum w k x := by
    ipra_rw [hk, hx] using [subst_compSum_local]
  have hinv : Γ ⊢[PRAAx]
      frameInverse (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)))
        (compSum w (sndT (fstT a)) (fstT (sndT a))) A ≐
      frameInverse p (compSum w k x) (compSum w k x) A := by
    ipra_rw [hp, hN] using [subst_frameInverse]
  have hEq : inst2 (mbuInvOkBody w M) A a =
      monus one (sg (inst2 (maskedBlockUpperGLInd w M) A a) *
        monus one (sg (inst2 (maskedBlockUpperInd w M)
          (frameInverse (fstT (fstT a)) (compSum w (sndT (fstT a)) (fstT (sndT a)))
            (compSum w (sndT (fstT a)) (fstT (sndT a))) A) a))) := by
    rw [inst2_unfold]
    simp only [mbuInvOkBody, subst_inst2, PTm.subst_monus, subst_one_local,
      PTm.subst_mul, subst_frameInverse, subst_compSum_local, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  exact congrMonus (.eqRefl one) (congrMul (.eqRefl _) (congrMonus (.eqRefl one)
    (sg_congr (congrInst2 (maskedBlockUpperInd w M) hinv (.eqRefl a)))))

private theorem mbuInvOkBody_eq_one_iff (w M : PTm 2) {p k x zM A : PTm n}
    (hA : Γ ⊢[PRAAx] lt A (size p (compSum w k x) (compSum w k x))) :
    (Γ ⊢[PRAAx] inst2 (mbuInvOkBody w M) A (mbuData p k x zM) ≐ one) ↔
    (Γ ⊢[PRAAx] isGL p (compSum w k x) A ⟶ isMaskedBlockUpper w M p k x zM A ⟶
      isMaskedBlockUpper w M p k x zM (frameInverse p (compSum w k x) (compSum w k x) A)) := by
  let N := compSum w k x
  let g := inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM)
  let gi := inst2 (maskedBlockUpperInd w M) (frameInverse p N N A) (mbuData p k x zM)
  have hat := mbuInvOkBody_at (Γ := Γ) w M p k x zM A
  have hg_at := maskedBlockUpperGLInd_at (Γ := Γ) w M p k x zM A
  have hg_cases : Γ ⊢[PRAAx] g ≐ zero ⋎ g ≐ one := by
    refine .orE (frameTest_cases p N N A) ?_ ?_
    · exact .orI₁ (hg_at.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))
    · refine .orE (maskedBlockUpperInd_cases w M p k x zM A) ?_ ?_
      · exact .orI₁ (hg_at.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one)))
      · exact .orI₂ (hg_at.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)))
  constructor
  · intro hone
    refine .impI (.impI ?_)
    let Δ := isMaskedBlockUpper w M p k x zM A :: isGL p N A :: Γ
    have hg1 : Δ ⊢[PRAAx] g ≐ one :=
      hg_at.wk.wk.eqTrans ((congrMul Prf.hyp1.andE₂ ((maskedBlockUpperInd_eq_one_iff w M p k x zM A).mpr Prf.hyp0)).eqTrans (one_mul one))
    have hgi1 : Δ ⊢[PRAAx] gi ≐ one := by
      refine .orE (maskedBlockUpperInd_cases w M p k x zM (frameInverse p N N A)) ?_ Prf.hyp0
      let Δ0 := (gi ≐ zero) :: Δ
      have h0 : Δ0 ⊢[PRAAx] monus one (sg g * monus one (sg gi)) ≐ zero := by
        have h1 : Δ0 ⊢[PRAAx] sg g ≐ one := (sg_congr hg1.wk).eqTrans (sg_succ zero)
        have h2 : Δ0 ⊢[PRAAx] monus one (sg gi) ≐ one :=
          (congrMonus (.eqRefl one) ((sg_congr Prf.hyp0).eqTrans sg_zero)).eqTrans (monus_zero one)
        exact (congrMonus (.eqRefl one) ((congrMul h1 h2).eqTrans (one_mul one))).eqTrans (monus_self one)
      exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hone.wk.wk.wk.eqSymm.eqTrans (hat.wk.wk.wk.eqTrans h0)))
    exact (maskedBlockUpperInd_eq_one_iff w M p k x zM (frameInverse p N N A)).mp hgi1
  · intro himp
    refine hat.eqTrans ?_
    refine .orE hg_cases ?_ ?_
    · let Δ0 := (g ≐ zero) :: Γ
      have h0 : Δ0 ⊢[PRAAx] sg g * monus one (sg gi) ≐ zero :=
        (congrMul ((sg_congr Prf.hyp0).eqTrans sg_zero) (.eqRefl _)).eqTrans (zero_mul _)
      exact (congrMonus (.eqRefl one) h0).eqTrans (monus_zero one)
    · let Δ1 := (g ≐ one) :: Γ
      have hprod1 : Δ1 ⊢[PRAAx] frameTest p N N A * inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ one :=
        hg_at.wk.eqSymm.eqTrans Prf.hyp0
      have hft1 : Δ1 ⊢[PRAAx] frameTest p N N A ≐ one := by
        refine .orE (frameTest_cases p N N A) ?_ Prf.hyp0
        exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hprod1.wk.eqSymm.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))))
      have hm1 : Δ1 ⊢[PRAAx] inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ one := by
        refine .orE (maskedBlockUpperInd_cases w M p k x zM A) ?_ Prf.hyp0
        exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hprod1.wk.eqSymm.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))))
      have hgi1 : Δ1 ⊢[PRAAx] gi ≐ one :=
        (maskedBlockUpperInd_eq_one_iff w M p k x zM (frameInverse p N N A)).mpr
          ((himp.wk.impE (.andI hA.wk hft1)).impE ((maskedBlockUpperInd_eq_one_iff w M p k x zM A).mp hm1))
      have h2 : Δ1 ⊢[PRAAx] monus one (sg gi) ≐ zero :=
        (congrMonus (.eqRefl one) ((sg_congr hgi1).eqTrans (sg_succ zero))).eqTrans (monus_self one)
      exact (congrMonus (.eqRefl one) ((congrMul (.eqRefl _) h2).eqTrans (mul_zero _))).eqTrans (monus_zero one)

private theorem mbuInvOkBody_cases (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (mbuInvOkBody w M) A (mbuData p k x zM) ≐ zero ⋎
      inst2 (mbuInvOkBody w M) A (mbuData p k x zM) ≐ one := by
  have hat := mbuInvOkBody_at (Γ := Γ) w M p k x zM A
  refine .orE (sg_cases_local (inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM))) ?_ ?_
  · exact .orI₂ (hat.wk.eqTrans ((congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (monus_zero one)))
  · refine .orE (sg_cases_local (inst2 (maskedBlockUpperInd w M) (frameInverse p (compSum w k x) (compSum w k x) A) (mbuData p k x zM))) ?_ ?_
    · exact .orI₁ (hat.wk.wk.eqTrans ((congrMonus (.eqRefl one) ((congrMul Prf.hyp1 ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one))).eqTrans (one_mul one))).eqTrans (monus_self one)))
    · exact .orI₂ (hat.wk.wk.eqTrans ((congrMonus (.eqRefl one) ((congrMul Prf.hyp1 ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))).eqTrans (mul_zero one))).eqTrans (monus_zero one)))

private theorem rowMaskRect_mul_right (R : PTm 2) {p m t u X B r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hX : Γ ⊢[PRAAx] isRowMaskedRect R p m t u X)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t)
    (hz : Γ ⊢[PRAAx] inst2 R r u ≐ zero) :
    Γ ⊢[PRAAx] entry p m (mul p m t t X B) r c ≐ zero := by
  refine (mul_at t X B h1 hr hc).eqTrans ?_
  have hdot : Γ ⊢[PRAAx] dot p m t X B r c ≐ zero := by
    unfold dot
    refine sum_zero_of_bounded factor (pairT (pairT r c) (args p m t X B)) t ?_
    ipra_enter [hj] with [hX, hr, hz]
      using [subst_lt, subst_pairT, subst_args, subst_inst2, subst_isRowMaskedRect]
    let p' := Syn.subst (fun i => var i.succ) p
    let m' := Syn.subst (fun i => var i.succ) m
    let t' := Syn.subst (fun i => var i.succ) t
    let u' := Syn.subst (fun i => var i.succ) u
    let X' := Syn.subst (fun i => var i.succ) X
    let B' := Syn.subst (fun i => var i.succ) B
    let r' := Syn.subst (fun i => var i.succ) r
    let c' := Syn.subst (fun i => var i.succ) c
    let j : PTm (n + 1) := var 0
    let Δ1 := lt j t' :: List.map Fm.shift Γ
    have hfac := factor_at (Γ := Δ1) p' m' t' X' B' r' c' j
    have hXrj : Δ1 ⊢[PRAAx] entry p' m' X' r' j ≐ zero := by
      have hq := Prf.allE r' hX
      simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst2,
        subst_entry, subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at hq
      have hq2 := Prf.allE j (hq.impE hr)
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
        subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst, Fin.cases_zero] at hq2
      have hidx_eq : Syn.subst (Syn.inst j)
          (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r' var i_1)) 1) = r' := by
        change Syn.subst (Syn.inst j) (Syn.subst (fun i => var i.succ) r') = r'
        exact subst_inst_shift_raw j r'
      rw [hidx_eq] at hq2
      exact (hq2.impE hj).impE hz
    exact hfac.eqTrans ((congrMul hXrj (.eqRefl _)).eqTrans (zero_mul _))
  exact (congrAp2 remF hdot (.eqRefl p)).eqTrans (rem_zero p)

private theorem maskedBlockUpper_mul_rowMaskRect (w M : PTm 2) {p k x zM LD X LT : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (htr : Γ ⊢[PRAAx] isTransitiveMask M (succ k) zM)
    (hLD : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM LD)
    (hX : Γ ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM) X) :
    Γ ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p (compSum w k x) (inst2 w k x) (colRowMaskData k k x zM)
      (minus p (inst2 w k x * compSum w k x)
        (mul p (compSum w k x) (compSum w k x) (inst2 w k x) LD
          (mul p (compSum w k x) (inst2 w k x) (inst2 w k x) X LT))) := by
  unfold isRowMaskedRect
  ipra_enter [hr, hc, hz] with [h1, htr, hLD, hX]
    using [subst_lt, subst_inst2, subst_entry, subst_colRowMaskData, subst_minus, subst_mul,
      subst_compSum_local, subst_isMaskedBlockUpper, subst_isTransitiveMask, subst_isRowMaskedRect]
  let p' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p)
  let k' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) k)
  let x' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) x)
  let zM' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zM)
  let LD' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) LD)
  let X' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) X)
  let LT' := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) LT)
  let m' := compSum w k' x'
  let t' := inst2 w k' x'
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ2 := (inst2 (colRowMask w M) r (colRowMaskData k' k' x' zM') ≐ zero) ::
    lt c t' :: lt r m' :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hm0 : Δ2 ⊢[PRAAx] inst2 M (pairT (blockOf w k' x' r) k') zM' ≐ zero :=
    (colRowMask_at w M k' k' x' zM' r).eqSymm.eqTrans hz
  have hpos_ent : Δ2 ⊢[PRAAx] entry p' m' (mul p' m' m' t' LD' (mul p' m' t' t' X' LT')) r c ≐ zero := by
    refine (mul_at m' LD' (mul p' m' t' t' X' LT') h1 hr hc).eqTrans ?_
    have hd0 : Δ2 ⊢[PRAAx] dot p' m' m' LD' (mul p' m' t' t' X' LT') r c ≐ zero := by
      unfold dot; dsimp only [m', t']
      refine sum_zero_of_bounded factor (pairT (pairT r c) (args p' (compSum w k' x') (compSum w k' x') LD' (mul p' (compSum w k' x') (inst2 w k' x') (inst2 w k' x') X' LT'))) (compSum w k' x') ?_
      ipra_enter [hl] with [h1, htr, hLD, hX, hr, hc, hm0]
        using [subst_lt, subst_pairT, subst_args, subst_blockOf, subst_compSum_local, subst_inst2, subst_mul,
          subst_colRowMaskData, subst_isMaskedBlockUpper, subst_isTransitiveMask, subst_isRowMaskedRect]
      let p3 := Syn.subst (fun i => var i.succ) p'
      let k3 := Syn.subst (fun i => var i.succ) k'
      let x3 := Syn.subst (fun i => var i.succ) x'
      let zM3 := Syn.subst (fun i => var i.succ) zM'
      let LD3 := Syn.subst (fun i => var i.succ) LD'
      let X3 := Syn.subst (fun i => var i.succ) X'
      let LT3 := Syn.subst (fun i => var i.succ) LT'
      let m3 := compSum w k3 x3
      let t3 := inst2 w k3 x3
      let r3 := Syn.subst (fun i => var i.succ) r
      let c3 := Syn.subst (fun i => var i.succ) c
      let l : PTm (n + 3) := var 0
      let br := blockOf w k3 x3 r3
      let bl := blockOf w k3 x3 l
      let Δ3 := lt l m3 :: List.map Fm.shift Δ2
      have hfac := factor_at (Γ := Δ3) p3 m3 m3 LD3 (mul p3 m3 t3 t3 X3 LT3) r3 c3 l
      refine hfac.eqTrans ?_
      refine .orE (lt_or_le bl br) ?_ ?_
      · exact (congrMul (isMaskedBlockUpper_at hLD.wk hr.wk hl.wk (.orI₁ Prf.hyp0)) (.eqRefl _)).eqTrans (zero_mul _)
      · let Δ3b := le br bl :: Δ3
        have hMbl_cases : Δ3b ⊢[PRAAx] inst2 M (pairT bl k3) zM3 ≐ zero ⋎ neg (inst2 M (pairT bl k3) zM3 ≐ zero) :=
          .orE (Common.eqb_zero_or_one (inst2 M (pairT bl k3) zM3) zero)
            (.orI₂ (.impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
              ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))))
            (.orI₁ (Common.eq_of_eqb Prf.hyp0))
        refine .orE hMbl_cases ?_ ?_
        · let Δ31 := (inst2 M (pairT bl k3) zM3 ≐ zero) :: Δ3b
          have hrow0 : Δ31 ⊢[PRAAx] entry p3 m3 (mul p3 m3 t3 t3 X3 LT3) l c3 ≐ zero :=
            rowMaskRect_mul_right (colRowMask w M) h1.wk.wk hX.wk.wk hl.wk.wk hc.wk.wk
              ((colRowMask_at w M k3 k3 x3 zM3 l).eqTrans Prf.hyp0)
          exact (congrMul (.eqRefl _) hrow0).eqTrans (mul_zero _)
        · let Δ32 := neg (inst2 M (pairT bl k3) zM3 ≐ zero) :: Δ3b
          refine .orE (lt_or_eq_of_le Prf.hyp1) ?_ ?_
          · let Δ32a := lt br bl :: Δ32
            have hMrl0 : Δ32a ⊢[PRAAx] inst2 M (pairT br bl) zM3 ≐ zero := by
              refine .orE (Common.eqb_zero_or_one (inst2 M (pairT br bl) zM3) zero) ?_ (Common.eq_of_eqb Prf.hyp0)
              have hMrl_ne : ((eqb (inst2 M (pairT br bl) zM3) zero ≐ zero) :: Δ32a) ⊢[PRAAx]
                  neg (inst2 M (pairT br bl) zM3 ≐ zero) :=
                .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
                  ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))
              have hcontr := isTransitiveMask_at htr.wk.wk.wk.wk
                (LeanProofs.IPRA.Order.lt_trans (blockOf_lt w hr.wk.wk.wk.wk).andE₁ (lt_succ_self k3))
                (LeanProofs.IPRA.Order.lt_trans (blockOf_lt w hl.wk.wk.wk.wk).andE₁ (lt_succ_self k3))
                (lt_succ_self k3) Prf.hyp1
                (blockOf_lt w hl.wk.wk.wk.wk).andE₁
                hMrl_ne Prf.hyp2
              exact .botE _ (hcontr.impE hm0.wk.wk.wk.wk)
            exact (congrMul (isMaskedBlockUpper_at hLD.wk.wk.wk hr.wk.wk.wk hl.wk.wk.wk (.orI₂ (.andI Prf.hyp0 hMrl0))) (.eqRefl _)).eqTrans (zero_mul _)
          · exact .botE _ (Prf.hyp1.impE ((congrInst2 M (congrPairT Prf.hyp0.eqSymm (.eqRefl k3)) (.eqRefl zM3)).eqTrans hm0.wk.wk.wk))
    exact (congrAp2 remF hd0 (.eqRefl p')).eqTrans (rem_zero p')
  exact entry_minus_zero h1 hr hc hpos_ent

/-- 17 (`.QF` inductive core). Every invertible masked block-upper-triangular matrix of size
`compSum w k x` (`k ≤ K`) has a masked block-upper-triangular inverse. -/
private theorem maskedBlockUpper_inv_upto (w M : PTm 2) {p K k x zM : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (htr : Γ ⊢[PRAAx] isTransitiveMask M K zM) :
    Γ ⊢[PRAAx] le k K ⟶
      allB (mbuInvOkBody w M) (size p (compSum w k x) (compSum w k x)) (mbuData p k x zM) ≐ one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  ipra_induct k using [subst_le, subst_allB_local, subst_size, subst_compSum_local, subst_mbuData]
  · refine .impI ?_
    refine all_intro (mbuInvOkBody w M) ?_
    ipra_enter [hA] using [subst_lt, subst_size, subst_compSum_local, subst_mbuData]
    let p' := Syn.shift p; let x' := Syn.shift x; let zM' := Syn.shift zM; let A : PTm (n + 1) := var 0
    let Δ0 := lt A (size p' (compSum w zero x') (compSum w zero x')) :: le zero (Syn.shift K) :: List.map Fm.shift Γ
    have hspec : Δ0 ⊢[PRAAx] isGL p' (compSum w zero x') A ⟶ isMaskedBlockUpper w M p' zero x' zM' A ⟶
        isMaskedBlockUpper w M p' zero x' zM' (frameInverse p' (compSum w zero x') (compSum w zero x') A) := by
      refine .impI (.impI ?_)
      unfold isMaskedBlockUpper
      ipra_enter [hr, _hc, _hforb] using [subst_lt, subst_compSum_local]
      exact .botE _ (not_lt_zero_local _ (lt_congr (.eqRefl _) (compSum_zero w (Syn.shift (Syn.shift x'))) hr))
    have hval := (mbuInvOkBody_eq_one_iff w M hA).mpr hspec
    exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
  · ipra_step [ih] with [hp, h1, htr] using [subst_le, subst_allB_local, subst_size, subst_compSum_local, subst_mbuData]
    ipra_scope k' sh Δ shifting [p, K, x, zM]
    refine .impI ?_
    let Δs := le (succ k') K' :: Δ
    have hle_k : Δs ⊢[PRAAx] le k' K' := le_trans (le_succ_self k') Prf.hyp0
    have hlt_K : Δs ⊢[PRAAx] lt k' K' := Prf.hyp0
    have hp' : Δs ⊢[PRAAx] prime p' := hp.wk
    have h1' : Δs ⊢[PRAAx] le one p' := h1.wk
    have htr_s : Δs ⊢[PRAAx] isTransitiveMask M K' zM' := htr.wk
    have htr' : Δs ⊢[PRAAx] isTransitiveMask M (succ k') zM' := by
      unfold isTransitiveMask
      ipra_enter [ha, hb, hc, hab, hbc, hMab, hMbc] with [htr_s, hlt_K]
        using [subst_lt, subst_inst2, subst_pairT]
      let k3 := Syn.shift (Syn.shift (Syn.shift k'))
      exact isTransitiveMask_at htr_s
        (lt_of_lt_of_le ha hlt_K)
        (lt_of_lt_of_le hb hlt_K)
        (lt_of_lt_of_le hc hlt_K)
        hab hbc hMab hMbc
    have hih_all : Δs ⊢[PRAAx] allB (mbuInvOkBody w M) (size p' (compSum w k' x') (compSum w k' x')) (mbuData p' k' x' zM') ≐ one :=
      ih.wk.impE hle_k
    refine all_intro (mbuInvOkBody w M) ?_
    ipra_enter [hA_lt] with [hp', h1', htr', hih_all]
      using [subst_lt, subst_size, subst_compSum_local, subst_mbuData, subst_allB_local]
    let p'' := Syn.subst (fun i => var i.succ) p'; let k'' := Syn.subst (fun i => var i.succ) k'
    let x'' := Syn.subst (fun i => var i.succ) x'; let zM'' := Syn.subst (fun i => var i.succ) zM'
    let A' : PTm (n + 2) := var 0
    let m := compSum w k'' x''; let t := inst2 w k'' x''; let N := m + t
    let ΔA := lt A' (size p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'')) ::
      le (succ k'') (Syn.subst (fun i => var i.succ) K') ::
      (le k'' (Syn.subst (fun i => var i.succ) K') ⟶
        ap2 (prodF (sgB (mbuInvOkBody w M))) (size p'' m m) (mbuData p'' k'' x'' zM'') ≐ zero.succ) ::
      List.map (Fm.shift ∘ Fm.shift) Γ
    let Δimp := isMaskedBlockUpper w M p'' (succ k'') x'' zM'' A' :: isGL p'' (compSum w (succ k'') x'') A' :: ΔA
    have hn : ΔA ⊢[PRAAx] compSum w (succ k'') x'' ≐ N := compSum_succ w k'' x''
    have hspec : ΔA ⊢[PRAAx] isGL p'' (compSum w (succ k'') x'') A' ⟶ isMaskedBlockUpper w M p'' (succ k'') x'' zM'' A' ⟶
        isMaskedBlockUpper w M p'' (succ k'') x'' zM'' (frameInverse p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A') := by
      refine .impI (.impI ?_)
      have hp_i : Δimp ⊢[PRAAx] prime p'' := hp'.wk.wk
      have h1_i : Δimp ⊢[PRAAx] le one p'' := h1'.wk.wk
      have htr_i : Δimp ⊢[PRAAx] isTransitiveMask M (succ k'') zM'' := htr'.wk.wk
      have hn_i : Δimp ⊢[PRAAx] compSum w (succ k'') x'' ≐ N := hn.wk.wk
      have hih_i : Δimp ⊢[PRAAx] allB (mbuInvOkBody w M) (size p'' m m) (mbuData p'' k'' x'' zM'') ≐ one := hih_all.wk.wk
      have hA_gl : Δimp ⊢[PRAAx] isGL p'' N A' := by
        have h : Δimp ⊢[PRAAx] isGL p'' (compSum w (succ k'') x'') A' := Prf.hyp1
        ipra_rw [hn_i] at h using [subst_isGL]; exact h
      have hM' : Δimp ⊢[PRAAx] isMaskedBlockUpper w M p'' (succ k'') x'' zM'' A' := Prf.hyp0
      have hsplit := (maskedBlockUpper_succ_iff w M h1_i (.eqRefl N) hA_gl.andE₁).mp hM'
      let D := topLeftBlock p'' N m t A'
      let X := topRightBlock p'' N m t A'
      let T := botRightBlock p'' N m t A'
      have hX_mask : Δimp ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p'' m t (colRowMaskData k'' k'' x'' zM'') X :=
        hsplit.andE₂.andE₂
      have hA_tri := (blockUpper2_iff_triangular h1_i (.eqRefl N) hA_gl.andE₁).2 hsplit.andE₁
      have hD_lt : Δimp ⊢[PRAAx] lt D (size p'' m m) := upperPart_lt m t m (rem A' (size p'' N m)) h1_i
      have hX_lt : Δimp ⊢[PRAAx] lt X (size p'' m t) := upperPart_lt m t t (quo A' (size p'' N m)) h1_i
      have hT_lt : Δimp ⊢[PRAAx] lt T (size p'' t t) := lowerPart_lt m t t (quo A' (size p'' N m)) h1_i
      have hDT_gl := (triangular_isGL_iff hp_i (.eqRefl N) hD_lt hX_lt hT_lt).mp
        (.andI (lt_congr hA_tri (.eqRefl _) hA_gl.andE₁)
          ((frameTest_congr_mat hA_tri).eqSymm.eqTrans hA_gl.andE₂))
      let LD := frameInverse p'' m m D
      let LT := frameInverse p'' t t T
      let LX := minus p'' (t * m) (mul p'' m m t LD (mul p'' m t t X LT))
      let inv := triangular p'' N m t LD LX LT
      have hD_inv := frameInverse_spec hDT_gl.andE₁.andE₂
      have hT_inv := frameInverse_spec hDT_gl.andE₂.andE₂
      have hmul_inv_A : Δimp ⊢[PRAAx] mul p'' N N N inv A' ≐ unit p'' N := by
        have hmul := triangular_mul_triangular h1_i (.eqRefl N) (D₁ := LD) (X₁ := LX) (T₁ := LT) (D₂ := D) (X₂ := X) (T₂ := T)
        have htop_right : Δimp ⊢[PRAAx] add p'' m t (mul p'' m m t LD X) (mul p'' m t t LX T) ≐ zero := by
          have ha1 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m m t t LD (mul p'' m t t X LT) T h1_i
          have ha2 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m t t t X LT T h1_i
          have hmid := (mul_eq p'' m t t (.eqRefl X) hT_inv.andE₂).eqTrans (mul_unit hp_i.andE₁ hX_lt)
          have hall := ha1.eqTrans (mul_eq p'' m m t (.eqRefl LD) (ha2.eqTrans hmid))
          have hterm1 : Δimp ⊢[PRAAx] mul p'' m t t LX T ≐
              minus p'' (t * m) (mul p'' m t t (mul p'' m m t LD (mul p'' m t t X LT)) T) :=
            mul_minus_left_local h1_i
          have hterm2 : Δimp ⊢[PRAAx]
              minus p'' (t * m) (mul p'' m t t (mul p'' m m t LD (mul p'' m t t X LT)) T) ≐
              minus p'' (t * m) (mul p'' m m t LD X) :=
            minus_congr_local hall
          exact (add_eq p'' m t (.eqRefl (mul p'' m m t LD X)) (hterm1.eqTrans hterm2)).eqTrans
            (padd_neg p'' (t * m) h1_i (mul p'' m m t LD X))
        have hprod := hmul.eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.horizontal_eq p'' N m
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p'' m t m hD_inv.andE₂ (.eqRefl zero))
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p'' m t t htop_right hT_inv.andE₂)).eqTrans
            (triangular_unit hp_i.andE₁ (.eqRefl N)))
        exact (mul_eq p'' N N N (.eqRefl inv) hA_tri).eqTrans hprod
      have hinv_lt : Δimp ⊢[PRAAx] lt inv (size p'' N N) :=
        horizontal_lt (.eqRefl N) (vertical_lt m LD zero h1_i (.eqRefl N)) (vertical_lt t LX LT h1_i (.eqRefl N))
      have hA_inv_eq : Δimp ⊢[PRAAx] frameInverse p'' N N A' ≐ inv := by
        have hLA := frameInverse_spec hA_gl.andE₂
        have hA_inv_r := reverse_inverse hp_i.andE₁ hA_gl.andE₁ hmul_inv_A
        exact (mul_unit hp_i.andE₁ hLA.andE₁).eqSymm.eqTrans
          ((mul_eq p'' N N N (.eqRefl _) hA_inv_r.eqSymm).eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N N _ A' inv h1_i).eqSymm.eqTrans
              ((mul_eq p'' N N N hLA.andE₂ (.eqRefl inv)).eqTrans (unit_mul hp_i.andE₁ hinv_lt))))
      have hD_ok_ne := all_elim (mbuInvOkBody w M) hih_i hD_lt
      have hD_ok_one : Δimp ⊢[PRAAx] inst2 (mbuInvOkBody w M) D (mbuData p'' k'' x'' zM'') ≐ one := by
        refine .orE (mbuInvOkBody_cases w M p'' k'' x'' zM'' D) ?_ Prf.hyp0
        exact .botE _ (hD_ok_ne.wk.impE Prf.hyp0)
      have hLD_mask : Δimp ⊢[PRAAx] isMaskedBlockUpper w M p'' k'' x'' zM'' LD :=
        ((mbuInvOkBody_eq_one_iff w M hD_lt).mp hD_ok_one).impE hDT_gl.andE₁ |>.impE hsplit.andE₂.andE₁
      have hLX_mask : Δimp ⊢[PRAAx] isRowMaskedRect (colRowMask w M) p'' m t (colRowMaskData k'' k'' x'' zM'') LX :=
        maskedBlockUpper_mul_rowMaskRect w M h1_i htr_i hLD_mask hX_mask
      have hinv_mask : Δimp ⊢[PRAAx] isMaskedBlockUpper w M p'' (succ k'') x'' zM'' inv := by
        have hblks := triangular_blocks h1_i (.eqRefl N)
          (frameInverse_spec hDT_gl.andE₁.andE₂).andE₁
          (lt_congr (.eqRefl LX) (size_eq p'' m t).eqSymm (pneg_lt p'' (t * m) h1_i (mul p'' m m t LD (mul p'' m t t X LT))))
          (frameInverse_spec hDT_gl.andE₂.andE₂).andE₁
        refine (maskedBlockUpper_succ_iff w M h1_i (.eqRefl N) hinv_lt).mpr ?_
        refine .andI hblks.andE₂.andE₁ (.andI ?_ ?_)
        · ipra_rw [hblks.andE₁] using [subst_isMaskedBlockUpper]; exact hLD_mask
        · ipra_rw [hblks.andE₂.andE₂.andE₁] using [subst_isRowMaskedRect]; exact hLX_mask
      have heq_full : Δimp ⊢[PRAAx] frameInverse p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') A' ≐ inv := by
        ipra_rw [hn_i] using [subst_frameInverse]; exact hA_inv_eq
      ipra_rw [heq_full] using [subst_isMaskedBlockUpper]
      exact hinv_mask
    have hval := (mbuInvOkBody_eq_one_iff w M hA_lt).mpr hspec
    exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))

/-- 17. Closure under matrix inversion (`frameInverse`) for any transitive block mask `M`. -/
theorem maskedBlockUpper_inv (w M : PTm 2) {p k x zM A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (htr : Γ ⊢[PRAAx] isTransitiveMask M k zM)
    (hA : Γ ⊢[PRAAx] isGL p (compSum w k x) A)
    (hM : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM (frameInverse p (compSum w k x) (compSum w k x) A) := by
  have hall := (maskedBlockUpper_inv_upto w M (x := x) hp htr).impE (le_refl k)
  have hne := all_elim (mbuInvOkBody w M) hall hA.andE₁
  have hone : Γ ⊢[PRAAx] inst2 (mbuInvOkBody w M) A (mbuData p k x zM) ≐ one := by
    refine .orE (mbuInvOkBody_cases w M p k x zM A) ?_ Prf.hyp0
    exact .botE _ (hne.wk.impE Prf.hyp0)
  exact ((mbuInvOkBody_eq_one_iff w M hA.andE₁).mp hone).impE hA |>.impE hM

#print axioms rowMaskVecInd_cases
#print axioms rowMaskVecInd_eq_one_iff
#print axioms rowMaskRectInd_eq_one_iff
#print axioms rowMaskVec_card
#print axioms rowMaskRect_card
#print axioms blockOf_lt
#print axioms blockOf_eq_of_interval
#print axioms blockOf_succ_lt
#print axioms blockOf_succ_ge
#print axioms sum_colRowMask_eq_maskedColRows
#print axioms maskedBlockUpperInd_eq_one_iff
#print axioms maskedBlockUpper_succ_iff
#print axioms maskedBlockUpper_gl_card
#print axioms parabolic_gl_card
#print axioms maskedBlockUpper_unit
#print axioms maskedBlockUpper_mul
#print axioms maskedBlockUpper_inv

end LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
