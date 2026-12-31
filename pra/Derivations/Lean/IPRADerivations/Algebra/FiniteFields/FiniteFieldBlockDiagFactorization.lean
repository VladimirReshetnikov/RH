import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPrimaryPairing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryNorm
import IPRADerivations.Foundations.FilteredSum
import IPRADerivations.Foundations.SignedGridProduct
import IPRADerivations.Combinatorics.PrimaryFlagContraction

/-! # Block-diagonal primary factorization over masked block-upper-triangular subgroups

Concrete `PackedRectangle` bridge between:
1. Filtered signed sums along mutual `retractsVia` bijections and conjugation transport from
   `twoFlagJointStabInd F G` to `maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask`
   (`filtered_signed_sum_eq`, `conj_signed_sum_eq`, `twoFlag_jointStab_signed_sum_to_mbu`).
2. `GL_N(𝔽_p)` primary `L²`-norm clearance in `PackedRectangle` coordinates from
   `ColumnPrimaryNorm.primary_norm` (`survivors_eq_glOrder`, `primary_raw_sq_sum_cleared`,
   `primary_gl_sq_sum_cleared`).
3. Levi–unipotent block-splitting factorization of diagonal-block products over
   `maskedBlockUpperGLInd w M` and cleared squared primary-weight norm over any masked
   block-upper-triangular subgroup (`mbuDiagBlock_triangular_prefix`,
   `mbuDiagBlock_triangular_last`, `mbuDiagProdZB_triangular_succ`,
   `maskedBlockUpper_diag_prod_sum_step`, `maskedBlockUpper_diag_prod_sum`,
   `maskedBlockUpper_primary_sq_sum_cleared`).

Note on imports: this module lives under `Algebra/FiniteFields/` and has **zero** direct or
transitive `IPRADerivations.AnalyticNumberTheory.GRH.*` file imports (the names `WordField.valid`
and `SpreadSingular.survivors` are namespace aliases defined in `Algebra/FiniteFields/` and
`AnalyticNumberTheory/ModularArithmetic/MatrixTuples/`).
-/

set_option autoImplicit false

open private isBoolBlockMask_at maskedBlockUpperInd_at maskedBlockUpperGLInd_at
  maskedBlockUpperInd_cases rowMaskRectInd_at sg_mul_sg
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular
open private twoFlagJointStabInd_cases indScaleZB_val
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation
open private conjInd_at twoFlagJointStabInd_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
open private frameIndBody frameIndData frameIndBody_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockTriangular

namespace LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (sgB inst2_sgB sg_cases all_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank rank_zero rank_succ rank_lt_size sel sel_spec sel_rank retractsVia subst_retractsVia retractsVia_at rank_eq_via)
open LeanProofs.IPRA.Foundations.FilteredSum (rank_sum)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors subst_survivors groupRank)
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry agree sameColumn ext
   frameTest subst_frameTest frameTest_cases
   conjugate subst_conjugate conjugate_inverse basisChange subst_basisChange basisChange_reverse
   triangular subst_triangular triangular_lt mul_lt
   upperPart subst_upperPart upperPart_at upperPart_lt lowerPart subst_lowerPart lowerPart_at lowerPart_lt
   horizontal horizontal_left horizontal_right horizontal_parts vertical_parts)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
  (primary primary_norm primary_raw
   standard standardInputs subst_standardInputs companion_field inputs data
   raw rawData subst_rawData raw_at group_sum matrix
   survivors_product choicesBody keep)
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct)
open LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank
  (qFalling qFallingBody qFalling_zero qFalling_succ qFalling_self_eq_glOrder)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (glOrder subst_glOrder glOrder_zero compSum compProdGLOrder)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_zero zprod_succ zprod_ext)
open LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction
  (zprod_mul_distrib zprod_ofNat_eq_prod)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primaryValue subst_primaryValue primarySupport primarySupport_cases primary_unit primary_off)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagDimTable twoFlagData subst_twoFlagData twoFlagBasis subst_twoFlagBasis
   twoFlagBasisInv subst_twoFlagBasisInv twoFlagBasis_spec)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_conjugate_iff
   topLeftBlock botLeftBlock topRightBlock botRightBlock
   triangular_blocks triangular_isGL_iff blockUpper2_iff_triangular
   glCount_eq_glOrder)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (isBoolRowMask isBoolBlockMask subst_isBoolBlockMask isRowMaskedRect subst_isRowMaskedRect
   rowMaskRectInd rowMaskRectData subst_rowMaskRectData rowMaskRect_card
   colRowMask colRowMask_at colRowMaskData subst_colRowMaskData maskedColRows sum_colRowMask_eq_maskedColRows
   maskedUpperArea subst_maskedUpperArea maskedUpperAreaStep maskedUpperAreaStep_at
   mbuData subst_mbuData isMaskedBlockUpper subst_isMaskedBlockUpper
   maskedBlockUpperInd maskedBlockUpperGLInd
   maskedBlockUpperInd_eq_one_iff maskedBlockUpper_succ_iff maskedBlockUpper_gl_card)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (lexCellWidth lexDomMask conjIndData subst_conjIndData conjInd
   conjugate_frameInverse compSum_twoFlag_eq_iter
   twoFlagJointStabData subst_twoFlagJointStabData twoFlagJointStabInd
   twoFlagJointStabInd_eq_one_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (diagBlock subst_diagBlock diagBlock_lt diagBlock_at)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
  (indScaleZB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0 — Private helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := PTm.subst_num σ 1

private theorem subst_inst_up_shift {m : ℕ} (s : PTm (m + 1)) (t : PTm m) :
    Syn.subst (Syn.inst s) (Syn.subst (up (fun i : Fin m => var i.succ)) (Syn.subst (fun i : Fin m => var i.succ) t)) =
    Syn.subst (fun i : Fin m => var i.succ) t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  congr 1

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_sg_local {k r : ℕ} (σ : Fin k → PTm r) (a : PTm k) :
    Syn.subst σ (sg a) = sg (Syn.subst σ a) := by
  simp only [sg, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem subst_pairT {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pairT a b) = pairT (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pairT, PTm.subst_add, PTm.subst_mul]

private theorem subst_rank_local {k r : ℕ} (σ : Fin k → PTm r) (K : PTm 2) (x p : PTm k) :
    Syn.subst σ (rank K x p) = rank K (Syn.subst σ x) (Syn.subst σ p) := by
  simp only [rank, subst_ap2]

private theorem subst_sel_local {k r : ℕ} (σ : Fin k → PTm r) (K : PTm 2) (idx P p : PTm k) :
    Syn.subst σ (sel K idx P p) = sel K (Syn.subst σ idx) (Syn.subst σ P) (Syn.subst σ p) := by
  simp only [sel, LeanProofs.IPRA.Foundations.BoundedReflection.wit, LeanProofs.IPRA.Search.mu, subst_ap2, subst_pairT]

private theorem zt_ext {a b : ZT n} (hp : a.pos = b.pos) (hn : a.neg = b.neg) : a = b := by
  cases a; cases b; cases hp; cases hn; rfl

private theorem subst_prime_local {k r : ℕ} (σ : Fin k → PTm r) (p : PTm k) :
    (prime p).subst σ = prime (Syn.subst σ p) :=
  LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime σ p

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [compSum, subst_ap2]

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i : Fin k => var i.succ) t := rfl

private theorem subst_size_local {k r : ℕ} (σ : Fin k → PTm r) (p a b : PTm k) :
    Syn.subst σ (size p a b) = size (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b) :=
  subst_size σ p a b

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem pair_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_pairT]

private theorem entry_congr_all {p₁ p₂ N₁ N₂ A₁ A₂ r₁ r₂ c₁ c₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p₁ N₁ A₁ r₁ c₁ ≐ entry p₂ N₂ A₂ r₂ c₂ := by
  ipra_rw [hp, hN, hA, hr, hc] using [subst_entry]

private theorem diagBlock_congr_all {p₁ p₂ N₁ N₂ a₁ a₂ b₁ b₂ c₁ c₂ A₁ A₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂)
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] diagBlock p₁ N₁ a₁ b₁ c₁ A₁ ≐ diagBlock p₂ N₂ a₂ b₂ c₂ A₂ := by
  ipra_rw [hp, hN, ha, hb, hc, hA] using [subst_diagBlock]

private theorem triangular_congr {p₁ p₂ N₁ N₂ m₁ m₂ t₁ t₂ D₁ D₂ X₁ X₂ T₁ T₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (ht : Γ ⊢[PRAAx] t₁ ≐ t₂)
    (hD : Γ ⊢[PRAAx] D₁ ≐ D₂) (hX : Γ ⊢[PRAAx] X₁ ≐ X₂) (hT : Γ ⊢[PRAAx] T₁ ≐ T₂) :
    Γ ⊢[PRAAx] triangular p₁ N₁ m₁ t₁ D₁ X₁ T₁ ≐ triangular p₂ N₂ m₂ t₂ D₂ X₂ T₂ := by
  ipra_rw [hp, hN, hm, ht, hD, hX, hT] using [subst_triangular]

private theorem isGL_congr {p N A₁ A₂ : PTm n} (heq : Γ ⊢[PRAAx] A₁ ≐ A₂)
    (h : Γ ⊢[PRAAx] isGL p N A₁) : Γ ⊢[PRAAx] isGL p N A₂ := by
  ipra_rw [heq] at h using [subst_isGL]
  exact h

private theorem nz_of_one {t : PTm n} (h : Γ ⊢[PRAAx] t ≐ one) :
    Γ ⊢[PRAAx] neg (t ≐ zero) :=
  .impI (one_ne_zero _ (h.wk.eqSymm.eqTrans Prf.hyp0))

private theorem nz_of_one_le {t : PTm n} (h : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] neg (t ≐ zero) :=
  .impI (lt_zero_absurd Fm.bot (lt_of_lt_of_le Order.zero_lt_one (le_congr (.eqRefl one) Prf.hyp0 h.wk)))

private theorem sg_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sg a ≐ sg b := by
  ipra_rw [h] using [subst_sg_local]

private theorem sg_of_bool_eq {b : PTm n} (h : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] sg b ≐ b :=
  .orE h ((sg_of_zero Prf.hyp0).eqTrans Prf.hyp0.eqSymm)
    ((sg_of_ne (nz_of_one Prf.hyp0)).eqTrans Prf.hyp0.eqSymm)

private theorem pw_one_le' {p : PTm n} (h1 : Γ ⊢[PRAAx] le one p) (e : PTm n) :
    Γ ⊢[PRAAx] le one (pw p e) :=
  pw_one_le h1 e

private theorem eq_succ_pred_of_one_le {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le h

private theorem size_one_le {p a b : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (size p a b) :=
  pw_one_le' (pw_one_le' h1 a) b

private theorem zt_eq_refl {a : ZT n} : Γ ⊢[PRAAx] ZT.eq a a := ZT.derive rfl

private theorem zt_eq_symm {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] ZT.eq b a := ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {a b c : ZT n}
    (h₁ : Γ ⊢[PRAAx] ZT.eq a b) (h₂ : Γ ⊢[PRAAx] ZT.eq b c) :
    Γ ⊢[PRAAx] ZT.eq a c := ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem zt_mul_congr {a₁ a₂ b₁ b₂ : ZT n}
    (ha : Γ ⊢[PRAAx] ZT.eq a₁ a₂) (hb : Γ ⊢[PRAAx] ZT.eq b₁ b₂) :
    Γ ⊢[PRAAx] ZT.eq (a₁ * b₁) (a₂ * b₂) :=
  ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq ha, ZT.toZ_eq hb])

private theorem zt_toZ_ofNat_zero :
    ZT.toZ Γ (ZT.ofNat (zero : PTm n)) = 0 := by
  simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]

private theorem zt_toZ_ofNat_one :
    ZT.toZ Γ (ZT.ofNat (one : PTm n)) = 1 := by
  simp only [ZT.toZ_ofNat, Q.mk_one, map_one]

private theorem indScaleZB_val' (H : PTm 2) (f : ZB) (A zH zf : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB H f).val A (pairT zH zf))
      (ZT.ofNat (inst2 H A zH) * f.val A zf) :=
  indScaleZB_val H f A zH zf

private theorem zt_eq_congr_indScale_sum {H₁ H₂ : PTm 2} {f₁ f₂ : ZB} {N zH₁ zH₂ zf₁ zf₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (ZT.ofNat (inst2 H₁ (var 0) (Syn.shift zH₁)) * f₁.val (var 0) (Syn.shift zf₁))
            (ZT.ofNat (inst2 H₂ (var 0) (Syn.shift zH₂)) * f₂.val (var 0) (Syn.shift zf₂)))) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB H₁ f₁).sum N (pairT zH₁ zf₁))
      ((indScaleZB H₂ f₂).sum N (pairT zH₂ zf₂)) := by
  apply ZT.derive
  refine ZB.toZ_sum_congr _ _ _ _ N ?_
  ipra_enter [hi] using [ZB.subst_val, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, subst_inst2, subst_pairT]
  have hpt := h.allOpen.wk.impE hi
  exact zt_eq_trans (indScaleZB_val' H₁ f₁ _ _ _)
    (zt_eq_trans hpt (zt_eq_symm (indScaleZB_val' H₂ f₂ _ _ _)))

private theorem compSum_mono_local (w : PTm 2) {a b : PTm n} (x : PTm n)
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (compSum w a x) (compSum w b x) := by
  have hd : Γ ⊢[PRAAx] le (compSum w a x) (compSum w (a + monus b a) x) := by
    have hstep : ∀ (Δ : List (Fm PTm n)) (a' x' d' : PTm n),
        Δ ⊢[PRAAx] le (compSum w a' x') (compSum w (a' + d') x') := by
      intro Δ a' x' d'
      ipra_induct d' using [subst_le, subst_compSum_local]
      · exact le_congr (.eqRefl _) (by ipra_rw [add_zero] using [subst_compSum_local]) (le_refl _)
      · refine le_trans (b := compSum w (Syn.shift a' + var 0) (Syn.shift x')) Prf.hyp0
          (le_congr (.eqRefl _) ?_ (le_add_right _ (inst2 w (Syn.shift a' + var 0) (Syn.shift x'))))
        exact ((congrAp2 (sumF w) (add_succ (Syn.shift a') (var 0)) (.eqRefl (Syn.shift x'))).eqTrans
          (sum_succ w (Syn.shift a' + var 0) (Syn.shift x'))).eqSymm
    exact hstep Γ a x (monus b a)
  exact le_congr (.eqRefl _) (congrAp2 (sumF w) (eq_add_of_le h).eqSymm (.eqRefl _)) hd

private theorem compSum_add_le_of_lt (w : PTm 2) {a k : PTm n} (x : PTm n)
    (h : Γ ⊢[PRAAx] lt a k) :
    Γ ⊢[PRAAx] le (compSum w a x + inst2 w a x) (compSum w k x) :=
  le_congr (sum_succ w a x) (.eqRefl _) (compSum_mono_local w x h)

private theorem maskedBlockUpperInd_cases_local (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] (inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ zero) ⋎
      (inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) ≐ one) :=
  maskedBlockUpperInd_cases w M p k x zM A

private theorem maskedBlockUpperGLInd_at' (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM) ≐
      frameTest p (compSum w k x) (compSum w k x) A *
        inst2 (maskedBlockUpperInd w M) A (mbuData p k x zM) :=
  maskedBlockUpperGLInd_at w M p k x zM A

private theorem bool_mul_cases {a b : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] (a * b ≐ zero) ⋎ (a * b ≐ one) :=
  .orE ha (.orI₁ (mul_eq_zero_of_left Prf.hyp0))
    (.orE hb.wk (.orI₁ (mul_eq_zero_of_right Prf.hyp0))
      (.orI₂ ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))))

private theorem bool_mul_eq_one_iff {a b : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    (Γ ⊢[PRAAx] a * b ≐ one) ↔ (Γ ⊢[PRAAx] a ≐ one ⋏ b ≐ one) := by
  constructor
  · intro h
    refine .orE ha ?_ ?_
    · exact one_ne_zero _ (h.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))
    · refine .orE hb.wk ?_ (.andI Prf.hyp1 Prf.hyp0)
      exact one_ne_zero _ (h.wk.wk.eqSymm.eqTrans (mul_eq_zero_of_right Prf.hyp0))
  · intro h
    exact (congrMul h.andE₁ h.andE₂).eqTrans (one_mul one)

private theorem maskedBlockUpperGLInd_cases (w M : PTm 2) (p k x zM A : PTm n) :
    Γ ⊢[PRAAx] (inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM) ≐ zero) ⋎
      (inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM) ≐ one) := by
  have hat := maskedBlockUpperGLInd_at' (Γ := Γ) w M p k x zM A
  exact .orE (bool_mul_cases (frameTest_cases p (compSum w k x) (compSum w k x) A)
      (maskedBlockUpperInd_cases_local w M p k x zM A))
    (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))

private theorem maskedBlockUpperGLInd_eq_one_iff_local (w M : PTm 2) {p k x zM A : PTm n}
    (hA : Γ ⊢[PRAAx] lt A (size p (compSum w k x) (compSum w k x))) :
    (Γ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) A (mbuData p k x zM) ≐ one) ↔
      (Γ ⊢[PRAAx] isGL p (compSum w k x) A ⋏ isMaskedBlockUpper w M p k x zM A) := by
  have hat := maskedBlockUpperGLInd_at' (Γ := Γ) w M p k x zM A
  have hiff := bool_mul_eq_one_iff (Γ := Γ) (frameTest_cases p (compSum w k x) (compSum w k x) A)
    (maskedBlockUpperInd_cases_local w M p k x zM A)
  constructor
  · intro h
    have h1 := hiff.mp (hat.eqSymm.eqTrans h)
    exact .andI (.andI hA h1.andE₁) ((maskedBlockUpperInd_eq_one_iff w M p k x zM A).mp h1.andE₂)
  · intro h
    exact hat.eqTrans (hiff.mpr (.andI h.andE₁.andE₂
      ((maskedBlockUpperInd_eq_one_iff w M p k x zM A).mpr h.andE₂)))

private theorem rowMaskRectInd_cases_local (R : PTm 2) (p m t u X : PTm n) :
    Γ ⊢[PRAAx] (inst2 (rowMaskRectInd R) X (rowMaskRectData p m t u) ≐ zero) ⋎
      (inst2 (rowMaskRectInd R) X (rowMaskRectData p m t u) ≐ one) := by
  have hat := rowMaskRectInd_at (Γ := Γ) R p m t u X
  exact .orE (all_cases _ _ _) (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))

private theorem twoFlagJointStabInd_cases_local (F G : PTm 2) (p N r s zF zG A : PTm n) :
    Γ ⊢[PRAAx] (inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ zero) ⋎
      (inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one) :=
  twoFlagJointStabInd_cases F G p N r s zF zG A

private theorem subst_topLeftBlock_local {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (topLeftBlock p N m t A) =
      topLeftBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp only [topLeftBlock, subst_upperPart, subst_rem_local, subst_size]

private theorem subst_botLeftBlock_local {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (botLeftBlock p N m t A) =
      botLeftBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp only [botLeftBlock, subst_lowerPart, subst_rem_local, subst_size]

private theorem subst_topRightBlock_local {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (topRightBlock p N m t A) =
      topRightBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp only [topRightBlock, subst_upperPart, subst_quo_local, subst_size]

private theorem subst_botRightBlock_local {k r : ℕ} (σ : Fin k → PTm r) (p N m t A : PTm k) :
    Syn.subst σ (botRightBlock p N m t A) =
      botRightBlock (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ A) := by
  simp only [botRightBlock, subst_lowerPart, subst_quo_local, subst_size]

private theorem entry_topLeft_eq {p N m t A r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] entry p m (topLeftBlock p N m t A) r c ≐ entry p N A r c := by
  have hp := horizontal_parts h1 hn hA
  have hrN : Γ ⊢[PRAAx] lt r N := lt_of_lt_of_le hr (le_congr (.eqRefl _) hn.eqSymm (le_add_right m t))
  have hu := upperPart_at h1 hn hp.andE₁ hr hc
  have hl := horizontal_left (rem A (size p N m)) (quo A (size p N m)) h1 hrN hc
  exact hu.eqTrans (hl.eqSymm.eqTrans (entry_congr_all (.eqRefl _) (.eqRefl _) hp.andE₂.andE₂ (.eqRefl _) (.eqRefl _)))

private theorem entry_botRight_eq {p N m t A r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hr : Γ ⊢[PRAAx] lt r t) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] entry p t (botRightBlock p N m t A) r c ≐ entry p N A (m + r) (m + c) := by
  have hp := horizontal_parts h1 hn hA
  have hmrN : Γ ⊢[PRAAx] lt (m + r) N :=
    lt_congr (.eqRefl _) hn.eqSymm (Order.add_lt_add_left m hr)
  have hl := lowerPart_at h1 hn hp.andE₂.andE₁ hr hc
  have hri := horizontal_right (quo A (size p N m)) c h1 hp.andE₁ hmrN
  exact hl.eqTrans (hri.eqSymm.eqTrans (entry_congr_all (.eqRefl _) (.eqRefl _) hp.andE₂.andE₂ (.eqRefl _) (.eqRefl _)))

private theorem pair_lt_local {a b M N : PTm n}
    (ha : Γ ⊢[PRAAx] lt a M) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] lt (a + M * b) (M * N) := by
  have h1 : Γ ⊢[PRAAx] lt (a + M * b) (M + M * b) :=
    lt_congr (add_comm _ _) (add_comm _ _) (Order.add_lt_add_left (M * b) ha)
  have h2 : Γ ⊢[PRAAx] M + M * b ≐ M * succ b :=
    (add_comm M (M * b)).eqTrans (mul_succ M b).eqSymm
  exact lt_of_lt_of_le (lt_congr (.eqRefl _) h2 h1) (Common.mul_le_mul (le_refl M) hb)

private theorem pair_rem_local {a b M : PTm n} (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] rem (a + M * b) M ≐ a := by
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (lt_of_lt_of_le Order.zero_lt_one (lt_of_le_of_lt (zero_le a) ha))
  exact (congrAp2 remF ((add_comm a (M * b)).eqTrans (congrAdd (mul_comm M b) (.eqRefl a))) (.eqRefl M)).eqTrans
    (LeanProofs.IPRA.Foundations.FiniteSetExponential.pair_snd (i := b) hM ha)

private theorem pair_quo_local {a b M : PTm n} (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] quo (a + M * b) M ≐ b := by
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (lt_of_lt_of_le Order.zero_lt_one (lt_of_le_of_lt (zero_le a) ha))
  exact (congrAp2 quoF ((add_comm a (M * b)).eqTrans (congrAdd (mul_comm M b) (.eqRefl a))) (.eqRefl M)).eqTrans
    (LeanProofs.IPRA.Foundations.FiniteSetExponential.pair_fst (i := b) hM ha)

private theorem div_lt_of_lt_mul_local {c M N : PTm n}
    (hc : Γ ⊢[PRAAx] lt c (M * N)) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] lt (quo c M) N :=
  LeanProofs.IPRA.Foundations.FiniteSetExponential.fst_lt (Common.pos_of_one_le hM)
    (lt_congr (.eqRefl _) (mul_comm M N) hc)

/-! ## Public definitions -/

/-- Boolean indicator for `isGL p N A` under parameter `pairT p N`. -/
def glInd : PTm 2 :=
  frameTest (fstT (var 1)) (sndT (var 1)) (sndT (var 1)) (var 0)

theorem glInd_at (p N A : PTm n) :
    Γ ⊢[PRAAx] inst2 glInd A (pairT p N) ≐ frameTest p N N A := by
  ipra_eval [glInd, subst_frameTest]

theorem glInd_cases (p N A : PTm n) :
    Γ ⊢[PRAAx] (inst2 glInd A (pairT p N) ≐ zero) ⋎ (inst2 glInd A (pairT p N) ≐ one) := by
  have h := glInd_at (Γ := Γ) p N A
  exact .orE (frameTest_cases p N N A) (.orI₁ (h.wk.eqTrans Prf.hyp0)) (.orI₂ (h.wk.eqTrans Prf.hyp0))

/-- Signed body `ZT.sq (primaryValue p N d H A)` under parameter `pairT (pairT p N) (pairT d H)`. -/
def primarySqZB : ZB :=
  let v := ZT.sq (primaryValue (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))
  ⟨v.pos, v.neg⟩

theorem primarySqZB_val (p N d H A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primarySqZB.val A (pairT (pairT p N) (pairT d H)))
      (ZT.sq (primaryValue p N d H A)) := by
  let param := pairT (pairT p N) (pairT d H)
  have hp : Γ ⊢[PRAAx] fstT (fstT param) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p N)
  have hN : Γ ⊢[PRAAx] sndT (fstT param) ≐ N := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p N)
  have hd : Γ ⊢[PRAAx] fstT (sndT param) ≐ d := (fst_congr (snd_pair _ _)).eqTrans (fst_pair d H)
  have hH : Γ ⊢[PRAAx] sndT (sndT param) ≐ H := (snd_congr (snd_pair _ _)).eqTrans (snd_pair d H)
  have hs : primarySqZB.val A param =
      ZT.sq (primaryValue (fstT (fstT param)) (sndT (fstT param))
        (fstT (sndT param)) (sndT (sndT param)) A) := by
    change ZT.subst ![A, param] (ZT.sq (primaryValue (fstT (fstT (var 1))) (sndT (fstT (var 1)))
      (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))) = _
    rw [ZT.subst_sq]
    congr 1
    simp only [subst_primaryValue, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  apply ZT.derive
  have hpv : Γ ⊢[PRAAx] ZT.eq
      (primaryValue (fstT (fstT param)) (sndT (fstT param))
        (fstT (sndT param)) (sndT (sndT param)) A)
      (primaryValue p N d H A) := by
    ipra_rw [hp, hN, hd, hH] using [ZT.subst_eq, subst_primaryValue]
    exact zt_eq_refl
  rw [ZT.toZ_sq, ZT.toZ_sq, ZT.toZ_eq hpv]

/-- Pullback `B ↦ f(conjugate p N P L B, zf)` under parameter `pairT (conjIndData p N P L) zf`. -/
def conjFuncZB (f : ZB) : ZB :=
  let cd := fstT (var 1)
  let p := fstT (fstT cd)
  let N := sndT (fstT cd)
  let P := fstT (sndT cd)
  let L := sndT (sndT cd)
  let zf := sndT (var 1)
  let B := conjugate p N P L (var 0)
  ⟨inst2 f.pos B zf, inst2 f.neg B zf⟩

theorem conjFuncZB_val (f : ZB) (p N P L zf B : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((conjFuncZB f).val B (pairT (conjIndData p N P L) zf))
      (f.val (conjugate p N P L B) zf) := by
  let param := pairT (conjIndData p N P L) zf
  have hcd : Γ ⊢[PRAAx] fstT param ≐ conjIndData p N P L := fst_pair _ _
  have hzf : Γ ⊢[PRAAx] sndT param ≐ zf := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT param)) ≐ p :=
    (fst_congr (fst_congr hcd)).eqTrans ((fst_congr (fst_pair _ _)).eqTrans (fst_pair p N))
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT param)) ≐ N :=
    (snd_congr (fst_congr hcd)).eqTrans ((snd_congr (fst_pair _ _)).eqTrans (snd_pair p N))
  have hP : Γ ⊢[PRAAx] fstT (sndT (fstT param)) ≐ P :=
    (fst_congr (snd_congr hcd)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair P L))
  have hL : Γ ⊢[PRAAx] sndT (sndT (fstT param)) ≐ L :=
    (snd_congr (snd_congr hcd)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair P L))
  have hconj : Γ ⊢[PRAAx]
      conjugate (fstT (fstT (fstT param))) (sndT (fstT (fstT param)))
        (fstT (sndT (fstT param))) (sndT (sndT (fstT param))) B ≐
      conjugate p N P L B := by
    ipra_rw [hp, hN, hP, hL] using [subst_conjugate]
  have hs : ∀ (part : PTm 2),
      inst2 (inst2 part (conjugate (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (var 0)) (sndT (var 1))) B param =
      inst2 part (conjugate (fstT (fstT (fstT param))) (sndT (fstT (fstT param)))
        (fstT (sndT (fstT param))) (sndT (sndT (fstT param))) B) (sndT param) := by
    intro part
    change Syn.subst ![B, param] (inst2 part _ _) = _
    rw [subst_inst2]
    simp only [subst_conjugate, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply ZT.derive
  simp only [ZB.toZ_val, conjFuncZB]
  change Groth.ι (Q.mk Γ (inst2 _ B param)) - Groth.ι (Q.mk Γ (inst2 _ B param)) = _
  rw [hs f.pos, hs f.neg, natEq (congrInst2 f.pos hconj hzf), natEq (congrInst2 f.neg hconj hzf)]

/-- The `a`-th diagonal block of a matrix `B` indexed by composition `w` of length `k`. -/
def mbuDiagBlock (w : PTm 2) (p k x a B : PTm n) : PTm n :=
  diagBlock p (compSum w k x) (compSum w a x) (inst2 w a x)
    (monus (compSum w k x) (compSum w a x + inst2 w a x)) B

@[simp] theorem subst_mbuDiagBlock {k' r' : ℕ} (σ : Fin k' → PTm r')
    (w : PTm 2) (p k x a B : PTm k') :
    Syn.subst σ (mbuDiagBlock w p k x a B) =
      mbuDiagBlock w (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ a) (Syn.subst σ B) := by
  simp only [mbuDiagBlock, subst_diagBlock, subst_compSum_local, subst_inst2, PTm.subst_monus, PTm.subst_add]

/-- Signed factor `a ↦ f(mbuDiagBlock w p k x a B, pairT a zf)` under parameter
`pairT (pairT (pairT p k) (pairT x B)) zf`. -/
def mbuDiagFactorZB (w : PTm 2) (f : ZB) : ZB :=
  let d := fstT (var 1)
  let pk := fstT d
  let xB := sndT d
  let p := fstT pk
  let k := sndT pk
  let x := fstT xB
  let B := sndT xB
  let zf := sndT (var 1)
  let D := mbuDiagBlock w p k x (var 0) B
  let z := pairT (var 0) zf
  ⟨inst2 f.pos D z, inst2 f.neg D z⟩

theorem mbuDiagFactorZB_val (w : PTm 2) (f : ZB) (p k x B zf a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((mbuDiagFactorZB w f).val a (pairT (pairT (pairT p k) (pairT x B)) zf))
      (f.val (mbuDiagBlock w p k x a B) (pairT a zf)) := by
  let param := pairT (pairT (pairT p k) (pairT x B)) zf
  have hd : Γ ⊢[PRAAx] fstT param ≐ pairT (pairT p k) (pairT x B) := fst_pair _ _
  have hzf : Γ ⊢[PRAAx] sndT param ≐ zf := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT param)) ≐ p :=
    (fst_congr (fst_congr hd)).eqTrans ((fst_congr (fst_pair _ _)).eqTrans (fst_pair p k))
  have hk : Γ ⊢[PRAAx] sndT (fstT (fstT param)) ≐ k :=
    (snd_congr (fst_congr hd)).eqTrans ((snd_congr (fst_pair _ _)).eqTrans (snd_pair p k))
  have hx : Γ ⊢[PRAAx] fstT (sndT (fstT param)) ≐ x :=
    (fst_congr (snd_congr hd)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair x B))
  have hB : Γ ⊢[PRAAx] sndT (sndT (fstT param)) ≐ B :=
    (snd_congr (snd_congr hd)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair x B))
  have hD : Γ ⊢[PRAAx]
      mbuDiagBlock w (fstT (fstT (fstT param))) (sndT (fstT (fstT param)))
        (fstT (sndT (fstT param))) a (sndT (sndT (fstT param))) ≐
      mbuDiagBlock w p k x a B := by
    ipra_rw [hp, hk, hx, hB] using [subst_mbuDiagBlock]
  have hz : Γ ⊢[PRAAx] pairT a (sndT param) ≐ pairT a zf := pair_congr (.eqRefl a) hzf
  have hs : ∀ (part : PTm 2),
      inst2 (inst2 part (mbuDiagBlock w (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (fstT (sndT (fstT (var 1)))) (var 0) (sndT (sndT (fstT (var 1))))) (pairT (var 0) (sndT (var 1)))) a param =
      inst2 part (mbuDiagBlock w (fstT (fstT (fstT param))) (sndT (fstT (fstT param)))
        (fstT (sndT (fstT param))) a (sndT (sndT (fstT param)))) (pairT a (sndT param)) := by
    intro part
    change Syn.subst ![a, param] (inst2 part _ _) = _
    rw [subst_inst2]
    simp only [subst_mbuDiagBlock, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply ZT.derive
  simp only [ZB.toZ_val, mbuDiagFactorZB]
  change Groth.ι (Q.mk Γ (inst2 _ a param)) - Groth.ι (Q.mk Γ (inst2 _ a param)) = _
  rw [hs f.pos, hs f.neg, natEq (congrInst2 f.pos hD hz), natEq (congrInst2 f.neg hD hz)]

/-- Diagonal-block product `B ↦ ∏_{a < k} f(mbuDiagBlock w p k x a B, pairT a zf)` under
parameter `pairT (pairT p k) (pairT x zf)`. -/
def mbuDiagProdZB (w : PTm 2) (f : ZB) : ZB :=
  let pk := fstT (var 1)
  let xzf := sndT (var 1)
  let p := fstT pk
  let k := sndT pk
  let x := fstT xzf
  let zf := sndT xzf
  let v := zprod (mbuDiagFactorZB w f) k (pairT (pairT (pairT p k) (pairT x (var 0))) zf)
  ⟨v.pos, v.neg⟩

theorem mbuDiagProdZB_val (w : PTm 2) (f : ZB) (p k x zf B : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((mbuDiagProdZB w f).val B (pairT (pairT p k) (pairT x zf)))
      (zprod (mbuDiagFactorZB w f) k (pairT (pairT (pairT p k) (pairT x B)) zf)) := by
  let param := pairT (pairT p k) (pairT x zf)
  have hp : Γ ⊢[PRAAx] fstT (fstT param) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p k)
  have hk : Γ ⊢[PRAAx] sndT (fstT param) ≐ k := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p k)
  have hx : Γ ⊢[PRAAx] fstT (sndT param) ≐ x := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x zf)
  have hzf : Γ ⊢[PRAAx] sndT (sndT param) ≐ zf := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x zf)
  have h1 : (mbuDiagProdZB w f).val B param =
      zprod (mbuDiagFactorZB w f) (sndT (fstT param))
        (pairT (pairT (pairT (fstT (fstT param)) (sndT (fstT param)))
          (pairT (fstT (sndT param)) B)) (sndT (sndT param))) := by
    apply zt_ext
    · change Syn.subst ![B, param] (zprod (mbuDiagFactorZB w f) _ _).pos = _
      simp only [zprod, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    · change Syn.subst ![B, param] (zprod (mbuDiagFactorZB w f) _ _).neg = _
      simp only [zprod, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1]
  ipra_rw [hp, hk, hx, hzf] using [ZT.subst_eq, subst_zprod, subst_pairT]
  exact zt_eq_refl

/-- Factor `a ↦ ∑_{D ∈ GL_{w(a,x)}(𝔽_p)} f(D, pairT a zf)` under parameter `pairT (pairT p x) zf`. -/
def glBlockSumZB (w : PTm 2) (f : ZB) : ZB :=
  let px := fstT (var 1)
  let p := fstT px
  let x := sndT px
  let zf := sndT (var 1)
  let wa := inst2 w (var 0) x
  let v := (indScaleZB glInd f).sum (size p wa wa) (pairT (pairT p wa) (pairT (var 0) zf))
  ⟨v.pos, v.neg⟩

theorem glBlockSumZB_val (w : PTm 2) (f : ZB) (p x zf a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((glBlockSumZB w f).val a (pairT (pairT p x) zf))
      ((indScaleZB glInd f).sum (size p (inst2 w a x) (inst2 w a x))
        (pairT (pairT p (inst2 w a x)) (pairT a zf))) := by
  let param := pairT (pairT p x) zf
  have hp : Γ ⊢[PRAAx] fstT (fstT param) ≐ p := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p x)
  have hx : Γ ⊢[PRAAx] sndT (fstT param) ≐ x := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p x)
  have hzf : Γ ⊢[PRAAx] sndT param ≐ zf := snd_pair _ _
  have h1 : (glBlockSumZB w f).val a param =
      (indScaleZB glInd f).sum (size (fstT (fstT param)) (inst2 w a (sndT (fstT param))) (inst2 w a (sndT (fstT param))))
        (pairT (pairT (fstT (fstT param)) (inst2 w a (sndT (fstT param)))) (pairT a (sndT param))) := by
    apply zt_ext
    · change Syn.subst ![a, param] ((indScaleZB glInd f).sum _ _).pos = _
      simp only [ZB.sum, subst_ap2, subst_size, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    · change Syn.subst ![a, param] ((indScaleZB glInd f).sum _ _).neg = _
      simp only [ZB.sum, subst_ap2, subst_size, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1]
  ipra_rw [hp, hx, hzf] using [ZT.subst_eq, ZB.subst_sum, subst_size, subst_inst2, subst_pairT]
  exact zt_eq_refl

/-- Primary-weight squared factor returning `ZT.sq (primaryValue p (w a) d_a H_a D)` when `w a ≥ 1`
and `ZT.ofNat one` when `w a = 0`, under parameter `pairT a (pairT (pairT p x) zD)`. -/
def mbuPrimarySqFactorZB (w dH : PTm 2) : ZB :=
  let a := fstT (var 1)
  let rst := sndT (var 1)
  let px := fstT rst
  let p := fstT px
  let x := sndT px
  let zD := sndT rst
  let wa := inst2 w a x
  let d := fstT (inst2 dH a zD)
  let H := sndT (inst2 dH a zD)
  let b := sg wa
  let sq := ZT.sq (primaryValue p wa d H (var 0))
  ⟨b * sq.pos + monus one b, b * sq.neg⟩

theorem mbuPrimarySqFactorZB_val_pos (w dH : PTm 2) {p x zD a D : PTm n}
    (hw : Γ ⊢[PRAAx] le one (inst2 w a x)) :
    Γ ⊢[PRAAx] ZT.eq
      ((mbuPrimarySqFactorZB w dH).val D (pairT a (pairT (pairT p x) zD)))
      (ZT.sq (primaryValue p (inst2 w a x) (fstT (inst2 dH a zD)) (sndT (inst2 dH a zD)) D)) := by
  let param := pairT a (pairT (pairT p x) zD)
  have ha : Γ ⊢[PRAAx] fstT param ≐ a := fst_pair _ _
  have hrst : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT p x) zD := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ p :=
    (fst_congr (fst_congr hrst)).eqTrans ((fst_congr (fst_pair _ _)).eqTrans (fst_pair p x))
  have hx : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ x :=
    (snd_congr (fst_congr hrst)).eqTrans ((snd_congr (fst_pair _ _)).eqTrans (snd_pair p x))
  have hzD : Γ ⊢[PRAAx] sndT (sndT param) ≐ zD :=
    (snd_congr hrst).eqTrans (snd_pair _ _)
  have hwa : Γ ⊢[PRAAx] inst2 w (fstT param) (sndT (fstT (sndT param))) ≐ inst2 w a x :=
    congrInst2 w ha hx
  have hdH : Γ ⊢[PRAAx] inst2 dH (fstT param) (sndT (sndT param)) ≐ inst2 dH a zD :=
    congrInst2 dH ha hzD
  have hb : Γ ⊢[PRAAx] sg (inst2 w (fstT param) (sndT (fstT (sndT param)))) ≐ one :=
    sg_of_ne (nz_of_one_le (le_congr (.eqRefl one) hwa.eqSymm hw))
  have hpv : Γ ⊢[PRAAx] ZT.eq
      (primaryValue (fstT (fstT (sndT param)))
        (inst2 w (fstT param) (sndT (fstT (sndT param))))
        (fstT (inst2 dH (fstT param) (sndT (sndT param))))
        (sndT (inst2 dH (fstT param) (sndT (sndT param)))) D)
      (primaryValue p (inst2 w a x) (fstT (inst2 dH a zD)) (sndT (inst2 dH a zD)) D) := by
    have hd := fst_congr hdH; have hH := snd_congr hdH
    ipra_rw [hp, hwa, hd, hH] using [ZT.subst_eq, subst_primaryValue]
    exact zt_eq_refl
  let p0 := fstT (fstT (sndT param))
  let wa0 := inst2 w (fstT param) (sndT (fstT (sndT param)))
  let d0 := fstT (inst2 dH (fstT param) (sndT (sndT param)))
  let H0 := sndT (inst2 dH (fstT param) (sndT (sndT param)))
  let sq0 := ZT.sq (primaryValue p0 wa0 d0 H0 D)
  have hsq_subst : ZT.subst ![D, param]
      (ZT.sq (primaryValue (fstT (fstT (sndT (var 1))))
        (inst2 w (fstT (var 1)) (sndT (fstT (sndT (var 1)))))
        (fstT (inst2 dH (fstT (var 1)) (sndT (sndT (var 1)))))
        (sndT (inst2 dH (fstT (var 1)) (sndT (sndT (var 1))))) (var 0))) = sq0 := by
    rw [ZT.subst_sq]
    congr 1
    simp only [subst_primaryValue, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, p0, wa0, d0, H0]
  have hs : (mbuPrimarySqFactorZB w dH).val D param =
      ⟨sg wa0 * sq0.pos + monus one (sg wa0), sg wa0 * sq0.neg⟩ := by
    apply zt_ext
    · change Syn.subst ![D, param] _ = _
      simp only [mbuPrimarySqFactorZB, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_one_local, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, wa0]
      exact congrArg (fun t => sg wa0 * t + monus one (sg wa0)) (congrArg ZT.pos hsq_subst)
    · change Syn.subst ![D, param] _ = _
      simp only [mbuPrimarySqFactorZB, PTm.subst_mul,
        subst_sg_local, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, wa0]
      exact congrArg (fun t => sg wa0 * t) (congrArg ZT.neg hsq_subst)
  rw [hs]
  apply ZT.derive
  have hb' : Γ ⊢[PRAAx] sg wa0 ≐ one := hb
  have hmon : Γ ⊢[PRAAx] monus one (sg wa0) ≐ zero :=
    (congrMonus (.eqRefl one) hb').eqTrans (monus_self one)
  simp only [ZT.toZ]
  rw [Q.mk_add, Q.mk_mul, Q.mk_mul, map_add, map_mul, map_mul,
      natEq hb', natEq hmon, Q.mk_one, Q.mk_zero, map_one, map_zero]
  have hsq : ZT.toZ Γ sq0 =
      ZT.toZ Γ (ZT.sq (primaryValue p (inst2 w a x) (fstT (inst2 dH a zD)) (sndT (inst2 dH a zD)) D)) := by
    rw [show sq0 = ZT.sq (primaryValue p0 wa0 d0 H0 D) from rfl, ZT.toZ_sq, ZT.toZ_sq, ZT.toZ_eq hpv]
  simp only [ZT.toZ] at hsq
  rw [← hsq]
  ring

theorem mbuPrimarySqFactorZB_val_zero (w dH : PTm 2) {p x zD a D : PTm n}
    (hw : Γ ⊢[PRAAx] inst2 w a x ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq
      ((mbuPrimarySqFactorZB w dH).val D (pairT a (pairT (pairT p x) zD)))
      (ZT.ofNat one) := by
  let param := pairT a (pairT (pairT p x) zD)
  have ha : Γ ⊢[PRAAx] fstT param ≐ a := fst_pair _ _
  have hrst : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT p x) zD := snd_pair _ _
  have hx : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ x :=
    (snd_congr (fst_congr hrst)).eqTrans ((snd_congr (fst_pair _ _)).eqTrans (snd_pair p x))
  have hb : Γ ⊢[PRAAx] sg (inst2 w (fstT param) (sndT (fstT (sndT param)))) ≐ zero :=
    sg_of_zero ((congrInst2 w ha hx).eqTrans hw)
  let p0 := fstT (fstT (sndT param))
  let wa0 := inst2 w (fstT param) (sndT (fstT (sndT param)))
  let d0 := fstT (inst2 dH (fstT param) (sndT (sndT param)))
  let H0 := sndT (inst2 dH (fstT param) (sndT (sndT param)))
  let sq0 := ZT.sq (primaryValue p0 wa0 d0 H0 D)
  have hsq_subst : ZT.subst ![D, param]
      (ZT.sq (primaryValue (fstT (fstT (sndT (var 1))))
        (inst2 w (fstT (var 1)) (sndT (fstT (sndT (var 1)))))
        (fstT (inst2 dH (fstT (var 1)) (sndT (sndT (var 1)))))
        (sndT (inst2 dH (fstT (var 1)) (sndT (sndT (var 1))))) (var 0))) = sq0 := by
    rw [ZT.subst_sq]
    congr 1
    simp only [subst_primaryValue, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, p0, wa0, d0, H0]
  have hs : (mbuPrimarySqFactorZB w dH).val D param =
      ⟨sg wa0 * sq0.pos + monus one (sg wa0), sg wa0 * sq0.neg⟩ := by
    apply zt_ext
    · change Syn.subst ![D, param] _ = _
      simp only [mbuPrimarySqFactorZB, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_one_local, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, wa0]
      exact congrArg (fun t => sg wa0 * t + monus one (sg wa0)) (congrArg ZT.pos hsq_subst)
    · change Syn.subst ![D, param] _ = _
      simp only [mbuPrimarySqFactorZB, PTm.subst_mul,
        subst_sg_local, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, wa0]
      exact congrArg (fun t => sg wa0 * t) (congrArg ZT.neg hsq_subst)
  rw [hs]
  apply ZT.derive
  have hb' : Γ ⊢[PRAAx] sg wa0 ≐ zero := hb
  have hmon : Γ ⊢[PRAAx] monus one (sg wa0) ≐ one :=
    (congrMonus (.eqRefl one) hb').eqTrans (monus_zero one)
  simp only [ZT.toZ, ZT.ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul,
    natEq hb', natEq hmon, Q.mk_zero, Q.mk_one, map_zero, map_one]
  ring

/-- Clearing factor `monus (pw p (w a)) one` when `w a ≥ 1`, and `one` when `w a = 0`. -/
def clearFactor (w : PTm 2) : PTm 2 :=
  let wa := inst2 w (var 0) (sndT (var 1))
  let b := sg wa
  b * monus (pw (fstT (var 1)) wa) one + monus one b

private theorem clearFactor_at (w : PTm 2) (p x a : PTm n) :
    inst2 (clearFactor w) a (pairT p x) =
      sg (inst2 w a (sndT (pairT p x))) * monus (pw (fstT (pairT p x)) (inst2 w a (sndT (pairT p x)))) one +
        monus one (sg (inst2 w a (sndT (pairT p x)))) := by
  change Syn.subst ![a, pairT p x] (clearFactor w) = _
  simp only [clearFactor, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
    subst_pw_local, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem clearFactor_at_pos (w : PTm 2) {p x a : PTm n} (hw : Γ ⊢[PRAAx] le one (inst2 w a x)) :
    Γ ⊢[PRAAx] inst2 (clearFactor w) a (pairT p x) ≐ monus (pw p (inst2 w a x)) one := by
  have hp : Γ ⊢[PRAAx] fstT (pairT p x) ≐ p := fst_pair p x
  have hx : Γ ⊢[PRAAx] sndT (pairT p x) ≐ x := snd_pair p x
  have hwa := congrInst2 w (.eqRefl a) hx
  have hb := sg_of_ne (nz_of_one_le (le_congr (.eqRefl one) hwa.eqSymm hw))
  rw [clearFactor_at]
  exact (congrAdd (congrMul hb (congrMonus (congrAp2 powF hwa hp) (.eqRefl one)))
    ((congrMonus (.eqRefl one) hb).eqTrans (monus_self one))).eqTrans
    ((add_zero _).eqTrans (one_mul _))

theorem clearFactor_at_zero (w : PTm 2) {p x a : PTm n} (hw : Γ ⊢[PRAAx] inst2 w a x ≐ zero) :
    Γ ⊢[PRAAx] inst2 (clearFactor w) a (pairT p x) ≐ one := by
  have hx : Γ ⊢[PRAAx] sndT (pairT p x) ≐ x := snd_pair p x
  have hb := sg_of_zero ((congrInst2 w (.eqRefl a) hx).eqTrans hw)
  rw [clearFactor_at]
  exact (congrAdd (mul_eq_zero_of_left hb)
    ((congrMonus (.eqRefl one) hb).eqTrans (monus_zero one))).eqTrans (zero_add one)

/-- Multiplicity factor `mult a` when `w a ≥ 1`, and `one` when `w a = 0`. -/
def multFactor (w mult : PTm 2) : PTm 2 :=
  let b := sg (inst2 w (var 0) (fstT (var 1)))
  b * inst2 mult (var 0) (sndT (var 1)) + monus one b

private theorem multFactor_at (w mult : PTm 2) (x zMlt a : PTm n) :
    inst2 (multFactor w mult) a (pairT x zMlt) =
      sg (inst2 w a (fstT (pairT x zMlt))) * inst2 mult a (sndT (pairT x zMlt)) +
        monus one (sg (inst2 w a (fstT (pairT x zMlt)))) := by
  change Syn.subst ![a, pairT x zMlt] (multFactor w mult) = _
  simp only [multFactor, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
    subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem multFactor_at_pos (w mult : PTm 2) {x zMlt a : PTm n}
    (hw : Γ ⊢[PRAAx] le one (inst2 w a x)) :
    Γ ⊢[PRAAx] inst2 (multFactor w mult) a (pairT x zMlt) ≐ inst2 mult a zMlt := by
  have hx : Γ ⊢[PRAAx] fstT (pairT x zMlt) ≐ x := fst_pair x zMlt
  have hz : Γ ⊢[PRAAx] sndT (pairT x zMlt) ≐ zMlt := snd_pair x zMlt
  have hb := sg_of_ne (nz_of_one_le (le_congr (.eqRefl one) (congrInst2 w (.eqRefl a) hx).eqSymm hw))
  rw [multFactor_at]
  exact (congrAdd (congrMul hb (congrInst2 mult (.eqRefl a) hz))
    ((congrMonus (.eqRefl one) hb).eqTrans (monus_self one))).eqTrans
    ((add_zero _).eqTrans (one_mul _))

theorem multFactor_at_zero (w mult : PTm 2) {x zMlt a : PTm n}
    (hw : Γ ⊢[PRAAx] inst2 w a x ≐ zero) :
    Γ ⊢[PRAAx] inst2 (multFactor w mult) a (pairT x zMlt) ≐ one := by
  have hx : Γ ⊢[PRAAx] fstT (pairT x zMlt) ≐ x := fst_pair x zMlt
  have hb := sg_of_zero ((congrInst2 w (.eqRefl a) hx).eqTrans hw)
  rw [multFactor_at]
  exact (congrAdd (mul_eq_zero_of_left hb)
    ((congrMonus (.eqRefl one) hb).eqTrans (monus_zero one))).eqTrans (zero_add one)

/-! ## Section 1 — Filtered signed-sum bijection and conjugation transport (3 theorems) -/

/-- 1. Filtered signed sums are preserved along mutual `retractsVia` bijections. -/
theorem filtered_signed_sum_eq {K L F G : PTm 2} {f g : ZB}
    {N M x y u v xf xg : PTm n}
    (h1 : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (h2 : Γ ⊢[PRAAx] retractsVia L K G F M N y x v u)
    (hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
      ZT.eq (f.val (var 0) (Syn.shift xf))
            (g.val (inst2 F (var 0) (Syn.shift u)) (Syn.shift xg)))) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (sgB K) f).sum N (pairT x xf))
      ((indScaleZB (sgB L) g).sum M (pairT y xg)) := by
  have hrank : Γ ⊢[PRAAx] rank K N x ≐ rank L M y := rank_eq_via h1 h2
  let fSel (part : PTm 2) : PTm 2 :=
    inst2 part (sel K (var 0) (fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))
  let gSel (part : PTm 2) : PTm 2 :=
    inst2 part (sel L (var 0) (fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))
  let fSelD := pairT N (pairT x xf)
  let gSelD := pairT M (pairT y xg)
  have hfSel_at {m : ℕ} {Δ : List (Fm PTm m)} (part : PTm 2) (i N' x' xf' : PTm m) :
      Δ ⊢[PRAAx] inst2 (fSel part) i (pairT N' (pairT x' xf')) ≐ inst2 part (sel K i N' x') xf' := by
    let d := pairT N' (pairT x' xf')
    have hs : inst2 (fSel part) i d =
        inst2 part (sel K i (fstT d) (fstT (sndT d))) (sndT (sndT d)) := by
      change Syn.subst ![i, d] (inst2 part _ _) = _
      rw [subst_inst2]
      simp only [subst_sel_local, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    have hN : Δ ⊢[PRAAx] fstT d ≐ N' := fst_pair _ _
    have hx : Δ ⊢[PRAAx] fstT (sndT d) ≐ x' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x' xf')
    have hxf : Δ ⊢[PRAAx] sndT (sndT d) ≐ xf' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x' xf')
    exact congrInst2 part (by ipra_rw [hN, hx] using [subst_sel_local]) hxf
  have hgSel_at {m : ℕ} {Δ : List (Fm PTm m)} (part : PTm 2) (j M' y' xg' : PTm m) :
      Δ ⊢[PRAAx] inst2 (gSel part) j (pairT M' (pairT y' xg')) ≐ inst2 part (sel L j M' y') xg' := by
    let d := pairT M' (pairT y' xg')
    have hs : inst2 (gSel part) j d =
        inst2 part (sel L j (fstT d) (fstT (sndT d))) (sndT (sndT d)) := by
      change Syn.subst ![j, d] (inst2 part _ _) = _
      rw [subst_inst2]
      simp only [subst_sel_local, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    have hM : Δ ⊢[PRAAx] fstT d ≐ M' := fst_pair _ _
    have hy : Δ ⊢[PRAAx] fstT (sndT d) ≐ y' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair y' xg')
    have hxg : Δ ⊢[PRAAx] sndT (sndT d) ≐ xg' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair y' xg')
    exact congrInst2 part (by ipra_rw [hM, hy] using [subst_sel_local]) hxg
  let fZB : ZB := ⟨fSel f.pos, fSel f.neg⟩
  let gZB : ZB := ⟨gSel g.pos, gSel g.neg⟩
  have hsum_f : Γ ⊢[PRAAx] ZT.eq
      (fZB.sum (rank K N x) fSelD)
      ((indScaleZB (sgB K) f).sum N (pairT x xf)) := by
    have hpart (part : PTm 2) :
        Γ ⊢[PRAAx] ap2 (sumF (fSel part)) (rank K N x) fSelD ≐
          ap2 (sumF (inst2 (sgB K) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1)))) N (pairT x xf) := by
      have hrs := rank_sum (Γ := Γ) K (fSel part) part N x fSelD xf (by
        ipra_enter [hi, hok] using [subst_inst2, subst_rank_local, subst_lt, subst_pairT]
        have h := (hfSel_at part (rank K (var 0) (Syn.shift x)) (Syn.shift N) (Syn.shift x) (Syn.shift xf)).eqTrans
          (congrInst2 part (sel_rank K hi hok) (.eqRefl _))
        simpa only [fSelD, shift_eq_subst, subst_pairT] using h)
      refine hrs.eqTrans ?_
      unfold LeanProofs.IPRA.Foundations.NaturalGram.dot
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [_hi] using [subst_inst2, subst_pairT, PTm.subst_mul, subst_sg_local]
      have ht := LeanProofs.IPRA.Foundations.NaturalGram.terms_at (Γ := lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) part (sgB K) (var 0) (Syn.shift xf) (Syn.shift x)
      have hs : inst2 (inst2 (sgB K) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1))) (var 0) (pairT (Syn.shift x) (Syn.shift xf)) =
          inst2 (sgB K) (var 0) (fstT (pairT (Syn.shift x) (Syn.shift xf))) *
            inst2 part (var 0) (sndT (pairT (Syn.shift x) (Syn.shift xf))) := by
        change Syn.subst ![var 0, pairT (Syn.shift x) (Syn.shift xf)] _ = _
        rw [PTm.subst_mul, subst_inst2, subst_inst2]
        simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      change _ ⊢[PRAAx] _ ≐ inst2 (inst2 (sgB K) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1))) (var 0) (pairT (Syn.shift x) (Syn.shift xf))
      rw [hs]
      exact ht.eqTrans ((mul_comm _ _).eqTrans
        (congrMul (congrInst2 (sgB K) (.eqRefl _) (fst_pair _ _).eqSymm)
          (congrInst2 part (.eqRefl _) (snd_pair _ _).eqSymm)))
    apply ZT.derive
    simp only [ZB.toZ_sum, fZB, indScaleZB]
    rw [natEq (hpart f.pos), natEq (hpart f.neg)]
  have hsum_g : Γ ⊢[PRAAx] ZT.eq
      (gZB.sum (rank L M y) gSelD)
      ((indScaleZB (sgB L) g).sum M (pairT y xg)) := by
    have hpart (part : PTm 2) :
        Γ ⊢[PRAAx] ap2 (sumF (gSel part)) (rank L M y) gSelD ≐
          ap2 (sumF (inst2 (sgB L) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1)))) M (pairT y xg) := by
      have hrs := rank_sum (Γ := Γ) L (gSel part) part M y gSelD xg (by
        ipra_enter [hi, hok] using [subst_inst2, subst_rank_local, subst_lt, subst_pairT]
        have h := (hgSel_at part (rank L (var 0) (Syn.shift y)) (Syn.shift M) (Syn.shift y) (Syn.shift xg)).eqTrans
          (congrInst2 part (sel_rank L hi hok) (.eqRefl _))
        simpa only [gSelD, shift_eq_subst, subst_pairT] using h)
      refine hrs.eqTrans ?_
      unfold LeanProofs.IPRA.Foundations.NaturalGram.dot
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [_hi] using [subst_inst2, subst_pairT, PTm.subst_mul, subst_sg_local]
      have ht := LeanProofs.IPRA.Foundations.NaturalGram.terms_at (Γ := lt (var 0) (Syn.shift M) :: List.map Fm.shift Γ) part (sgB L) (var 0) (Syn.shift xg) (Syn.shift y)
      have hs : inst2 (inst2 (sgB L) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1))) (var 0) (pairT (Syn.shift y) (Syn.shift xg)) =
          inst2 (sgB L) (var 0) (fstT (pairT (Syn.shift y) (Syn.shift xg))) *
            inst2 part (var 0) (sndT (pairT (Syn.shift y) (Syn.shift xg))) := by
        change Syn.subst ![var 0, pairT (Syn.shift y) (Syn.shift xg)] _ = _
        rw [PTm.subst_mul, subst_inst2, subst_inst2]
        simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      change _ ⊢[PRAAx] _ ≐ inst2 (inst2 (sgB L) (var 0) (fstT (var 1)) * inst2 part (var 0) (sndT (var 1))) (var 0) (pairT (Syn.shift y) (Syn.shift xg))
      rw [hs]
      exact ht.eqTrans ((mul_comm _ _).eqTrans
        (congrMul (congrInst2 (sgB L) (.eqRefl _) (fst_pair _ _).eqSymm)
          (congrInst2 part (.eqRefl _) (snd_pair _ _).eqSymm)))
    apply ZT.derive
    simp only [ZB.toZ_sum, gZB, indScaleZB]
    rw [natEq (hpart g.pos), natEq (hpart g.neg)]
  -- Mutual inverse maps on `[0, rank K N x)`.
  let φ : PTm 2 :=
    let p := var 1
    let N' := fstT (fstT p); let x' := sndT (fstT p)
    let y' := fstT (sndT p); let u' := sndT (sndT p)
    rank L (inst2 F (sel K (var 0) N' x') u') y'
  let ψ : PTm 2 :=
    let p := var 1
    let M' := fstT (fstT p); let y' := sndT (fstT p)
    let x' := fstT (sndT p); let v' := sndT (sndT p)
    rank K (inst2 G (sel L (var 0) M' y') v') x'
  let φD := pairT (pairT N x) (pairT y u)
  let ψD := pairT (pairT M y) (pairT x v)
  have hφ_at {m : ℕ} {Δ : List (Fm PTm m)} (i N' x' y' u' : PTm m) :
      Δ ⊢[PRAAx] inst2 φ i (pairT (pairT N' x') (pairT y' u')) ≐ rank L (inst2 F (sel K i N' x') u') y' := by
    let d := pairT (pairT N' x') (pairT y' u')
    have hN : Δ ⊢[PRAAx] fstT (fstT d) ≐ N' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair N' x')
    have hx : Δ ⊢[PRAAx] sndT (fstT d) ≐ x' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair N' x')
    have hy : Δ ⊢[PRAAx] fstT (sndT d) ≐ y' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair y' u')
    have hu : Δ ⊢[PRAAx] sndT (sndT d) ≐ u' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair y' u')
    have hs : inst2 φ i d = rank L (inst2 F (sel K i (fstT (fstT d)) (sndT (fstT d))) (sndT (sndT d))) (fstT (sndT d)) := by
      change Syn.subst ![i, d] φ = _
      simp only [φ, subst_rank_local, subst_inst2, subst_sel_local, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    ipra_rw [hN, hx, hy, hu] using [subst_rank_local, subst_inst2, subst_sel_local]
  have hψ_at {m : ℕ} {Δ : List (Fm PTm m)} (j M' y' x' v' : PTm m) :
      Δ ⊢[PRAAx] inst2 ψ j (pairT (pairT M' y') (pairT x' v')) ≐ rank K (inst2 G (sel L j M' y') v') x' := by
    let d := pairT (pairT M' y') (pairT x' v')
    have hM : Δ ⊢[PRAAx] fstT (fstT d) ≐ M' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair M' y')
    have hy : Δ ⊢[PRAAx] sndT (fstT d) ≐ y' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair M' y')
    have hx : Δ ⊢[PRAAx] fstT (sndT d) ≐ x' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x' v')
    have hv : Δ ⊢[PRAAx] sndT (sndT d) ≐ v' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x' v')
    have hs : inst2 ψ j d = rank K (inst2 G (sel L j (fstT (fstT d)) (sndT (fstT d))) (sndT (sndT d))) (fstT (sndT d)) := by
      change Syn.subst ![j, d] ψ = _
      simp only [ψ, subst_rank_local, subst_inst2, subst_sel_local, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    ipra_rw [hM, hy, hx, hv] using [subst_rank_local, subst_inst2, subst_sel_local]
  let φW : PTm 2 := inst2 φ (var 0) (fstT (var 1))
  let ψW : PTm 2 := inst2 ψ (var 0) (sndT (var 1))
  have hφW_at {m : ℕ} {Δ : List (Fm PTm m)} (i N' x' y' u' M' v' : PTm m) :
      Δ ⊢[PRAAx] inst2 φW i (pairT (pairT (pairT N' x') (pairT y' u')) (pairT (pairT M' y') (pairT x' v'))) ≐
        rank L (inst2 F (sel K i N' x') u') y' := by
    let a := pairT (pairT N' x') (pairT y' u')
    let b := pairT (pairT M' y') (pairT x' v')
    have hs : inst2 φW i (pairT a b) = inst2 φ i (fstT (pairT a b)) := by
      change Syn.subst ![i, pairT a b] (inst2 φ (var 0) (fstT (var 1))) = _
      rw [subst_inst2]; simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    exact (congrInst2 φ (.eqRefl i) (fst_pair a b)).eqTrans (hφ_at i N' x' y' u')
  have hψW_at {m : ℕ} {Δ : List (Fm PTm m)} (j N' x' y' u' M' v' : PTm m) :
      Δ ⊢[PRAAx] inst2 ψW j (pairT (pairT (pairT N' x') (pairT y' u')) (pairT (pairT M' y') (pairT x' v'))) ≐
        rank K (inst2 G (sel L j M' y') v') x' := by
    let a := pairT (pairT N' x') (pairT y' u')
    let b := pairT (pairT M' y') (pairT x' v')
    have hs : inst2 ψW j (pairT a b) = inst2 ψ j (sndT (pairT a b)) := by
      change Syn.subst ![j, pairT a b] (inst2 ψ (var 0) (sndT (var 1))) = _
      rw [subst_inst2]; simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    exact (congrInst2 ψ (.eqRefl j) (snd_pair a b)).eqTrans (hψ_at j M' y' x' v')
  have hemb : Γ ⊢[PRAAx] embeds φW ψW (rank K N x) (rank K N x) (pairT φD ψD) := by
    unfold embeds
    dsimp only [φD, ψD]
    ipra_enter [hi] with [h1, h2, hrank] using [subst_embeds, subst_rank_local, subst_pairT,
      subst_retractsVia, subst_inst2]
    let N' := Syn.shift N; let x' := Syn.shift x; let y' := Syn.shift y; let u' := Syn.shift u
    let M' := Syn.shift M; let v' := Syn.shift v
    let Δ := lt (var 0) (rank K N' x') :: List.map Fm.shift Γ
    have hs := sel_spec K hi
    have hr := retractsVia_at h1 hs.andE₁ hs.andE₂.andE₁
    have hlt_L := rank_lt_size L hr.andE₁ hr.andE₂.andE₁
    have hlt_K := lt_congr (.eqRefl _) hrank.eqSymm hlt_L
    have hφe := hφW_at (Δ := Δ) (var 0) N' x' y' u' M' v'
    have hsel_eq := sel_rank L hr.andE₁ hr.andE₂.andE₁
    have hψe : Δ ⊢[PRAAx] inst2 ψW (rank L (inst2 F (sel K (var 0) N' x') u') y')
        (pairT (pairT (pairT N' x') (pairT y' u')) (pairT (pairT M' y') (pairT x' v'))) ≐ var 0 := by
      refine (hψW_at (Δ := Δ) _ N' x' y' u' M' v').eqTrans ?_
      refine (congrAp2 (sumF (sgB K)) (congrInst2 G hsel_eq (.eqRefl _)) (.eqRefl _)).eqTrans ?_
      exact (congrAp2 (sumF (sgB K)) hr.andE₂.andE₂ (.eqRefl _)).eqTrans hs.andE₂.andE₂
    exact .andI (lt_congr hφe.eqSymm (.eqRefl _) hlt_K)
      ((congrInst2 ψW hφe (.eqRefl _)).eqTrans hψe)
  have hmid : Γ ⊢[PRAAx] ZT.eq (fZB.sum (rank K N x) fSelD) (gZB.sum (rank L M y) gSelD) := by
    have hre := LeanProofs.IPRA.Combinatorics.FiniteRetraction.signed_sum
      (f := fZB) (g := gZB) (p := φW) (q := ψW) (N := rank K N x)
      (x := fSelD) (y := gSelD) (z := pairT φD ψD) hemb ?_
    · apply ZT.derive
      rw [ZT.toZ_eq hre]
      simp only [ZB.toZ_sum]
      rw [natEq (congrAp2 (sumF gZB.pos) hrank (.eqRefl _)),
          natEq (congrAp2 (sumF gZB.neg) hrank (.eqRefl _))]
    · dsimp only [fSelD, gSelD, φD, ψD]
      ipra_enter [hi] with [h1, hval] using [subst_lt, subst_rank_local, ZT.subst_eq, ZB.subst_val, subst_inst2, subst_pairT]
      let N' := Syn.shift N; let x' := Syn.shift x; let y' := Syn.shift y; let u' := Syn.shift u
      let M' := Syn.shift M; let v' := Syn.shift v; let xf' := Syn.shift xf; let xg' := Syn.shift xg
      let Δ := lt (var 0) (rank K N' x') :: List.map Fm.shift Γ
      have hs := sel_spec K hi
      have hr := retractsVia_at h1 hs.andE₁ hs.andE₂.andE₁
      have hφe := hφW_at (Δ := Δ) (var 0) N' x' y' u' M' v'
      have hsel_eq : Δ ⊢[PRAAx]
          sel L (rank L (inst2 F (sel K (var 0) N' x') u') y') M' y' ≐
            inst2 F (sel K (var 0) N' x') u' :=
        sel_rank L hr.andE₁ hr.andE₂.andE₁
      have hpt : Δ ⊢[PRAAx] ZT.eq (f.val (sel K (var 0) N' x') xf')
          (g.val (inst2 F (sel K (var 0) N' x') u') xg') := by
        have hv0 := Prf.allE (sel K (var 0) N' x') hval
        simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
          ZT.subst_eq, ZB.subst_val, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          subst_inst_up_shift] at hv0
        exact (hv0.impE hs.andE₁).impE hs.andE₂.andE₁
      have hfpos := hfSel_at (Δ := Δ) f.pos (var 0) N' x' xf'
      have hfneg := hfSel_at (Δ := Δ) f.neg (var 0) N' x' xf'
      have hgpos := hgSel_at (Δ := Δ) g.pos (rank L (inst2 F (sel K (var 0) N' x') u') y') M' y' xg'
      have hgneg := hgSel_at (Δ := Δ) g.neg (rank L (inst2 F (sel K (var 0) N' x') u') y') M' y' xg'
      apply ZT.derive
      simp only [ZB.toZ_val, fZB, gZB]
      change Groth.ι (Q.mk Δ (inst2 (fSel f.pos) (var 0) (pairT N' (pairT x' xf')))) -
          Groth.ι (Q.mk Δ (inst2 (fSel f.neg) (var 0) (pairT N' (pairT x' xf')))) =
        Groth.ι (Q.mk Δ (inst2 (gSel g.pos) (inst2 φW (var 0) (pairT (pairT (pairT N' x') (pairT y' u')) (pairT (pairT M' y') (pairT x' v')))) (pairT M' (pairT y' xg')))) -
          Groth.ι (Q.mk Δ (inst2 (gSel g.neg) (inst2 φW (var 0) (pairT (pairT (pairT N' x') (pairT y' u')) (pairT (pairT M' y') (pairT x' v')))) (pairT M' (pairT y' xg'))))
      rw [natEq hfpos, natEq hfneg,
          natEq (congrInst2 (gSel g.pos) hφe (.eqRefl _)),
          natEq (congrInst2 (gSel g.neg) hφe (.eqRefl _)),
          natEq hgpos, natEq hgneg,
          natEq (congrInst2 g.pos hsel_eq (.eqRefl _)),
          natEq (congrInst2 g.neg hsel_eq (.eqRefl _))]
      simpa only [ZB.toZ_val] using ZT.toZ_eq hpt
  exact zt_eq_trans (zt_eq_symm hsum_f) (zt_eq_trans hmid hsum_g)

/-- 2. Conjugation transport of filtered signed sums on `size p N N`. -/
theorem conj_signed_sum_eq (K : PTm 2) (f : ZB) {p N P L zK zf : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (sgB (conjInd K)) f).sum (size p N N) (pairT (pairT (conjIndData p N P L) zK) zf))
      ((indScaleZB (sgB K) (conjFuncZB f)).sum (size p N N) (pairT zK (pairT (conjIndData p N P L) zf))) := by
  have h1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp
  let F : PTm 2 :=
    let cd := var 1
    conjugate (fstT (fstT cd)) (sndT (fstT cd)) (sndT (sndT cd)) (fstT (sndT cd)) (var 0)
  let G : PTm 2 :=
    let cd := var 1
    conjugate (fstT (fstT cd)) (sndT (fstT cd)) (fstT (sndT cd)) (sndT (sndT cd)) (var 0)
  let cd := conjIndData p N P L
  have hF_at {Δ : List (Fm PTm (n + 1))} {p' N' P' L' A : PTm (n + 1)} :
      Δ ⊢[PRAAx] inst2 F A (conjIndData p' N' P' L') ≐ conjugate p' N' L' P' A := by
    have hp' : Δ ⊢[PRAAx] fstT (fstT (conjIndData p' N' P' L')) ≐ p' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p' N')
    have hN' : Δ ⊢[PRAAx] sndT (fstT (conjIndData p' N' P' L')) ≐ N' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p' N')
    have hP' : Δ ⊢[PRAAx] fstT (sndT (conjIndData p' N' P' L')) ≐ P' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair P' L')
    have hL' : Δ ⊢[PRAAx] sndT (sndT (conjIndData p' N' P' L')) ≐ L' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair P' L')
    have hs : inst2 F A (conjIndData p' N' P' L') =
        conjugate (fstT (fstT (conjIndData p' N' P' L'))) (sndT (fstT (conjIndData p' N' P' L')))
          (sndT (sndT (conjIndData p' N' P' L'))) (fstT (sndT (conjIndData p' N' P' L'))) A := by
      change Syn.subst ![A, conjIndData p' N' P' L'] F = _
      simp only [F, subst_conjugate, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]; ipra_rw [hp', hN', hP', hL'] using [subst_conjugate]
  have hG_at {Δ : List (Fm PTm (n + 1))} {p' N' P' L' B : PTm (n + 1)} :
      Δ ⊢[PRAAx] inst2 G B (conjIndData p' N' P' L') ≐ conjugate p' N' P' L' B := by
    have hp' : Δ ⊢[PRAAx] fstT (fstT (conjIndData p' N' P' L')) ≐ p' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p' N')
    have hN' : Δ ⊢[PRAAx] sndT (fstT (conjIndData p' N' P' L')) ≐ N' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p' N')
    have hP' : Δ ⊢[PRAAx] fstT (sndT (conjIndData p' N' P' L')) ≐ P' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair P' L')
    have hL' : Δ ⊢[PRAAx] sndT (sndT (conjIndData p' N' P' L')) ≐ L' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair P' L')
    have hs : inst2 G B (conjIndData p' N' P' L') =
        conjugate (fstT (fstT (conjIndData p' N' P' L'))) (sndT (fstT (conjIndData p' N' P' L')))
          (fstT (sndT (conjIndData p' N' P' L'))) (sndT (sndT (conjIndData p' N' P' L'))) B := by
      change Syn.subst ![B, conjIndData p' N' P' L'] G = _
      simp only [G, subst_conjugate, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]; ipra_rw [hp', hN', hP', hL'] using [subst_conjugate]
  have hr1 : Γ ⊢[PRAAx] retractsVia (conjInd K) K F G
      (size p N N) (size p N N) (pairT (conjIndData p N P L) zK) zK
      (conjIndData p N P L) (conjIndData p N P L) := by
    unfold retractsVia
    ipra_enter [hA, hok] with [hp, h1, hbc] using [subst_lt, subst_size, subst_conjIndData, subst_inst2,
      subst_basisChange, subst_le, subst_one_local]
    let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
    let zK' := Syn.shift zK; let cd' := conjIndData p' N' P' L'
    let Δ := neg (inst2 (conjInd K) (var 0) (pairT cd' zK') ≐ zero) ::
      lt (var 0) (size p' N' N') :: List.map Fm.shift Γ
    have hconj_lt := mul_lt N' N' N' (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul p' N' N' N' L' (var 0)) P' h1
    have hck := conjInd_at (Γ := Δ) K p' N' P' L' zK' (var 0)
    have hF' := hF_at (Δ := Δ) (p' := p') (N' := N') (P' := P') (L' := L') (A := var 0)
    have hG' := hG_at (Δ := Δ) (p' := p') (N' := N') (P' := P') (L' := L') (B := conjugate p' N' L' P' (var 0))
    have hinv := conjugate_inverse hp (basisChange_reverse hp hbc) hA
    exact .andI (lt_congr hF'.eqSymm (.eqRefl _) hconj_lt)
      (.andI (.impI (hok.wk.impE ((hck.wk.eqTrans (congrInst2 K hF'.wk.eqSymm (.eqRefl zK'))).eqTrans Prf.hyp0)))
        ((congrInst2 G hF' (.eqRefl _)).eqTrans (hG'.eqTrans hinv)))
  have hr2 : Γ ⊢[PRAAx] retractsVia K (conjInd K) G F
      (size p N N) (size p N N) zK (pairT (conjIndData p N P L) zK)
      (conjIndData p N P L) (conjIndData p N P L) := by
    unfold retractsVia
    ipra_enter [hB, hok] with [hp, h1, hbc] using [subst_lt, subst_size, subst_conjIndData, subst_inst2,
      subst_basisChange, subst_le, subst_one_local]
    let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
    let zK' := Syn.shift zK; let cd' := conjIndData p' N' P' L'
    let Δ := neg (inst2 K (var 0) zK' ≐ zero) ::
      lt (var 0) (size p' N' N') :: List.map Fm.shift Γ
    have hconj_lt := mul_lt N' N' N' (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul p' N' N' N' P' (var 0)) L' h1
    have hinv' := conjugate_inverse hp hbc.andE₂.andE₂ hB
    let B' := conjugate p' N' P' L' (var 0)
    have hck := conjInd_at (Γ := Δ) K p' N' P' L' zK' B'
    have hG' := hG_at (Δ := Δ) (p' := p') (N' := N') (P' := P') (L' := L') (B := var 0)
    have hF' := hF_at (Δ := Δ) (p' := p') (N' := N') (P' := P') (L' := L') (A := B')
    exact .andI (lt_congr hG'.eqSymm (.eqRefl _) hconj_lt)
      (.andI (.impI (hok.wk.impE
          ((congrInst2 K hinv'.wk (.eqRefl _)).eqSymm.eqTrans
            (hck.wk.eqSymm.eqTrans ((congrInst2 (conjInd K) hG'.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0)))))
        ((congrInst2 F hG' (.eqRefl _)).eqTrans (hF'.eqTrans hinv')))
  refine filtered_signed_sum_eq hr1 hr2 ?_
  ipra_enter [hA, _hok] with [hp, hbc] using [subst_lt, subst_size, subst_conjIndData, subst_inst2,
    subst_basisChange, subst_le, ZT.subst_eq, ZB.subst_val]
  have hinv := conjugate_inverse hp (basisChange_reverse hp hbc) hA
  let Δ := neg (inst2 (conjInd K) (var 0) (pairT (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)) (Syn.shift zK)) ≐ zero) ::
    lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
  have hcv := conjFuncZB_val (Γ := Δ) f (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
    (Syn.shift zf) (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P) (var 0))
  have hinv' : Δ ⊢[PRAAx] conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
      (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P) (var 0)) ≐ var 0 := hinv
  have hcv' : Δ ⊢[PRAAx] ZT.eq
      ((conjFuncZB f).val (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P) (var 0))
        (pairT (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)) (Syn.shift zf)))
      (f.val (var 0) (Syn.shift zf)) :=
    zt_eq_trans hcv (ZT.derive (by
      simp only [ZB.toZ_val]
      rw [natEq (congrInst2 f.pos hinv' (.eqRefl (Syn.shift zf))),
          natEq (congrInst2 f.neg hinv' (.eqRefl (Syn.shift zf)))]))
  have hfeq := hF_at (Δ := Δ) (p' := Syn.shift p) (N' := Syn.shift N) (P' := Syn.shift P) (L' := Syn.shift L) (A := var 0)
  apply ZT.derive
  change ZT.toZ Δ (f.val (var 0) (Syn.shift zf)) =
    ZT.toZ Δ ((conjFuncZB f).val (inst2 F (var 0) (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)))
      (pairT (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)) (Syn.shift zf)))
  rw [← ZT.toZ_eq hcv']
  simp only [ZB.toZ_val]
  rw [natEq (congrInst2 (conjFuncZB f).pos hfeq (.eqRefl _)),
      natEq (congrInst2 (conjFuncZB f).neg hfeq (.eqRefl _))]

/-- 3. Transport of a signed sum over `twoFlagJointStabInd F G` to `maskedBlockUpperGLInd`
via conjugation by `P = twoFlagBasis F G` and `L = twoFlagBasisInv F G`. -/
theorem twoFlag_jointStab_signed_sum_to_mbu {F G : PTm 2} (f : ZB)
    {p N r s zF zG zf : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) f).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) zf))
      ((indScaleZB (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) (conjFuncZB f)).sum
        (size p (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA))
                (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA)))
        (pairT (mbuData p (r * s) (pairT s zA) s) (pairT (conjIndData p N P L) zf))) := by
  intro A_tbl zA P L
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hsz : Γ ⊢[PRAAx] size p (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA))
      (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA)) ≐ size p N N := by
    ipra_rw [hsumN] using [subst_size]
  have hcj := conj_signed_sum_eq (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) f
    (zK := mbuData p (r * s) (pairT s zA) s) (zf := zf) hp.andE₁ hbc
  have hleft : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) f).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) zf))
      ((indScaleZB (sgB (conjInd (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask))) f).sum
        (size p N N) (pairT (pairT (conjIndData p N P L) (mbuData p (r * s) (pairT s zA) s)) zf)) := by
    refine zt_eq_congr_indScale_sum ?_
    ipra_enter [hA] with [hp, hF, hG, hs1] using [subst_lt, subst_size, subst_twoFlagJointStabData,
      subst_conjIndData, subst_mbuData, subst_twoFlagData, subst_twoFlagBasis, subst_twoFlagBasisInv,
      subst_prime_local, subst_isFlag, subst_le, subst_one_local, ZT.subst_eq, ZT.subst_mul,
      ZT.subst_ofNat, ZB.subst_val, subst_inst2, subst_pairT, subst_sg_local]
    let Δ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
    have hsumN' : Δ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
        (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG))) ≐ Syn.shift N := by
      exact (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl _)).eqTrans (twoFlagBasis_spec hp hF hG).andE₁
    have hbc' : Δ ⊢[PRAAx] basisChange (Syn.shift p) (Syn.shift N)
        (twoFlagBasis F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG))
        (twoFlagBasisInv F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG)) :=
      (twoFlagBasis_spec hp hF hG).andE₂.andE₁
    have h1' := le_trans Common.one_le_two hp.andE₁
    let P' := twoFlagBasis F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG)
    let L' := twoFlagBasisInv F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG)
    let B' := conjugate (Syn.shift p) (Syn.shift N) L' P' (var 0)
    have hB_lt : Δ ⊢[PRAAx] lt B' (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) := by
      unfold B' conjugate; exact mul_lt _ _ _ _ _ h1'
    have hft_eq : Δ ⊢[PRAAx]
        frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0) ≐
        frameTest (Syn.shift p) (compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
          (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG))))
          (compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
          (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))) B' := by
      have hsz_ft : Δ ⊢[PRAAx]
          frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B' ≐
          frameTest (Syn.shift p) (compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
            (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG))))
            (compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
            (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))) B' := by
        ipra_rw [hsumN'] using [subst_frameTest]
      have hft_ab : Δ ⊢[PRAAx]
          frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0) ≐
          frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B' := by
        refine .orE (frameTest_cases (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0)) ?_ ?_
        · let ψ0 := frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0) ≐ zero
          let ψ1 := frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B' ≐ one
          refine .orE (frameTest_cases (Syn.shift p) (Syn.shift N) (Syn.shift N) B')
            (Prf.hyp1.eqTrans Prf.hyp0.eqSymm) ?_
          have hA_gl := (isGL_conjugate_iff
            ((hp.andE₁.wk (ψ := ψ0)).wk (ψ := ψ1))
            ((hbc'.wk (ψ := ψ0)).wk (ψ := ψ1))
            ((hA.wk (ψ := ψ0)).wk (ψ := ψ1))).mp
            (.andI ((hB_lt.wk (ψ := ψ0)).wk (ψ := ψ1)) Prf.hyp0)
          exact .botE _ (one_ne_zero _ (hA_gl.andE₂.eqSymm.eqTrans Prf.hyp1))
        · let ψ1 := frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0) ≐ one
          have hB_gl := (isGL_conjugate_iff
            (hp.andE₁.wk (ψ := ψ1))
            (hbc'.wk (ψ := ψ1))
            (hA.wk (ψ := ψ1))).mpr
            (.andI (hA.wk (ψ := ψ1)) Prf.hyp0)
          exact Prf.hyp0.eqTrans hB_gl.andE₂.eqSymm
      exact hft_ab.eqTrans hsz_ft
    have hm_at : Δ ⊢[PRAAx]
        inst2 (conjInd (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask)) (var 0)
          (pairT (conjIndData (Syn.shift p) (Syn.shift N) P' L')
            (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s)
              (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
              (Syn.shift s))) ≐
        inst2 (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) B'
          (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s)
            (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
            (Syn.shift s)) := by
      exact conjInd_at (Γ := Δ) (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask)
        (Syn.shift p) (Syn.shift N) P' L'
        (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s)
          (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
          (Syn.shift s)) (var 0)
    have hm_gl := maskedBlockUpperGLInd_at' (Γ := Δ) (lexCellWidth A_tbl) lexDomMask
      (Syn.shift p) (Syn.shift r * Syn.shift s)
      (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
      (Syn.shift s) B'
    have ht_at : Δ ⊢[PRAAx]
        inst2 (twoFlagJointStabInd F G) (var 0)
          (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG)) ≐
        frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) (var 0) *
          inst2 (maskedBlockUpperInd (lexCellWidth A_tbl) lexDomMask) B'
            (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s)
              (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
              (Syn.shift s)) := by
      exact twoFlagJointStabInd_at (Γ := Δ) F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) (var 0)
    have hraw_eq := ht_at.eqTrans ((congrMul hft_eq (.eqRefl _)).eqTrans (hm_gl.eqSymm.eqTrans hm_at.eqSymm))
    have hbool_rhs :=
      Prf.orE (maskedBlockUpperGLInd_cases (lexCellWidth A_tbl) lexDomMask
        (Syn.shift p) (Syn.shift r * Syn.shift s)
        (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
        (Syn.shift s) B')
        (.orI₁ (hm_at.wk.eqTrans Prf.hyp0)) (.orI₂ (hm_at.wk.eqTrans Prf.hyp0))
    have hind_eq := hraw_eq.eqTrans (sg_of_bool_eq hbool_rhs).eqSymm
    apply ZT.derive
    change ZT.toZ Δ (ZT.ofNat (inst2 (twoFlagJointStabInd F G) (var 0)
        (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG))) *
        f.val (var 0) (Syn.shift zf)) =
      ZT.toZ Δ (ZT.ofNat (inst2 (sgB (conjInd (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask))) (var 0)
        (pairT (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L))
          (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s) (pairT (Syn.shift s) (Syn.shift zA)) (Syn.shift s)))) *
        f.val (var 0) (Syn.shift zf))
    rw [show Syn.shift P = P' from by simp only [P, P', shift_eq_subst, subst_twoFlagBasis],
        show Syn.shift L = L' from by simp only [L, L', shift_eq_subst, subst_twoFlagBasisInv],
        show Syn.shift zA = twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG) from by
          simp only [zA, shift_eq_subst, subst_twoFlagData],
        ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, inst2_sgB, natEq hind_eq]
  have hright : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (sgB (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask)) (conjFuncZB f)).sum
        (size p N N) (pairT (mbuData p (r * s) (pairT s zA) s) (pairT (conjIndData p N P L) zf)))
      ((indScaleZB (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) (conjFuncZB f)).sum
        (size p (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA))
                (compSum (lexCellWidth A_tbl) (r * s) (pairT s zA)))
        (pairT (mbuData p (r * s) (pairT s zA) s) (pairT (conjIndData p N P L) zf))) := by
    apply ZT.derive
    have hpt : ZT.toZ Γ
        ((indScaleZB (sgB (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask)) (conjFuncZB f)).sum
          (size p N N) (pairT (mbuData p (r * s) (pairT s zA) s) (pairT (conjIndData p N P L) zf))) =
        ZT.toZ Γ
        ((indScaleZB (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) (conjFuncZB f)).sum
          (size p N N) (pairT (mbuData p (r * s) (pairT s zA) s) (pairT (conjIndData p N P L) zf))) := by
      refine ZB.toZ_sum_congr _ _ _ _ _ ?_
      ipra_enter [_hB] using [ZT.subst_eq, ZB.subst_val, subst_inst2, subst_sg_local,
        subst_mbuData, subst_twoFlagData]
      let Δ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
      have hsg := sg_of_bool_eq (maskedBlockUpperGLInd_cases (Γ := Δ) (lexCellWidth A_tbl) lexDomMask
        (Syn.shift p) (Syn.shift r * Syn.shift s) (pairT (Syn.shift s) (Syn.shift zA)) (Syn.shift s) (var 0))
      exact zt_eq_trans (indScaleZB_val' _ _ _ _ _)
        (zt_eq_trans (zt_mul_congr (ZT.derive (by
          simp only [ZT.toZ_ofNat, inst2_sgB]
          change Groth.ι (Q.mk Δ (sg (inst2 (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) (var 0)
            (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s) (pairT (Syn.shift s) (Syn.shift zA)) (Syn.shift s))))) =
            Groth.ι (Q.mk Δ (inst2 (maskedBlockUpperGLInd (lexCellWidth A_tbl) lexDomMask) (var 0)
            (mbuData (Syn.shift p) (Syn.shift r * Syn.shift s) (pairT (Syn.shift s) (Syn.shift zA)) (Syn.shift s))))
          exact natEq hsg)) zt_eq_refl)
          (zt_eq_symm (indScaleZB_val' _ _ _ _ _)))
    rw [hpt]
    simp only [ZB.toZ_sum]
    rw [natEq (congrAp2 _ hsz.eqSymm (.eqRefl _)), natEq (congrAp2 _ hsz.eqSymm (.eqRefl _))]
  exact zt_eq_trans hleft (zt_eq_trans hcj hright)

/-! ## Section 2 — `PackedRectangle` `GL_N(𝔽_p)` primary `L²`-norm bridge (3 theorems) -/

/-- 4. Exact order match between `ColumnPrimaryNorm`'s `survivors p N one` and `glOrder p N`. -/
theorem survivors_eq_glOrder {p N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N one ≐ glOrder p N := by
  have h1 := survivors_product hp hN
  have h2 : Γ ⊢[PRAAx] ap2 (prodF choicesBody) N (pairT p N) ≐ qFalling p N N := by
    unfold qFalling
    exact prod_congr_bounded _ _ _ _ _ (by
      ipra_enter [_hi] using [subst_pairT]
      ipra_eval [choicesBody, qFallingBody, subst_pw_local])
  exact (h1.eqTrans h2).eqTrans (qFalling_self_eq_glOrder hp.andE₁ N)

/-- 5. Cleared squared primary-weight sum over all `PackedRectangle` matrices of shape `(d*m) × (d*m)`. -/
theorem primary_raw_sq_sum_cleared {p d H m : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (monus (pw p (d * m)) one) *
        primarySqZB.sum (size p (d * m) (d * m)) (pairT (pairT p (d * m)) (pairT d H)))
      (ZT.ofNat (m * glOrder p (d * m))) := by
  have hpn := primary_norm h hn hm
  have hf := companion_field h hm
  have hp : Γ ⊢[PRAAx] prime p := prime_of_test h.andE₁
  have hgs := group_sum (square primary) (standardInputs p d H m H) hf
  have hsurv := survivors_eq_glOrder hp (Common.one_le_mul _ _ h.andE₂.andE₁ hm)
  have hraw_eq : Γ ⊢[PRAAx] ZT.eq
      ((raw (square primary)).sum (pw (pw p (d * m)) (d * m))
        (rawData p (d * m) (standardInputs p d H m H)))
      (primarySqZB.sum (size p (d * m) (d * m)) (pairT (pairT p (d * m)) (pairT d H))) := by
    apply ZT.derive
    refine ZB.toZ_sum_congr _ _ _ _ _ ?_
    ipra_enter [hA] with [h, hn, hm, hf] using [subst_lt, subst_size, subst_valid, subst_pairT,
      subst_rawData, subst_standardInputs, ZT.subst_eq, ZB.subst_val]
    let p' := Syn.shift p; let d' := Syn.shift d; let H' := Syn.shift H; let m' := Syn.shift m
    let Δ := lt (var 0) (size p' (d' * m') (d' * m')) :: List.map Fm.shift Γ
    have hpr : Δ ⊢[PRAAx] ZT.eq ((raw primary).val (var 0) (rawData p' (d' * m') (standardInputs p' d' H' m' H')))
        (primaryValue p' (d' * m') d' H' (var 0)) :=
      primary_raw (standard p' d' H' m') h hn hf hA
    have hsq_val := primarySqZB_val (Γ := Δ) p' (d' * m') d' H' (var 0)
    let kbit := inst2 keep (var 0) (data p' (d' * m') (d' * m'))
    refine .orE (sg_cases kbit) ?_ ?_
    · have hz : (sg kbit ≐ zero) :: Δ ⊢[PRAAx] sg kbit ≐ zero := Prf.hyp0
      apply ZT.derive
      have hpr' := hpr.wk (ψ := sg kbit ≐ zero)
      have hpr_raw' := raw_at (Γ := (sg kbit ≐ zero) :: Δ) primary p' (d' * m') (standardInputs p' d' H' m' H') (var 0)
      have hraw' := raw_at (Γ := (sg kbit ≐ zero) :: Δ) (square primary) p' (d' * m') (standardInputs p' d' H' m' H') (var 0)
      have hsq_val' := hsq_val.wk (ψ := sg kbit ≐ zero)
      have hpr_z := ZT.toZ_eq hpr'
      rw [hpr_raw', ZT.toZ_ofNat, inst2_sgB, natEq hz, Q.mk_zero, map_zero] at hpr_z
      have hpr0 : ZT.toZ ((sg kbit ≐ zero) :: Δ) (primaryValue p' (d' * m') d' H' (var 0)) = 0 := by
        rw [← hpr_z]; ring
      change ZT.toZ ((sg kbit ≐ zero) :: Δ) ((raw (square primary)).val (var 0) (rawData p' (d' * m') (standardInputs p' d' H' m' H'))) =
        ZT.toZ ((sg kbit ≐ zero) :: Δ) (primarySqZB.val (var 0) (pairT (pairT p' (d' * m')) (pairT d' H')))
      rw [ZT.toZ_eq hsq_val', ZT.toZ_sq, hpr0]
      rw [show ZT.toZ ((sg kbit ≐ zero) :: Δ) ((raw (square primary)).val (var 0) (rawData p' (d' * m') (standardInputs p' d' H' m' H'))) =
            ZT.toZ ((sg kbit ≐ zero) :: Δ) ((square primary).val (groupRank p' (d' * m') one (matrix p' (d' * m') (var 0))) (standardInputs p' d' H' m' H')) *
            ZT.toZ ((sg kbit ≐ zero) :: Δ) (ZT.ofNat (sg kbit)) from by rw [hraw', inst2_sgB]]
      rw [ZT.toZ_ofNat, natEq hz, Q.mk_zero, map_zero]
      ring
    · have ho : (sg kbit ≐ one) :: Δ ⊢[PRAAx] sg kbit ≐ one := Prf.hyp0
      apply ZT.derive
      have hpr' := hpr.wk (ψ := sg kbit ≐ one)
      have hpr_raw' := raw_at (Γ := (sg kbit ≐ one) :: Δ) primary p' (d' * m') (standardInputs p' d' H' m' H') (var 0)
      have hraw' := raw_at (Γ := (sg kbit ≐ one) :: Δ) (square primary) p' (d' * m') (standardInputs p' d' H' m' H') (var 0)
      have hsq_val' := hsq_val.wk (ψ := sg kbit ≐ one)
      have hpr_z := ZT.toZ_eq hpr'
      rw [hpr_raw', ZT.toZ_ofNat, inst2_sgB, natEq ho, Q.mk_one, map_one] at hpr_z
      have hpr1 : ZT.toZ ((sg kbit ≐ one) :: Δ) (primaryValue p' (d' * m') d' H' (var 0)) =
          ZT.toZ ((sg kbit ≐ one) :: Δ) (primary.val (groupRank p' (d' * m') one (matrix p' (d' * m') (var 0))) (standardInputs p' d' H' m' H')) := by
        rw [← hpr_z]; ring
      change ZT.toZ ((sg kbit ≐ one) :: Δ) ((raw (square primary)).val (var 0) (rawData p' (d' * m') (standardInputs p' d' H' m' H'))) =
        ZT.toZ ((sg kbit ≐ one) :: Δ) (primarySqZB.val (var 0) (pairT (pairT p' (d' * m')) (pairT d' H')))
      rw [ZT.toZ_eq hsq_val', ZT.toZ_sq, hpr1]
      rw [show ZT.toZ ((sg kbit ≐ one) :: Δ) ((raw (square primary)).val (var 0) (rawData p' (d' * m') (standardInputs p' d' H' m' H'))) =
            ZT.toZ ((sg kbit ≐ one) :: Δ) ((square primary).val (groupRank p' (d' * m') one (matrix p' (d' * m') (var 0))) (standardInputs p' d' H' m' H')) *
            ZT.toZ ((sg kbit ≐ one) :: Δ) (ZT.ofNat (sg kbit)) from by rw [hraw', inst2_sgB]]
      rw [square_at, ZT.toZ_sq, ZT.toZ_ofNat, natEq ho, Q.mk_one, map_one]
      ring
  apply ZT.derive
  rw [ZT.toZ_mul, ← ZT.toZ_eq hraw_eq, ← ZT.toZ_eq hgs, ← ZT.toZ_mul, ZT.toZ_eq hpn,
      ZT.toZ_ofNat, ZT.toZ_ofNat, natEq (congrMul (.eqRefl m) hsurv)]

/-- 6. Cleared squared primary-weight sum restricted to `GL_{d*m}(𝔽_p)` via `glInd`. -/
theorem primary_gl_sq_sum_cleared {p d H m : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (monus (pw p (d * m)) one) *
        (indScaleZB glInd primarySqZB).sum (size p (d * m) (d * m))
          (pairT (pairT p (d * m)) (pairT (pairT p (d * m)) (pairT d H))))
      (ZT.ofNat (m * glOrder p (d * m))) := by
  have hraw := primary_raw_sq_sum_cleared h hn hm
  have hsum_eq : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB glInd primarySqZB).sum (size p (d * m) (d * m))
        (pairT (pairT p (d * m)) (pairT (pairT p (d * m)) (pairT d H))))
      (primarySqZB.sum (size p (d * m) (d * m)) (pairT (pairT p (d * m)) (pairT d H))) := by
    apply ZT.derive
    refine ZB.toZ_sum_congr _ _ _ _ _ ?_
    ipra_enter [hA] with [h, hn] using [subst_lt, subst_size, subst_valid, subst_pairT,
      ZT.subst_eq, ZB.subst_val]
    let p' := Syn.shift p; let d' := Syn.shift d; let H' := Syn.shift H; let m' := Syn.shift m
    let Δ := lt (var 0) (size p' (d' * m') (d' * m')) :: List.map Fm.shift Γ
    have hs1 := indScaleZB_val' (Γ := Δ) glInd primarySqZB (var 0)
      (pairT p' (d' * m')) (pairT (pairT p' (d' * m')) (pairT d' H'))
    have hsq := primarySqZB_val (Γ := Δ) p' (d' * m') d' H' (var 0)
    have hgl := glInd_at (Γ := Δ) p' (d' * m') (var 0)
    refine .orE (frameTest_cases p' (d' * m') (d' * m') (var 0)) ?_ ?_
    · -- frameTest = 0 forces primarySupport = 0, so primaryValue = 0.
      let Δ0 := (frameTest p' (d' * m') (d' * m') (var 0) ≐ zero) :: Δ
      have hoff : Δ0 ⊢[PRAAx] primarySupport p' (d' * m') (d' * m') d' H' (var 0) ≐ zero := by
        refine .orE (primarySupport_cases p' (d' * m') (d' * m') d' H' (var 0)) Prf.hyp0 ?_
        exact one_ne_zero _ ((primary_unit h.wk.wk hn.wk.wk Prf.hyp0).eqSymm.eqTrans Prf.hyp1)
      have hp0 := primary_off hoff
      apply ZT.derive
      change ZT.toZ Δ0 ((indScaleZB glInd primarySqZB).val (var 0) (pairT (pairT p' (d' * m')) (pairT (pairT p' (d' * m')) (pairT d' H')))) =
        ZT.toZ Δ0 (primarySqZB.val (var 0) (pairT (pairT p' (d' * m')) (pairT d' H')))
      rw [ZT.toZ_eq (hs1.wk (ψ := frameTest p' (d' * m') (d' * m') (var 0) ≐ zero)),
          ZT.toZ_mul, ZT.toZ_ofNat, natEq (hgl.wk (ψ := frameTest p' (d' * m') (d' * m') (var 0) ≐ zero)),
          ZT.toZ_eq (hsq.wk (ψ := frameTest p' (d' * m') (d' * m') (var 0) ≐ zero)),
          ZT.toZ_sq, ZT.toZ_eq hp0, ZT.toZ_ofNat, Q.mk_zero, map_zero,
          natEq (Prf.hyp0 : Δ0 ⊢[PRAAx] _), Q.mk_zero, map_zero]
      ring
    · let Δ1 := (frameTest p' (d' * m') (d' * m') (var 0) ≐ one) :: Δ
      apply ZT.derive
      change ZT.toZ Δ1 ((indScaleZB glInd primarySqZB).val (var 0) (pairT (pairT p' (d' * m')) (pairT (pairT p' (d' * m')) (pairT d' H')))) =
        ZT.toZ Δ1 (primarySqZB.val (var 0) (pairT (pairT p' (d' * m')) (pairT d' H')))
      rw [ZT.toZ_eq (hs1.wk (ψ := frameTest p' (d' * m') (d' * m') (var 0) ≐ one)),
          ZT.toZ_mul, ZT.toZ_ofNat, natEq (hgl.wk (ψ := frameTest p' (d' * m') (d' * m') (var 0) ≐ one)),
          natEq (Prf.hyp0 : Δ1 ⊢[PRAAx] _), Q.mk_one, map_one]
      ring
  exact zt_eq_trans (zt_mul_congr zt_eq_refl hsum_eq) hraw

/-! ## Section 3 — Masked block-upper-triangular diagonal-block product factorization (6 theorems) -/

/-- 7. Diagonal block `a < k` of a `succ k` block-upper-triangular matrix equals block `a` of `A`. -/
theorem mbuDiagBlock_triangular_prefix (w : PTm 2) {p k x a A U D : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt a k)
    (hA : Γ ⊢[PRAAx] lt A (size p (compSum w k x) (compSum w k x)))
    (hU : Γ ⊢[PRAAx] lt U (size p (compSum w k x) (inst2 w k x)))
    (hD : Γ ⊢[PRAAx] lt D (size p (inst2 w k x) (inst2 w k x))) :
    let m := compSum w k x
    let t := inst2 w k x
    Γ ⊢[PRAAx] mbuDiagBlock w p (succ k) x a (triangular p (m + t) m t A U D) ≐
      mbuDiagBlock w p k x a A := by
  intro m t
  let N := m + t
  let T := triangular p N m t A U D
  let pre := compSum w a x
  let wa := inst2 w a x
  have hsum_succ : Γ ⊢[PRAAx] compSum w (succ k) x ≐ N := sum_succ w k x
  have hle_m : Γ ⊢[PRAAx] le (pre + wa) m := compSum_add_le_of_lt w x ha
  have hpre_split : Γ ⊢[PRAAx] m ≐ pre + (wa + monus m (pre + wa)) := by
    exact (eq_add_of_le hle_m).eqTrans (add_assoc pre wa _)
  have hN_split : Γ ⊢[PRAAx] N ≐ pre + (wa + (monus m (pre + wa) + t)) := by
    exact (congrAdd hpre_split (.eqRefl t)).eqTrans
      ((add_assoc pre (wa + monus m (pre + wa)) t).eqTrans
        (congrAdd (.eqRefl pre) (add_assoc wa (monus m (pre + wa)) t)))
  have htb := triangular_blocks h1 (.eqRefl N) hA hU hD
  have hT_lt : Γ ⊢[PRAAx] lt T (size p N N) :=
    triangular_lt A U D h1 (.eqRefl N)
  refine ext h1 (diagBlock_lt _ _ _ _ _ _ h1) (diagBlock_lt _ _ _ _ _ _ h1) ?_
  unfold agree sameColumn
  dsimp only [N, T, pre, wa, m, t] at hle_m hsum_succ hpre_split hN_split hA hT_lt htb ⊢
  ipra_enter [hc, hr] with [h1, ha, hle_m, hsum_succ, hpre_split, hN_split, hA, hT_lt, htb]
    using [subst_entry, subst_lt, subst_mbuDiagBlock, subst_triangular,
      subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_succ, subst_size]
  let p'' := Syn.shift (Syn.shift p); let k'' := Syn.shift (Syn.shift k)
  let x'' := Syn.shift (Syn.shift x); let a'' := Syn.shift (Syn.shift a)
  let m'' := compSum w k'' x''; let t'' := inst2 w k'' x''
  let N'' := m'' + t''; let pre'' := compSum w a'' x''
  let wa'' := inst2 w a'' x''; let A'' := Syn.shift (Syn.shift A)
  let T'' := triangular p'' N'' m'' t'' A'' (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift D))
  let r : PTm (n + 2) := var 0; let c : PTm (n + 2) := var 1
  let Δ := lt (var 0) wa'' :: lt (var 1) wa'' :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hpre_wa_le_m : Δ ⊢[PRAAx] le (pre'' + wa'') m'' := hle_m
  have hr_m : Δ ⊢[PRAAx] lt (pre'' + r) m'' :=
    lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left pre'' hr) hpre_wa_le_m
  have hc_m : Δ ⊢[PRAAx] lt (pre'' + c) m'' :=
    lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left pre'' hc) hpre_wa_le_m
  have hN_l : Δ ⊢[PRAAx] compSum w (succ k'') x'' ≐
      pre'' + (wa'' + monus (compSum w (succ k'') x'') (pre'' + wa'')) :=
    (eq_add_of_le (le_trans hpre_wa_le_m (le_congr (.eqRefl m'') hsum_succ.eqSymm (le_add_right m'' t'')))).eqTrans (add_assoc _ _ _)
  have hsz_eq : Δ ⊢[PRAAx] size p'' (compSum w (succ k'') x'') (compSum w (succ k'') x'') ≐ size p'' N'' N'' := by
    ipra_rw [hsum_succ] using [subst_size]
  have hL := diagBlock_at h1 hN_l (lt_congr (.eqRefl _) hsz_eq.eqSymm hT_lt) hr hc
  have hR := diagBlock_at h1 hpre_split hA hr hc
  have hTL : Δ ⊢[PRAAx] entry p'' N'' T'' (pre'' + r) (pre'' + c) ≐
      entry p'' m'' A'' (pre'' + r) (pre'' + c) :=
    (entry_topLeft_eq h1 (.eqRefl _) hT_lt hr_m hc_m).eqSymm.eqTrans
      (entry_congr_all (.eqRefl _) (.eqRefl _) htb.andE₁ (.eqRefl _) (.eqRefl _))
  have hsz_L : Δ ⊢[PRAAx] entry p'' (compSum w (succ k'') x'') T'' (pre'' + r) (pre'' + c) ≐
      entry p'' N'' T'' (pre'' + r) (pre'' + c) :=
    entry_congr_all (.eqRefl _) hsum_succ (.eqRefl _) (.eqRefl _) (.eqRefl _)
  exact hL.eqTrans (hsz_L.eqTrans (hTL.eqTrans hR.eqSymm))

/-- 8. The last diagonal block `k` of a `succ k` block-upper-triangular matrix equals `D`. -/
theorem mbuDiagBlock_triangular_last (w : PTm 2) {p k x A U D : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p (compSum w k x) (compSum w k x)))
    (hU : Γ ⊢[PRAAx] lt U (size p (compSum w k x) (inst2 w k x)))
    (hD : Γ ⊢[PRAAx] lt D (size p (inst2 w k x) (inst2 w k x))) :
    let m := compSum w k x
    let t := inst2 w k x
    Γ ⊢[PRAAx] mbuDiagBlock w p (succ k) x k (triangular p (m + t) m t A U D) ≐ D := by
  intro m t
  let N := m + t
  let T := triangular p N m t A U D
  have hsum_succ : Γ ⊢[PRAAx] compSum w (succ k) x ≐ N := sum_succ w k x
  have htb := triangular_blocks h1 (.eqRefl N) hA hU hD
  have hT_lt : Γ ⊢[PRAAx] lt T (size p N N) :=
    triangular_lt A U D h1 (.eqRefl N)
  have hdb_eq : Γ ⊢[PRAAx] mbuDiagBlock w p (succ k) x k T ≐ diagBlock p N m t zero T :=
    diagBlock_congr_all (.eqRefl _) hsum_succ (.eqRefl _) (.eqRefl _)
      ((congrMonus hsum_succ (.eqRefl _)).eqTrans (monus_self _)) (.eqRefl _)
  refine hdb_eq.eqTrans (ext h1 (diagBlock_lt _ _ _ _ _ _ h1) hD ?_)
  unfold agree sameColumn
  dsimp only [N, T, m, t] at hD hT_lt htb ⊢
  ipra_enter [hc, hr] with [h1, hD, hT_lt, htb]
    using [subst_entry, subst_lt, subst_diagBlock, subst_triangular,
      subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_succ, subst_size]
  let p'' := Syn.shift (Syn.shift p)
  let m'' := compSum w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x))
  let t'' := inst2 w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x))
  let N'' := m'' + t''
  let T'' := triangular p'' N'' m'' t'' (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift D))
  let D'' := Syn.shift (Syn.shift D)
  let r : PTm (n + 2) := var 0; let c : PTm (n + 2) := var 1
  have hN_sp : lt (var 0) t'' :: lt (var 1) t'' :: List.map (Fm.shift ∘ Fm.shift) Γ ⊢[PRAAx] N'' ≐ m'' + (t'' + zero) :=
    congrAdd (.eqRefl m'') (add_zero t'').eqSymm
  have hdb := diagBlock_at h1 hN_sp hT_lt hr hc
  have hbr := entry_botRight_eq h1 (.eqRefl _) hT_lt hr hc
  exact hdb.eqTrans (hbr.eqSymm.eqTrans (entry_congr_all (.eqRefl _) (.eqRefl _) htb.andE₂.andE₂.andE₂ (.eqRefl _) (.eqRefl _)))

/-- 9. Product of diagonal blocks over a `succ k` block-upper-triangular matrix splits cleanly. -/
theorem mbuDiagProdZB_triangular_succ (w : PTm 2) (f : ZB) {p k x zf A U D : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p (compSum w k x) (compSum w k x)))
    (hU : Γ ⊢[PRAAx] lt U (size p (compSum w k x) (inst2 w k x)))
    (hD : Γ ⊢[PRAAx] lt D (size p (inst2 w k x) (inst2 w k x))) :
    let m := compSum w k x
    let t := inst2 w k x
    Γ ⊢[PRAAx] ZT.eq
      ((mbuDiagProdZB w f).val (triangular p (m + t) m t A U D) (pairT (pairT p (succ k)) (pairT x zf)))
      ((mbuDiagProdZB w f).val A (pairT (pairT p k) (pairT x zf)) * f.val D (pairT k zf)) := by
  intro m t
  let T := triangular p (m + t) m t A U D
  have hl := mbuDiagProdZB_val (Γ := Γ) w f p (succ k) x zf T
  have hs := zprod_succ (Γ := Γ) (mbuDiagFactorZB w f) k (pairT (pairT (pairT p (succ k)) (pairT x T)) zf)
  have hr := mbuDiagProdZB_val (Γ := Γ) w f p k x zf A
  have hlast : Γ ⊢[PRAAx] ZT.eq
      ((mbuDiagFactorZB w f).val k (pairT (pairT (pairT p (succ k)) (pairT x T)) zf))
      (f.val D (pairT k zf)) :=
    zt_eq_trans (mbuDiagFactorZB_val (Γ := Γ) w f p (succ k) x T zf k)
      (ZT.derive (by
        simp only [ZB.toZ_val]
        have hbl := mbuDiagBlock_triangular_last w h1 hA hU hD
        rw [natEq (congrInst2 f.pos hbl (.eqRefl _)), natEq (congrInst2 f.neg hbl (.eqRefl _))]))
  have hpref : Γ ⊢[PRAAx] ZT.eq
      (zprod (mbuDiagFactorZB w f) k (pairT (pairT (pairT p (succ k)) (pairT x T)) zf))
      (zprod (mbuDiagFactorZB w f) k (pairT (pairT (pairT p k) (pairT x A)) zf)) := by
    refine zprod_ext _ _ ?_
    ipra_enter [ha] with [h1, hA, hU, hD] using [subst_lt, subst_size, subst_compSum_local,
      subst_inst2, subst_pairT, subst_triangular, ZT.subst_eq, ZB.subst_val, subst_le]
    have hbl := mbuDiagBlock_triangular_prefix w h1 ha hA hU hD
    have hT_sh : Syn.shift T = triangular (Syn.shift p)
        (compSum w (Syn.shift k) (Syn.shift x) + inst2 w (Syn.shift k) (Syn.shift x))
        (compSum w (Syn.shift k) (Syn.shift x)) (inst2 w (Syn.shift k) (Syn.shift x))
        (Syn.shift A) (Syn.shift U) (Syn.shift D) := by
      simp only [T, m, t, shift_eq_subst, subst_triangular, PTm.subst_add, subst_compSum_local, subst_inst2]
    have hbl' := hbl
    dsimp only at hbl'
    change _ ⊢[PRAAx] mbuDiagBlock w (Syn.shift p) (succ (Syn.shift k)) (Syn.shift x) (var 0)
        (triangular (Syn.shift p)
          (compSum w (Syn.shift k) (Syn.shift x) + inst2 w (Syn.shift k) (Syn.shift x))
          (compSum w (Syn.shift k) (Syn.shift x)) (inst2 w (Syn.shift k) (Syn.shift x))
          (Syn.shift A) (Syn.shift U) (Syn.shift D)) ≐
      mbuDiagBlock w (Syn.shift p) (Syn.shift k) (Syn.shift x) (var 0) (Syn.shift A) at hbl'
    rw [← hT_sh] at hbl'
    let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
    have hf1 := mbuDiagFactorZB_val (Γ := Δ) w f (Syn.shift p) (succ (Syn.shift k)) (Syn.shift x) (Syn.shift T) (Syn.shift zf) (var 0)
    have hf2 := mbuDiagFactorZB_val (Γ := Δ) w f (Syn.shift p) (Syn.shift k) (Syn.shift x) (Syn.shift A) (Syn.shift zf) (var 0)
    refine zt_eq_trans hf1 (zt_eq_trans ?_ (zt_eq_symm hf2))
    apply ZT.derive
    simp only [ZB.toZ_val]
    rw [natEq (congrInst2 f.pos hbl' (.eqRefl _)), natEq (congrInst2 f.neg hbl' (.eqRefl _))]
  exact zt_eq_trans hl (zt_eq_trans hs (zt_eq_trans (zt_mul_congr hpref hlast) (zt_mul_congr (zt_eq_symm hr) zt_eq_refl)))

/-- 10. One-step block-splitting factorization of a diagonal-block product sum over
`maskedBlockUpperGLInd w M`. -/
theorem maskedBlockUpper_diag_prod_sum_step (w M : PTm 2) (f : ZB)
    {p k x zM zf : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M (succ k) zM) :
    let m := compSum w k x
    let t := inst2 w k x
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
        (size p (compSum w (succ k) x) (compSum w (succ k) x))
        (pairT (mbuData p (succ k) x zM) (pairT (pairT p (succ k)) (pairT x zf))))
      (ZT.ofNat (pw p (maskedColRows w M k x zM * t)) *
        ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p m m) (pairT (mbuData p k x zM) (pairT (pairT p k) (pairT x zf))) *
        (indScaleZB glInd f).sum
          (size p t t) (pairT (pairT p t) (pairT k zf)))) := by
  intro m t
  let N := m + t
  have h1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  have hsum_succ : Γ ⊢[PRAAx] compSum w (succ k) x ≐ N := sum_succ w k x
  have hrow_bool : Γ ⊢[PRAAx] isBoolRowMask (colRowMask w M) m (colRowMaskData k k x zM) := by
    unfold isBoolRowMask; dsimp only [m]
    ipra_enter [hr] with [hbool] using [subst_lt, subst_inst2, subst_colRowMaskData, subst_compSum_local]
    let k' := Syn.shift k; let x' := Syn.shift x; let zM' := Syn.shift zM
    let r : PTm (n + 1) := var 0
    have hblt := (LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular.blockOf_lt w hr).andE₁
    have hbc := isBoolBlockMask_at hbool (LeanProofs.IPRA.Order.lt_trans hblt (le_refl (succ k'))) (le_refl (succ k')) hblt
    have hat := colRowMask_at (Γ := lt r (compSum w k' x') :: List.map Fm.shift Γ) w M k' k' x' zM' r
    exact .orE hbc (.orI₁ (hat.wk.eqTrans Prf.hyp0)) (.orI₂ (hat.wk.eqTrans Prf.hyp0))
  -- Triple encoding of `(A, U, D)` into `size p m m * (size p m t * size p t t)`.
  let triInd : PTm 2 :=
    let d := var 1
    let p' := fstT (fstT d); let k' := sndT (fstT d)
    let x' := fstT (sndT d); let zM' := sndT (sndT d)
    let m' := compSum w k' x'; let t' := inst2 w k' x'
    let smm := size p' m' m'; let smt := size p' m' t'
    let A' := rem (var 0) smm
    let q := quo (var 0) smm
    let U' := rem q smt
    let D' := quo q smt
    inst2 (maskedBlockUpperGLInd w M) A' (mbuData p' k' x' zM') *
      (inst2 (rowMaskRectInd (colRowMask w M)) U' (rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM')) *
        inst2 glInd D' (pairT p' t'))
  let triEnc : PTm 2 :=
    let d := var 1
    let p' := fstT (fstT d); let k' := sndT (fstT d)
    let x' := fstT (sndT d)
    let m' := compSum w k' x'; let t' := inst2 w k' x'
    let N' := m' + t'
    let A' := topLeftBlock p' N' m' t' (var 0)
    let U' := topRightBlock p' N' m' t' (var 0)
    let D' := botRightBlock p' N' m' t' (var 0)
    A' + size p' m' m' * (U' + size p' m' t' * D')
  let triDec : PTm 2 :=
    let d := var 1
    let p' := fstT (fstT d); let k' := sndT (fstT d)
    let x' := fstT (sndT d)
    let m' := compSum w k' x'; let t' := inst2 w k' x'
    let smm := size p' m' m'; let smt := size p' m' t'
    let A' := rem (var 0) smm
    let q := quo (var 0) smm
    let U' := rem q smt
    let D' := quo q smt
    triangular p' (m' + t') m' t' A' U' D'
  let triProdZB : ZB :=
    let d := var 1
    let p' := fstT (fstT (fstT d)); let k' := sndT (fstT (fstT d))
    let x' := fstT (sndT (fstT d)); let zf' := sndT (sndT (fstT d))
    let m' := compSum w k' x'; let t' := inst2 w k' x'
    let smm := size p' m' m'; let smt := size p' m' t'
    let A' := rem (var 0) smm
    let q := quo (var 0) smm
    let U' := rem q smt
    let D' := quo q smt
    let v := (mbuDiagProdZB w f).val A' (pairT (pairT p' k') (pairT x' zf')) * f.val D' (pairT k' zf')
    ⟨v.pos, v.neg⟩
  let uData := rowMaskRectData p m t (colRowMaskData k k x zM)
  -- Reindex LHS onto `triInd` via `filtered_signed_sum_eq`, then factor with `SignedGridProduct.sum_eq`.
  let dK := mbuData p (succ k) x zM
  let dL := mbuData p k x zM
  let dXF := pairT (pairT p (succ k)) (pairT x zf)
  let dXG := pairT (pairT (pairT p k) (pairT x zf)) zero
  have htri_at : ∀ {Γ' : List (Fm PTm (n + 1))} {p' k' x' zM' c' : PTm (n + 1)},
      let m' := compSum w k' x'; let t' := inst2 w k' x'
      let smm := size p' m' m'; let smt := size p' m' t'
      let A' := rem c' smm; let q := quo c' smm; let U' := rem q smt; let D' := quo q smt
      Γ' ⊢[PRAAx] inst2 triInd c' (mbuData p' k' x' zM') ≐
        inst2 (maskedBlockUpperGLInd w M) A' (mbuData p' k' x' zM') *
          (inst2 (rowMaskRectInd (colRowMask w M)) U' (rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM')) *
            inst2 glInd D' (pairT p' t')) := by
    intro Γ' p' k' x' zM' c' m' t' smm smt A' q U' D'
    let d := mbuData p' k' x' zM'
    have hp' : Γ' ⊢[PRAAx] fstT (fstT d) ≐ p' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p' k')
    have hk' : Γ' ⊢[PRAAx] sndT (fstT d) ≐ k' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p' k')
    have hx' : Γ' ⊢[PRAAx] fstT (sndT d) ≐ x' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x' zM')
    have hzM' : Γ' ⊢[PRAAx] sndT (sndT d) ≐ zM' := (snd_congr (snd_pair _ _)).eqTrans (snd_pair x' zM')
    have hm' : Γ' ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (sndT d)) ≐ m' := by
      ipra_rw [hk', hx'] using [subst_compSum_local]
    have ht' : Γ' ⊢[PRAAx] inst2 w (sndT (fstT d)) (fstT (sndT d)) ≐ t' := congrInst2 w hk' hx'
    have hsmm : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d))) ≐ smm := by
      ipra_rw [hp', hm'] using [subst_size]
    have hsmt : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) ≐ smt := by
      ipra_rw [hp', hm', ht'] using [subst_size]
    have hA_eq : Γ' ⊢[PRAAx] rem c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))) ≐ A' :=
      congrAp2 remF (.eqRefl c') hsmm
    have hq_eq : Γ' ⊢[PRAAx] quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))) ≐ q :=
      congrAp2 quoF (.eqRefl c') hsmm
    have hU_eq : Γ' ⊢[PRAAx] rem (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
        (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))) ≐ U' :=
      congrAp2 remF hq_eq hsmt
    have hD_eq : Γ' ⊢[PRAAx] quo (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
        (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))) ≐ D' :=
      congrAp2 quoF hq_eq hsmt
    have hd_eq : Γ' ⊢[PRAAx] mbuData (fstT (fstT d)) (sndT (fstT d)) (fstT (sndT d)) (sndT (sndT d)) ≐ d := by
      ipra_rw [hp', hk', hx', hzM'] using [subst_mbuData]
    have hrm_eq : Γ' ⊢[PRAAx] rowMaskRectData (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))
        (colRowMaskData (sndT (fstT d)) (sndT (fstT d)) (fstT (sndT d)) (sndT (sndT d))) ≐
        rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM') := by
      ipra_rw [hp', hk', hx', hzM'] using [subst_rowMaskRectData, subst_colRowMaskData]
    have hpt_eq : Γ' ⊢[PRAAx] pairT (fstT (fstT d)) (inst2 w (sndT (fstT d)) (fstT (sndT d))) ≐ pairT p' t' :=
      pair_congr hp' ht'
    have hs : inst2 triInd c' d =
        inst2 (maskedBlockUpperGLInd w M)
          (rem c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
          (mbuData (fstT (fstT d)) (sndT (fstT d)) (fstT (sndT d)) (sndT (sndT d))) *
        (inst2 (rowMaskRectInd (colRowMask w M))
          (rem (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
            (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))))
          (rowMaskRectData (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))
            (colRowMaskData (sndT (fstT d)) (sndT (fstT d)) (fstT (sndT d)) (sndT (sndT d)))) *
          inst2 glInd
            (quo (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
              (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))))
            (pairT (fstT (fstT d)) (inst2 w (sndT (fstT d)) (fstT (sndT d))))) := by
      change Syn.subst ![c', d] triInd = _
      simp only [triInd, PTm.subst_mul, subst_inst2, subst_mbuData, subst_rowMaskRectData,
        subst_colRowMaskData, subst_size, subst_compSum_local, subst_rem_local, subst_quo_local,
        subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs]
    exact congrMul (congrInst2 _ hA_eq hd_eq) (congrMul (congrInst2 _ hU_eq hrm_eq) (congrInst2 _ hD_eq hpt_eq))
  have hreidx : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
        (size p N N) (pairT dK dXF))
      ((indScaleZB (sgB triInd) triProdZB).sum
        (size p m m * (size p m t * size p t t)) (pairT dL dXG)) := by
    have htriEnc_at : ∀ {Γ' : List (Fm PTm (n + 1))} {p' k' x' zM' B' : PTm (n + 1)},
        let m' := compSum w k' x'; let t' := inst2 w k' x'; let N' := m' + t'
        Γ' ⊢[PRAAx] inst2 triEnc B' (mbuData p' k' x' zM') ≐
          topLeftBlock p' N' m' t' B' +
            size p' m' m' * (topRightBlock p' N' m' t' B' + size p' m' t' * botRightBlock p' N' m' t' B') := by
      intro Γ' p' k' x' zM' B' m' t' N'
      let d := mbuData p' k' x' zM'
      have hp' : Γ' ⊢[PRAAx] fstT (fstT d) ≐ p' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p' k')
      have hk' : Γ' ⊢[PRAAx] sndT (fstT d) ≐ k' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p' k')
      have hx' : Γ' ⊢[PRAAx] fstT (sndT d) ≐ x' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x' zM')
      have hm' : Γ' ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (sndT d)) ≐ m' := by
        ipra_rw [hk', hx'] using [subst_compSum_local]
      have ht' : Γ' ⊢[PRAAx] inst2 w (sndT (fstT d)) (fstT (sndT d)) ≐ t' := congrInst2 w hk' hx'
      have hN' : Γ' ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)) ≐ N' :=
        congrAdd hm' ht'
      have hsmm : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d))) ≐ size p' m' m' := by
        ipra_rw [hp', hm'] using [subst_size]
      have hsmt : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) ≐ size p' m' t' := by
        ipra_rw [hp', hm', ht'] using [subst_size]
      have hA_eq : Γ' ⊢[PRAAx] topLeftBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
          (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B' ≐ topLeftBlock p' N' m' t' B' := by
        ipra_rw [hp', hN', hm', ht'] using [subst_topLeftBlock_local]
      have hU_eq : Γ' ⊢[PRAAx] topRightBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
          (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B' ≐ topRightBlock p' N' m' t' B' := by
        ipra_rw [hp', hN', hm', ht'] using [subst_topRightBlock_local]
      have hD_eq : Γ' ⊢[PRAAx] botRightBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
          (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B' ≐ botRightBlock p' N' m' t' B' := by
        ipra_rw [hp', hN', hm', ht'] using [subst_botRightBlock_local]
      have hs : inst2 triEnc B' d =
          topLeftBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
            (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B' +
          size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d))) *
            (topRightBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
              (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B' +
             size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) *
              botRightBlock (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
                (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) B') := by
        change Syn.subst ![B', d] triEnc = _
        simp only [triEnc, PTm.subst_add, PTm.subst_mul, subst_topLeftBlock_local,
          subst_topRightBlock_local, subst_botRightBlock_local, subst_size,
          subst_compSum_local, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      exact congrAdd hA_eq (congrMul hsmm (congrAdd hU_eq (congrMul hsmt hD_eq)))
    have htriDec_at : ∀ {Γ' : List (Fm PTm (n + 1))} {p' k' x' zM' c' : PTm (n + 1)},
        let m' := compSum w k' x'; let t' := inst2 w k' x'; let N' := m' + t'
        let smm := size p' m' m'; let smt := size p' m' t'
        let A' := rem c' smm; let q := quo c' smm; let U' := rem q smt; let D' := quo q smt
        Γ' ⊢[PRAAx] inst2 triDec c' (mbuData p' k' x' zM') ≐ triangular p' N' m' t' A' U' D' := by
      intro Γ' p' k' x' zM' c' m' t' N' smm smt A' q U' D'
      let d := mbuData p' k' x' zM'
      have hp' : Γ' ⊢[PRAAx] fstT (fstT d) ≐ p' := (fst_congr (fst_pair _ _)).eqTrans (fst_pair p' k')
      have hk' : Γ' ⊢[PRAAx] sndT (fstT d) ≐ k' := (snd_congr (fst_pair _ _)).eqTrans (snd_pair p' k')
      have hx' : Γ' ⊢[PRAAx] fstT (sndT d) ≐ x' := (fst_congr (snd_pair _ _)).eqTrans (fst_pair x' zM')
      have hm' : Γ' ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (sndT d)) ≐ m' := by
        ipra_rw [hk', hx'] using [subst_compSum_local]
      have ht' : Γ' ⊢[PRAAx] inst2 w (sndT (fstT d)) (fstT (sndT d)) ≐ t' := congrInst2 w hk' hx'
      have hN' : Γ' ⊢[PRAAx] compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)) ≐ N' :=
        congrAdd hm' ht'
      have hsmm : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d))) ≐ smm := by
        ipra_rw [hp', hm'] using [subst_size]
      have hsmt : Γ' ⊢[PRAAx] size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))) ≐ smt := by
        ipra_rw [hp', hm', ht'] using [subst_size]
      have hA_eq : Γ' ⊢[PRAAx] rem c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))) ≐ A' :=
        congrAp2 remF (.eqRefl c') hsmm
      have hq_eq : Γ' ⊢[PRAAx] quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))) ≐ q :=
        congrAp2 quoF (.eqRefl c') hsmm
      have hU_eq : Γ' ⊢[PRAAx] rem (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
          (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))) ≐ U' :=
        congrAp2 remF hq_eq hsmt
      have hD_eq : Γ' ⊢[PRAAx] quo (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
          (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))) ≐ D' :=
        congrAp2 quoF hq_eq hsmt
      have hs : inst2 triDec c' d =
          triangular (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d)) + inst2 w (sndT (fstT d)) (fstT (sndT d)))
            (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))
            (rem c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
            (rem (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
              (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d)))))
            (quo (quo c' (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (compSum w (sndT (fstT d)) (fstT (sndT d)))))
              (size (fstT (fstT d)) (compSum w (sndT (fstT d)) (fstT (sndT d))) (inst2 w (sndT (fstT d)) (fstT (sndT d))))) := by
        change Syn.subst ![c', d] triDec = _
        simp only [triDec, PTm.subst_add, subst_triangular, subst_rem_local, subst_quo_local,
          subst_size, subst_compSum_local, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      exact triangular_congr hp' hN' hm' ht' hA_eq hU_eq hD_eq
    have hretr1 : Γ ⊢[PRAAx] retractsVia (maskedBlockUpperGLInd w M) triInd triEnc triDec
        (size p N N) (size p m m * (size p m t * size p t t)) dK dL dL dL := by
      unfold retractsVia
      ipra_enter [hB, hok] with [hp, h1, hsum_succ, hrow_bool]
        using [subst_lt, subst_size, subst_mbuData, subst_inst2, subst_prime_local, subst_le,
          PTm.subst_succ, PTm.subst_add, subst_compSum_local]
      let p' := Syn.shift p; let k' := Syn.shift k; let x' := Syn.shift x; let zM' := Syn.shift zM
      let m' := compSum w k' x'; let t' := inst2 w k' x'; let N' := m' + t'
      let B' : PTm (n + 1) := var 0
      have eK : Syn.shift dK = mbuData p' (succ k') x' zM' := by
        simp only [dK, p', k', x', zM', shift_eq_subst, subst_mbuData, PTm.subst_succ]
      have eL : Syn.shift dL = mbuData p' k' x' zM' := by
        simp only [dL, p', k', x', zM', shift_eq_subst, subst_mbuData]
      have eM : Syn.shift m = m' := by
        simp only [m, m', k', x', shift_eq_subst, subst_compSum_local]
      have eT : Syn.shift t = t' := by
        simp only [t, t', k', x', shift_eq_subst, subst_inst2]
      have eN : Syn.shift N = N' := by
        simp only [N, m, t, N', m', t', k', x', shift_eq_subst, PTm.subst_add, subst_compSum_local, subst_inst2]
      let Δ := neg (inst2 (maskedBlockUpperGLInd w M) B' (Syn.shift dK) ≐ zero) ::
        lt B' (size p' (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
      have hok' : Δ ⊢[PRAAx] neg (inst2 (maskedBlockUpperGLInd w M) B' (mbuData p' (succ k') x' zM') ≐ zero) := by
        rw [← eK]; exact hok
      have hB' : Δ ⊢[PRAAx] lt B' (size p' N' N') := by
        rw [← eN]; exact hB
      have hsum_succ' : Δ ⊢[PRAAx] compSum w (succ k') x' ≐ N' := by
        rw [← eN]; exact hsum_succ
      have hB_one : Δ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) B' (mbuData p' (succ k') x' zM') ≐ one :=
        Prf.orE (maskedBlockUpperGLInd_cases w M p' (succ k') x' zM' B')
          (.botE _ (hok'.wk.impE Prf.hyp0)) Prf.hyp0
      have hsz_k : Δ ⊢[PRAAx] size p' N' N' ≐ size p' (compSum w (succ k') x') (compSum w (succ k') x') := by
        ipra_rw [hsum_succ'.eqSymm] using [subst_size]
      have hB_mbu := (maskedBlockUpperGLInd_eq_one_iff_local w M (lt_congr (.eqRefl B') hsz_k hB')).mp hB_one
      have hB_N : Δ ⊢[PRAAx] lt B' (size p' N' N') := hB'
      have hsp := (maskedBlockUpper_succ_iff w M h1 (.eqRefl N') hB_N).mp hB_mbu.andE₂
      have hbl := hsp.andE₁
      have hA_mbu := hsp.andE₂.andE₁
      have hU_mask := hsp.andE₂.andE₂
      have hhp := horizontal_parts h1 (.eqRefl N') hB_N
      have hvpL := vertical_parts h1 (.eqRefl N') hhp.andE₁
      have hvpR := vertical_parts h1 (.eqRefl N') hhp.andE₂.andE₁
      let A' := topLeftBlock p' N' m' t' B'
      let U' := topRightBlock p' N' m' t' B'
      let D' := botRightBlock p' N' m' t' B'
      have hA_lt : _ ⊢[PRAAx] lt A' (size p' m' m') := upperPart_lt m' t' m' (rem B' (size p' N' m')) h1
      have hU_lt : _ ⊢[PRAAx] lt U' (size p' m' t') := upperPart_lt m' t' t' (quo B' (size p' N' m')) h1
      have hD_lt : _ ⊢[PRAAx] lt D' (size p' t' t') := lowerPart_lt m' t' t' (quo B' (size p' N' m')) h1
      have hB_tri : _ ⊢[PRAAx] B' ≐ triangular p' N' m' t' A' U' D' :=
        ((blockUpper2_iff_triangular h1 (.eqRefl N') hB_N).2 hbl)
      have hB_glN : Δ ⊢[PRAAx] isGL p' N' B' := by
        ipra_rw [hsum_succ'.eqSymm] using [subst_isGL]
        exact hB_mbu.andE₁
      have hAD_gl := (triangular_isGL_iff hp (.eqRefl N') hA_lt hU_lt hD_lt).mp
        (isGL_congr hB_tri hB_glN)
      have hA_ind := (maskedBlockUpperGLInd_eq_one_iff_local w M hA_lt).mpr (.andI hAD_gl.andE₁ hA_mbu)
      have hU_ind := (LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular.rowMaskRectInd_eq_one_iff
        (colRowMask w M) p' m' t' (colRowMaskData k' k' x' zM') U').mpr hU_mask
      have hD_ind := (glInd_at p' t' D').eqTrans hAD_gl.andE₂.andE₂
      have henc : Δ ⊢[PRAAx] inst2 triEnc B' (Syn.shift dL) ≐ A' + size p' m' m' * (U' + size p' m' t' * D') := by
        rw [eL]; exact htriEnc_at
      have hq_lt : Δ ⊢[PRAAx] lt (U' + size p' m' t' * D') (size p' m' t' * size p' t' t') :=
        pair_lt_local hU_lt hD_lt
      have hc_lt : Δ ⊢[PRAAx] lt (A' + size p' m' m' * (U' + size p' m' t' * D'))
          (size p' m' m' * (size p' m' t' * size p' t' t')) :=
        pair_lt_local hA_lt hq_lt
      have hrem_A : Δ ⊢[PRAAx] rem (A' + size p' m' m' * (U' + size p' m' t' * D')) (size p' m' m') ≐ A' :=
        pair_rem_local hA_lt
      have hquo_q : Δ ⊢[PRAAx] quo (A' + size p' m' m' * (U' + size p' m' t' * D')) (size p' m' m') ≐
          U' + size p' m' t' * D' :=
        pair_quo_local hA_lt
      have hrem_U : Δ ⊢[PRAAx] rem (U' + size p' m' t' * D') (size p' m' t') ≐ U' := pair_rem_local hU_lt
      have hquo_D : Δ ⊢[PRAAx] quo (U' + size p' m' t' * D') (size p' m' t') ≐ D' := pair_quo_local hU_lt
      have hdec : Δ ⊢[PRAAx] inst2 triDec (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dL) ≐ B' := by
        have hd1 : Δ ⊢[PRAAx] inst2 triDec (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dL) ≐
            triangular p' N' m' t' A' U' D' := by
          rw [eL]
          have henc' : Δ ⊢[PRAAx] inst2 triEnc B' (mbuData p' k' x' zM') ≐ A' + size p' m' m' * (U' + size p' m' t' * D') := by
            rw [← eL]; exact henc
          exact (htriDec_at).eqTrans (triangular_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
            ((congrAp2 remF henc' (.eqRefl _)).eqTrans hrem_A)
            ((congrAp2 remF ((congrAp2 quoF henc' (.eqRefl _)).eqTrans hquo_q) (.eqRefl _)).eqTrans hrem_U)
            ((congrAp2 quoF ((congrAp2 quoF henc' (.eqRefl _)).eqTrans hquo_q) (.eqRefl _)).eqTrans hquo_D))
        exact hd1.eqTrans hB_tri.eqSymm
      have htri_one : Δ ⊢[PRAAx] inst2 triInd (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dL) ≐ one := by
        rw [eL]
        have henc' : Δ ⊢[PRAAx] inst2 triEnc B' (mbuData p' k' x' zM') ≐ A' + size p' m' m' * (U' + size p' m' t' * D') := by
          rw [← eL]; exact henc
        refine (htri_at (Γ' := Δ) (p' := p') (k' := k') (x' := x') (zM' := zM')
          (c' := inst2 triEnc B' (mbuData p' k' x' zM'))).eqTrans ?_
        have h1' := (congrAp2 remF henc' (.eqRefl _)).eqTrans hrem_A
        have h2' := (congrAp2 remF ((congrAp2 quoF henc' (.eqRefl _)).eqTrans hquo_q) (.eqRefl _)).eqTrans hrem_U
        have h3' := (congrAp2 quoF ((congrAp2 quoF henc' (.eqRefl _)).eqTrans hquo_q) (.eqRefl _)).eqTrans hquo_D
        exact (congrMul ((congrInst2 _ h1' (.eqRefl _)).eqTrans hA_ind)
          (congrMul ((congrInst2 _ h2' (.eqRefl _)).eqTrans hU_ind)
            ((congrInst2 _ h3' (.eqRefl _)).eqTrans hD_ind))).eqTrans
          ((congrMul (.eqRefl one) (one_mul one)).eqTrans (one_mul one))
      have hc_lt' : Δ ⊢[PRAAx] lt (A' + size p' m' m' * (U' + size p' m' t' * D'))
          (size p' (Syn.shift m) (Syn.shift m) * (size p' (Syn.shift m) (Syn.shift t) * size p' (Syn.shift t) (Syn.shift t))) := by
        rw [eM, eT]; exact hc_lt
      exact .andI (lt_congr henc.eqSymm (.eqRefl _) hc_lt')
        (.andI (nz_of_one htri_one) hdec)
    have hretr2 : Γ ⊢[PRAAx] retractsVia triInd (maskedBlockUpperGLInd w M) triDec triEnc
        (size p m m * (size p m t * size p t t)) (size p N N) dL dK dL dL := by
      unfold retractsVia
      ipra_enter [hc, hok] with [hp, h1, hsum_succ]
        using [subst_lt, subst_size, subst_mbuData, subst_inst2, subst_prime_local, subst_le,
          PTm.subst_succ, subst_compSum_local]
      let p' := Syn.shift p; let k' := Syn.shift k; let x' := Syn.shift x; let zM' := Syn.shift zM
      let m' := compSum w k' x'; let t' := inst2 w k' x'; let N' := m' + t'
      let c' : PTm (n + 1) := var 0
      let smm := size p' m' m'; let smt := size p' m' t'
      let A' := rem c' smm; let q := quo c' smm; let U' := rem q smt; let D' := quo q smt
      have eL : Syn.shift dL = mbuData p' k' x' zM' := by
        simp only [dL, p', k', x', zM', shift_eq_subst, subst_mbuData]
      have eM : Syn.shift m = m' := by
        simp only [m, m', k', x', shift_eq_subst, subst_compSum_local]
      have eT : Syn.shift t = t' := by
        simp only [t, t', k', x', shift_eq_subst, subst_inst2]
      have eN : Syn.shift N = N' := by
        simp only [N, m, t, N', m', t', k', x', shift_eq_subst, PTm.subst_add, subst_compSum_local, subst_inst2]
      let Δ := neg (inst2 triInd c' (Syn.shift dL) ≐ zero) ::
        lt c' (size p' (Syn.shift m) (Syn.shift m) * (size p' (Syn.shift m) (Syn.shift t) * size p' (Syn.shift t) (Syn.shift t))) :: List.map Fm.shift Γ
      have h1' : Δ ⊢[PRAAx] le one p' := h1
      have hp' : Δ ⊢[PRAAx] prime p' := hp
      have hc' : Δ ⊢[PRAAx] lt c' (smm * (smt * size p' t' t')) := by
        dsimp only [smm, smt]; rw [← eM, ← eT]; exact hc
      have hA_lt : Δ ⊢[PRAAx] lt A' smm := (div_mod_at (x := c') (eq_succ_pred_of_one_le (size_one_le h1'))).andE₂
      have hq_lt : Δ ⊢[PRAAx] lt q (smt * size p' t' t') :=
        div_lt_of_lt_mul_local hc' (size_one_le h1')
      have hU_lt : Δ ⊢[PRAAx] lt U' smt := (div_mod_at (x := q) (eq_succ_pred_of_one_le (size_one_le h1'))).andE₂
      have hD_lt : Δ ⊢[PRAAx] lt D' (size p' t' t') := div_lt_of_lt_mul_local hq_lt (size_one_le h1')
      have hsum_succ' : Δ ⊢[PRAAx] compSum w (succ k') x' ≐ N' := by
        rw [← eN]; exact hsum_succ
      have ht_nz : Δ ⊢[PRAAx] neg (inst2 (maskedBlockUpperGLInd w M) A' (mbuData p' k' x' zM') *
          (inst2 (rowMaskRectInd (colRowMask w M)) U' (rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM')) *
            inst2 glInd D' (pairT p' t')) ≐ zero) := by
        have hok' : Δ ⊢[PRAAx] neg (inst2 triInd c' (mbuData p' k' x' zM') ≐ zero) := by
          rw [← eL]; exact hok
        exact .impI (hok'.wk.impE ((htri_at (Γ' := _ :: Δ) (p' := p') (k' := k') (x' := x') (zM' := zM') (c' := c')).eqTrans Prf.hyp0))
      have hA_one : Δ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) A' (mbuData p' k' x' zM') ≐ one :=
        .orE (maskedBlockUpperGLInd_cases w M p' k' x' zM' A')
          (.botE _ (ht_nz.wk.impE (mul_eq_zero_of_left Prf.hyp0))) Prf.hyp0
      have hU_one : Δ ⊢[PRAAx] inst2 (rowMaskRectInd (colRowMask w M)) U'
          (rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM')) ≐ one :=
        .orE (rowMaskRectInd_cases_local (colRowMask w M) p' m' t' (colRowMaskData k' k' x' zM') U')
          (.botE _ (ht_nz.wk.impE (mul_eq_zero_of_right (mul_eq_zero_of_left Prf.hyp0)))) Prf.hyp0
      have hD_one : Δ ⊢[PRAAx] inst2 glInd D' (pairT p' t') ≐ one :=
        .orE (glInd_cases p' t' D')
          (.botE _ (ht_nz.wk.impE (mul_eq_zero_of_right (mul_eq_zero_of_right Prf.hyp0)))) Prf.hyp0
      have hA_gl := (maskedBlockUpperGLInd_eq_one_iff_local w M hA_lt).mp hA_one
      have hU_mask := (LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular.rowMaskRectInd_eq_one_iff
        (colRowMask w M) p' m' t' (colRowMaskData k' k' x' zM') U').mp hU_one
      have hD_gl : Δ ⊢[PRAAx] isGL p' t' D' := .andI hD_lt ((glInd_at p' t' D').eqSymm.eqTrans hD_one)
      let T' := triangular p' N' m' t' A' U' D'
      have hT_lt : Δ ⊢[PRAAx] lt T' (size p' N' N') :=
        triangular_lt A' U' D' h1' (.eqRefl N')
      have htb := triangular_blocks h1' (.eqRefl N') hA_lt hU_lt hD_lt
      have hT_gl := (triangular_isGL_iff hp' (.eqRefl N') hA_lt hU_lt hD_lt).mpr (.andI hA_gl.andE₁ hD_gl)
      have hT_mbu : Δ ⊢[PRAAx] isMaskedBlockUpper w M p' (succ k') x' zM' T' :=
        (maskedBlockUpper_succ_iff w M (p := p') (k := k') (x := x') (zM := zM') (N := N') h1' (.eqRefl N') hT_lt).mpr
          (.andI htb.andE₂.andE₁ (.andI (by ipra_rw [htb.andE₁] using [subst_isMaskedBlockUpper]; exact hA_gl.andE₂)
            (by ipra_rw [htb.andE₂.andE₂.andE₁] using [subst_isRowMaskedRect]; exact hU_mask)))
      have hT_gl_k : Δ ⊢[PRAAx] isGL p' (compSum w (succ k') x') T' := by
        ipra_rw [hsum_succ'] using [subst_isGL]
        exact hT_gl
      have hT_ind : Δ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) T' (mbuData p' (succ k') x' zM') ≐ one :=
        (maskedBlockUpperGLInd_eq_one_iff_local w M (lt_congr (.eqRefl _) (by ipra_rw [hsum_succ'.eqSymm] using [subst_size]) hT_lt)).mpr
          (.andI hT_gl_k hT_mbu)
      have hdec_at : Δ ⊢[PRAAx] inst2 triDec c' (Syn.shift dL) ≐ T' := by
        rw [eL]; exact htriDec_at
      have henc_dec : Δ ⊢[PRAAx] inst2 triEnc (inst2 triDec c' (Syn.shift dL)) (Syn.shift dL) ≐ c' := by
        have henc_T : Δ ⊢[PRAAx] inst2 triEnc T' (Syn.shift dL) ≐ A' + smm * (U' + smt * D') := by
          rw [eL]
          exact htriEnc_at.eqTrans (congrAdd htb.andE₁ (congrMul (.eqRefl _)
            (congrAdd htb.andE₂.andE₂.andE₁ (congrMul (.eqRefl _) htb.andE₂.andE₂.andE₂))))
        have hq_eta : Δ ⊢[PRAAx] U' + smt * D' ≐ q :=
          (add_comm _ _).eqTrans (div_mod_at (x := q) (eq_succ_pred_of_one_le (size_one_le h1'))).andE₁.eqSymm
        have hc_eta : Δ ⊢[PRAAx] A' + smm * q ≐ c' :=
          (add_comm _ _).eqTrans (div_mod_at (x := c') (eq_succ_pred_of_one_le (size_one_le h1'))).andE₁.eqSymm
        exact (congrInst2 triEnc hdec_at (.eqRefl _)).eqTrans (henc_T.eqTrans ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) hq_eta)).eqTrans hc_eta))
      have hT_lt' : Δ ⊢[PRAAx] lt T' (size p' (Syn.shift N) (Syn.shift N)) := by
        rw [eN]; exact hT_lt
      have eK : Syn.shift dK = mbuData p' (succ k') x' zM' := by
        simp only [dK, p', k', x', zM', shift_eq_subst, subst_mbuData, PTm.subst_succ]
      have hT_ind' : Δ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) T' (Syn.shift dK) ≐ one := by
        rw [eK]; exact hT_ind
      exact .andI (lt_congr hdec_at.eqSymm (.eqRefl _) hT_lt')
        (.andI (nz_of_one ((congrInst2 _ hdec_at (.eqRefl _)).eqTrans hT_ind')) henc_dec)
    have hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        neg (inst2 (maskedBlockUpperGLInd w M) (var 0) (Syn.shift dK) ≐ zero) ⟶
        ZT.eq ((mbuDiagProdZB w f).val (var 0) (Syn.shift dXF))
              (triProdZB.val (inst2 triEnc (var 0) (Syn.shift dL)) (Syn.shift dXG))) := by
      ipra_enter [hB, hok] with [h1, hsum_succ] using [subst_lt, subst_size, subst_mbuData,
        subst_inst2, ZT.subst_eq, ZB.subst_val, subst_le,
        PTm.subst_succ, PTm.subst_add, subst_compSum_local]
      let p' := Syn.shift p; let k' := Syn.shift k; let x' := Syn.shift x; let zf' := Syn.shift zf
      let zM' := Syn.shift zM
      let m' := compSum w k' x'; let t' := inst2 w k' x'; let N' := m' + t'
      let B' : PTm (n + 1) := var 0
      have eK : Syn.shift dK = mbuData p' (succ k') x' zM' := by
        simp only [dK, p', k', x', zM', shift_eq_subst, subst_mbuData, PTm.subst_succ]
      have eL : Syn.shift dL = mbuData p' k' x' zM' := by
        simp only [dL, p', k', x', zM', shift_eq_subst, subst_mbuData]
      have eN : Syn.shift N = N' := by
        simp only [N, m, t, N', m', t', k', x', shift_eq_subst, PTm.subst_add, subst_compSum_local, subst_inst2]
      let Δ := neg (inst2 (maskedBlockUpperGLInd w M) B' (Syn.shift dK) ≐ zero) ::
        lt B' (size p' (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
      have hok' : Δ ⊢[PRAAx] neg (inst2 (maskedBlockUpperGLInd w M) B' (mbuData p' (succ k') x' zM') ≐ zero) := by
        rw [← eK]; exact hok
      have hB' : Δ ⊢[PRAAx] lt B' (size p' N' N') := by
        rw [← eN]; exact hB
      have hsum_succ' : Δ ⊢[PRAAx] compSum w (succ k') x' ≐ N' := by
        rw [← eN]; exact hsum_succ
      have hB_one : Δ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) B' (mbuData p' (succ k') x' zM') ≐ one :=
        Prf.orE (maskedBlockUpperGLInd_cases w M p' (succ k') x' zM' B')
          (.botE _ (hok'.wk.impE Prf.hyp0)) Prf.hyp0
      have hsz_k : Δ ⊢[PRAAx] size p' N' N' ≐ size p' (compSum w (succ k') x') (compSum w (succ k') x') := by
        ipra_rw [hsum_succ'.eqSymm] using [subst_size]
      have hB_mbu := (maskedBlockUpperGLInd_eq_one_iff_local w M (lt_congr (.eqRefl B') hsz_k hB')).mp hB_one
      let A' := topLeftBlock p' N' m' t' B'
      let U' := topRightBlock p' N' m' t' B'
      let D' := botRightBlock p' N' m' t' B'
      have hsp := (maskedBlockUpper_succ_iff w M h1 (.eqRefl N') hB').mp hB_mbu.andE₂
      have hhp := horizontal_parts h1 (.eqRefl N') hB'
      have hvpL := vertical_parts h1 (.eqRefl N') hhp.andE₁
      have hvpR := vertical_parts h1 (.eqRefl N') hhp.andE₂.andE₁
      have hA_lt : Δ ⊢[PRAAx] lt A' (size p' m' m') := upperPart_lt m' t' m' (rem B' (size p' N' m')) h1
      have hU_lt : Δ ⊢[PRAAx] lt U' (size p' m' t') := upperPart_lt m' t' t' (quo B' (size p' N' m')) h1
      have hD_lt : Δ ⊢[PRAAx] lt D' (size p' t' t') := lowerPart_lt m' t' t' (quo B' (size p' N' m')) h1
      have hB_tri : Δ ⊢[PRAAx] B' ≐ triangular p' N' m' t' A' U' D' :=
        (blockUpper2_iff_triangular h1 (.eqRefl N') hB').2 hsp.andE₁
      have hprod : Δ ⊢[PRAAx] ZT.eq
          ((mbuDiagProdZB w f).val (triangular p' N' m' t' A' U' D') (pairT (pairT p' (succ k')) (pairT x' zf')))
          ((mbuDiagProdZB w f).val A' (pairT (pairT p' k') (pairT x' zf')) * f.val D' (pairT k' zf')) :=
        mbuDiagProdZB_triangular_succ w f (p := p') (k := k') (x := x') (zf := zf') h1 hA_lt hU_lt hD_lt
      have henc : Δ ⊢[PRAAx] inst2 triEnc B' (Syn.shift dL) ≐ A' + size p' m' m' * (U' + size p' m' t' * D') := by
        rw [eL]; exact htriEnc_at
      have hrem_A : Δ ⊢[PRAAx] rem (inst2 triEnc B' (Syn.shift dL)) (size p' m' m') ≐ A' :=
        (congrAp2 remF henc (.eqRefl _)).eqTrans (pair_rem_local hA_lt)
      have hquo_D : Δ ⊢[PRAAx] quo (quo (inst2 triEnc B' (Syn.shift dL)) (size p' m' m')) (size p' m' t') ≐ D' :=
        (congrAp2 quoF ((congrAp2 quoF henc (.eqRefl _)).eqTrans (pair_quo_local hA_lt)) (.eqRefl _)).eqTrans (pair_quo_local hU_lt)
      have hRHS_eq : Δ ⊢[PRAAx] ZT.eq
          (triProdZB.val (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dXG))
          ((mbuDiagProdZB w f).val (rem (inst2 triEnc B' (Syn.shift dL)) (size p' m' m'))
              (pairT (pairT p' k') (pairT x' zf')) *
            f.val (quo (quo (inst2 triEnc B' (Syn.shift dL)) (size p' m' m')) (size p' m' t')) (pairT k' zf')) := by
        let dX : PTm (n + 1) := Syn.shift dXG
        let cE : PTm (n + 1) := inst2 triEnc B' (Syn.shift dL)
        let dP := fstT (fstT (fstT dX))
        let dK' := sndT (fstT (fstT dX))
        let dX' := fstT (sndT (fstT dX))
        let dZf := sndT (sndT (fstT dX))
        let dm := compSum w dK' dX'
        let dt := inst2 w dK' dX'
        let dA := rem cE (size dP dm dm)
        let dD := quo (quo cE (size dP dm dm)) (size dP dm dt)
        have hfst : Δ ⊢[PRAAx] fstT dX ≐ pairT (pairT p' k') (pairT x' zf') := by
          dsimp only [dX, dXG, p', k', x', zf']
          simp only [shift_eq_subst, subst_pairT]
          exact fst_pair _ _
        have hpk : Δ ⊢[PRAAx] fstT (fstT dX) ≐ pairT p' k' := (fst_congr hfst).eqTrans (fst_pair _ _)
        have hxz : Δ ⊢[PRAAx] sndT (fstT dX) ≐ pairT x' zf' := (snd_congr hfst).eqTrans (snd_pair _ _)
        have hp_e : Δ ⊢[PRAAx] dP ≐ p' := (fst_congr hpk).eqTrans (fst_pair _ _)
        have hk_e : Δ ⊢[PRAAx] dK' ≐ k' := (snd_congr hpk).eqTrans (snd_pair _ _)
        have hx_e : Δ ⊢[PRAAx] dX' ≐ x' := (fst_congr hxz).eqTrans (fst_pair _ _)
        have hzf_e : Δ ⊢[PRAAx] dZf ≐ zf' := (snd_congr hxz).eqTrans (snd_pair _ _)
        have hm_e : Δ ⊢[PRAAx] dm ≐ m' := by
          dsimp only [dm, m']; ipra_rw [hk_e, hx_e] using [subst_compSum_local]
        have ht_e : Δ ⊢[PRAAx] dt ≐ t' := congrInst2 w hk_e hx_e
        have hsmm_e : Δ ⊢[PRAAx] size dP dm dm ≐ size p' m' m' := by
          dsimp only [dP, dm, m']; ipra_rw [hp_e, hm_e] using [subst_size]
        have hsmt_e : Δ ⊢[PRAAx] size dP dm dt ≐ size p' m' t' := by
          dsimp only [dP, dm, dt, m', t']; ipra_rw [hp_e, hm_e, ht_e] using [subst_size]
        have hdA_e : Δ ⊢[PRAAx] dA ≐ rem cE (size p' m' m') := congrAp2 remF (.eqRefl _) hsmm_e
        have hdD_e : Δ ⊢[PRAAx] dD ≐ quo (quo cE (size p' m' m')) (size p' m' t') :=
          congrAp2 quoF (congrAp2 quoF (.eqRefl _) hsmm_e) hsmt_e
        have hpair1 : Δ ⊢[PRAAx] pairT (pairT dP dK') (pairT dX' dZf) ≐ pairT (pairT p' k') (pairT x' zf') :=
          pair_congr (pair_congr hp_e hk_e) (pair_congr hx_e hzf_e)
        have hpair2 : Δ ⊢[PRAAx] pairT dK' dZf ≐ pairT k' zf' := pair_congr hk_e hzf_e
        have hs : triProdZB.val cE dX =
            (mbuDiagProdZB w f).val dA (pairT (pairT dP dK') (pairT dX' dZf)) * f.val dD (pairT dK' dZf) := by
          let bP : PTm 2 := fstT (fstT (fstT (var 1)))
          let bK : PTm 2 := sndT (fstT (fstT (var 1)))
          let bX : PTm 2 := fstT (sndT (fstT (var 1)))
          let bZf : PTm 2 := sndT (sndT (fstT (var 1)))
          let bm : PTm 2 := compSum w bK bX
          let bt : PTm 2 := inst2 w bK bX
          let bA : PTm 2 := rem (var 0) (size bP bm bm)
          let bD : PTm 2 := quo (quo (var 0) (size bP bm bm)) (size bP bm bt)
          let vL : ZT 2 := (mbuDiagProdZB w f).val bA (pairT (pairT bP bK) (pairT bX bZf))
          let vR : ZT 2 := f.val bD (pairT bK bZf)
          have hdef : triProdZB.val cE dX = ZT.subst ![cE, dX] (vL * vR) := by
            apply zt_ext <;> rfl
          rw [hdef, ZT.subst_mul]
          apply zt_ext <;> simp only [vL, vR, bP, bK, bX, bZf, bm, bt, bA, bD,
            dP, dK', dX', dZf, dm, dt, dA, dD,
            ZT.subst, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
            subst_size, subst_compSum_local, subst_rem_local, subst_quo_local,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1_eq : Δ ⊢[PRAAx] ZT.eq
            ((mbuDiagProdZB w f).val dA (pairT (pairT dP dK') (pairT dX' dZf)))
            ((mbuDiagProdZB w f).val (rem cE (size p' m' m')) (pairT (pairT p' k') (pairT x' zf'))) :=
          ZT.derive (by
            simp only [ZB.toZ_val]
            rw [natEq (congrInst2 _ hdA_e hpair1), natEq (congrInst2 _ hdA_e hpair1)])
        have h2_eq : Δ ⊢[PRAAx] ZT.eq (f.val dD (pairT dK' dZf)) (f.val (quo (quo cE (size p' m' m')) (size p' m' t')) (pairT k' zf')) :=
          ZT.derive (by
            simp only [ZB.toZ_val]
            rw [natEq (congrInst2 _ hdD_e hpair2), natEq (congrInst2 _ hdD_e hpair2)])
        rw [show triProdZB.val (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dXG) = triProdZB.val cE dX from rfl, hs]
        exact zt_mul_congr h1_eq h2_eq
      apply ZT.derive
      have hLHS : ZT.toZ Δ ((mbuDiagProdZB w f).val B' (Syn.shift dXF)) =
          ZT.toZ Δ ((mbuDiagProdZB w f).val (triangular p' N' m' t' A' U' D') (Syn.shift dXF)) := by
        simp only [ZB.toZ_val]
        rw [natEq (congrInst2 _ hB_tri (.eqRefl _)), natEq (congrInst2 _ hB_tri (.eqRefl _))]
      have hXF_e : Syn.shift dXF = pairT (pairT p' (succ k')) (pairT x' zf') := by
        simp only [dXF, p', k', x', zf', shift_eq_subst, subst_pairT, PTm.subst_succ]
      change ZT.toZ Δ ((mbuDiagProdZB w f).val B' (Syn.shift dXF)) =
        ZT.toZ Δ (triProdZB.val (inst2 triEnc B' (Syn.shift dL)) (Syn.shift dXG))
      rw [hLHS, hXF_e, ZT.toZ_eq hprod, ZT.toZ_eq hRHS_eq, ZT.toZ_mul, ZT.toZ_mul]
      simp only [ZB.toZ_val]
      rw [natEq (congrInst2 _ hrem_A (.eqRefl _)), natEq (congrInst2 _ hrem_A (.eqRefl _)),
          natEq (congrInst2 _ hquo_D (.eqRefl _)), natEq (congrInst2 _ hquo_D (.eqRefl _))]
    have hfss := filtered_signed_sum_eq hretr1 hretr2 hval
    refine zt_eq_trans ?_ hfss
    apply ZT.derive
    refine ZB.toZ_sum_congr _ _ _ _ _ ?_
    ipra_enter [_hB] using [ZT.subst_eq, ZB.subst_val, subst_inst2, subst_sg_local, subst_mbuData]
    have hsg := sg_of_bool_eq (maskedBlockUpperGLInd_cases (Γ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ)
      w M (Syn.shift p) (Syn.shift (succ k)) (Syn.shift x) (Syn.shift zM) (var 0))
    exact zt_eq_trans (indScaleZB_val' _ _ _ _ _)
      (zt_eq_trans (zt_mul_congr (ZT.derive (by
        simp only [ZT.toZ_ofNat, inst2_sgB]
        rw [show Syn.subst (fun i => var i.succ) dK =
            mbuData (Syn.shift p) (Syn.shift (succ k)) (Syn.shift x) (Syn.shift zM) from by
          simp only [dK, shift_eq_subst, subst_mbuData]]
        exact natEq hsg.eqSymm)) zt_eq_refl)
        (zt_eq_symm (indScaleZB_val' _ _ _ _ _)))
  have hfact : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (sgB triInd) triProdZB).sum
        (size p m m * (size p m t * size p t t)) (pairT dL dXG))
      (ZT.ofNat (rank (rowMaskRectInd (colRowMask w M)) (size p m t) uData) *
        ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p m m) (pairT dL (pairT (pairT p k) (pairT x zf))) *
        (indScaleZB glInd f).sum
          (size p t t) (pairT (pairT p t) (pairT k zf)))) := by
    let uZB : ZB := ZB.ofNat (sgB (rowMaskRectInd (colRowMask w M)))
    let aZB : ZB := indScaleZB (sgB (maskedBlockUpperGLInd w M)) (mbuDiagProdZB w f)
    let dZB : ZB := indScaleZB (sgB glInd) f
    have hud := LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.sum_eq uZB dZB (size p m t) (size p t t) uData (pairT (pairT p t) (pairT k zf))
      (eq_succ_pred_of_one_le (size_one_le h1))
    have haud := LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.sum_eq aZB (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB)
      (size p m m) (size p m t * size p t t)
      (pairT dL (pairT (pairT p k) (pairT x zf)))
      (pairT (size p m t) (pairT uData (pairT (pairT p t) (pairT k zf))))
      (eq_succ_pred_of_one_le (size_one_le h1))
    have hpt : Γ ⊢[PRAAx] ZT.eq
        ((indScaleZB (sgB triInd) triProdZB).sum
          (size p m m * (size p m t * size p t t)) (pairT dL dXG))
        ((LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body aZB (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB)).sum
          ((size p m t * size p t t) * size p m m)
          (pairT (size p m m) (pairT (pairT dL (pairT (pairT p k) (pairT x zf)))
            (pairT (size p m t) (pairT uData (pairT (pairT p t) (pairT k zf))))))) := by
      have hcomm : Γ ⊢[PRAAx] size p m m * (size p m t * size p t t) ≐ (size p m t * size p t t) * size p m m := mul_comm _ _
      apply ZT.derive
      simp only [ZB.toZ_sum]
      rw [natEq (congrAp2 _ hcomm (.eqRefl _)), natEq (congrAp2 _ hcomm (.eqRefl _))]
      refine ZB.toZ_sum_congr _ _ _ _ _ ?_
      ipra_enter [_hc] using [ZT.subst_eq, ZB.subst_val, subst_size, subst_mbuData, subst_inst2]
      let p' := Syn.shift p; let k' := Syn.shift k; let x' := Syn.shift x; let zM' := Syn.shift zM
      let m' := Syn.shift m; let t' := Syn.shift t; let zf' := Syn.shift zf
      let c' : PTm (n + 1) := var 0
      let smm := size p' m' m'; let smt := size p' m' t'
      let A' := rem c' smm; let q := quo c' smm; let U' := rem q smt; let D' := quo q smt
      let Δc := lt (var 0) (size p' m' t' * size p' t' t' * size p' m' m') :: List.map Fm.shift Γ
      have eL : Syn.shift dL = mbuData p' k' x' zM' := by
        simp only [dL, p', k', x', zM', shift_eq_subst, subst_mbuData]
      have eM : m' = compSum w k' x' := by
        simp only [m, m', k', x', shift_eq_subst, subst_compSum_local]
      have eT : t' = inst2 w k' x' := by
        simp only [t, t', k', x', shift_eq_subst, subst_inst2]
      have hl1 := indScaleZB_val' (Γ := Δc) (sgB triInd) triProdZB c' (Syn.shift dL) (Syn.shift dXG)
      have hb1 := LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body_at (Γ := Δc) aZB (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB) c' smm
        (pairT (Syn.shift dL) (pairT (pairT p' k') (pairT x' zf')))
        (pairT smt (pairT (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf'))))
      have hb2 := LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body_at (Γ := Δc) uZB dZB q smt (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf'))
      have ha1 := indScaleZB_val' (Γ := Δc) (sgB (maskedBlockUpperGLInd w M)) (mbuDiagProdZB w f) A'
        (Syn.shift dL) (pairT (pairT p' k') (pairT x' zf'))
      have hd1 := indScaleZB_val' (Γ := Δc) (sgB glInd) f D' (pairT p' t') (pairT k' zf')
      have htri_c : Δc ⊢[PRAAx] inst2 triInd c' (Syn.shift dL) ≐
          inst2 (maskedBlockUpperGLInd w M) A' (Syn.shift dL) *
            (inst2 (rowMaskRectInd (colRowMask w M)) U' (Syn.shift uData) *
              inst2 glInd D' (pairT p' t')) := by
        have eu : Syn.shift uData = rowMaskRectData p' m' t' (colRowMaskData k' k' x' zM') := by
          simp only [uData, p', m', t', k', x', zM', shift_eq_subst, subst_rowMaskRectData, subst_colRowMaskData]
        rw [eL, eu]; simpa only [← eM, ← eT] using (htri_at (Γ' := Δc) (p' := p') (k' := k') (x' := x') (zM' := zM') (c' := c'))
      have hsg_mul : ∀ {a b c : PTm (n + 1)},
          Δc ⊢[PRAAx] sg (a * (b * c)) ≐ sg a * (sg b * sg c) := by
        intro a b c; exact (sg_mul_sg a (b * c)).eqTrans (congrMul (.eqRefl _) (sg_mul_sg b c))
      have htp : Δc ⊢[PRAAx] ZT.eq (triProdZB.val c' (Syn.shift dXG))
          ((mbuDiagProdZB w f).val A' (pairT (pairT p' k') (pairT x' zf')) * f.val D' (pairT k' zf')) := by
        let dX : PTm (n + 1) := Syn.shift dXG
        let dP := fstT (fstT (fstT dX)); let dK' := sndT (fstT (fstT dX))
        let dX' := fstT (sndT (fstT dX)); let dZf := sndT (sndT (fstT dX))
        let dm := compSum w dK' dX'; let dt := inst2 w dK' dX'
        let dA := rem c' (size dP dm dm); let dD := quo (quo c' (size dP dm dm)) (size dP dm dt)
        have hfst : Δc ⊢[PRAAx] fstT dX ≐ pairT (pairT p' k') (pairT x' zf') := by
          dsimp only [dX, dXG, p', k', x', zf']; simp only [shift_eq_subst, subst_pairT]; exact fst_pair _ _
        have hpk : Δc ⊢[PRAAx] fstT (fstT dX) ≐ pairT p' k' := (fst_congr hfst).eqTrans (fst_pair _ _)
        have hxz : Δc ⊢[PRAAx] sndT (fstT dX) ≐ pairT x' zf' := (snd_congr hfst).eqTrans (snd_pair _ _)
        have hp_e : Δc ⊢[PRAAx] dP ≐ p' := (fst_congr hpk).eqTrans (fst_pair _ _)
        have hk_e : Δc ⊢[PRAAx] dK' ≐ k' := (snd_congr hpk).eqTrans (snd_pair _ _)
        have hx_e : Δc ⊢[PRAAx] dX' ≐ x' := (fst_congr hxz).eqTrans (fst_pair _ _)
        have hzf_e : Δc ⊢[PRAAx] dZf ≐ zf' := (snd_congr hxz).eqTrans (snd_pair _ _)
        have hm_e : Δc ⊢[PRAAx] dm ≐ m' := by
          rw [eM]; dsimp only [dm]; ipra_rw [hk_e, hx_e] using [subst_compSum_local]
        have ht_e : Δc ⊢[PRAAx] dt ≐ t' := by
          rw [eT]; exact congrInst2 w hk_e hx_e
        have hsmm_e : Δc ⊢[PRAAx] size dP dm dm ≐ smm := by
          dsimp only [smm]; ipra_rw [hp_e, hm_e] using [subst_size]
        have hsmt_e : Δc ⊢[PRAAx] size dP dm dt ≐ smt := by
          dsimp only [smt]; ipra_rw [hp_e, hm_e, ht_e] using [subst_size]
        have hdA_e : Δc ⊢[PRAAx] dA ≐ A' := congrAp2 remF (.eqRefl c') hsmm_e
        have hdD_e : Δc ⊢[PRAAx] dD ≐ D' := congrAp2 quoF (congrAp2 quoF (.eqRefl c') hsmm_e) hsmt_e
        have hpair1 : Δc ⊢[PRAAx] pairT (pairT dP dK') (pairT dX' dZf) ≐ pairT (pairT p' k') (pairT x' zf') :=
          pair_congr (pair_congr hp_e hk_e) (pair_congr hx_e hzf_e)
        have hpair2 : Δc ⊢[PRAAx] pairT dK' dZf ≐ pairT k' zf' := pair_congr hk_e hzf_e
        have hs : triProdZB.val c' dX =
            (mbuDiagProdZB w f).val dA (pairT (pairT dP dK') (pairT dX' dZf)) * f.val dD (pairT dK' dZf) := by
          let bP : PTm 2 := fstT (fstT (fstT (var 1))); let bK : PTm 2 := sndT (fstT (fstT (var 1)))
          let bX : PTm 2 := fstT (sndT (fstT (var 1))); let bZf : PTm 2 := sndT (sndT (fstT (var 1)))
          let bm : PTm 2 := compSum w bK bX; let bt : PTm 2 := inst2 w bK bX
          let bA : PTm 2 := rem (var 0) (size bP bm bm); let bD : PTm 2 := quo (quo (var 0) (size bP bm bm)) (size bP bm bt)
          let vL : ZT 2 := (mbuDiagProdZB w f).val bA (pairT (pairT bP bK) (pairT bX bZf))
          let vR : ZT 2 := f.val bD (pairT bK bZf)
          have hdef : triProdZB.val c' dX = ZT.subst ![c', dX] (vL * vR) := by apply zt_ext <;> rfl
          rw [hdef, ZT.subst_mul]
          apply zt_ext <;> simp only [vL, vR, bP, bK, bX, bZf, bm, bt, bA, bD,
            dP, dK', dX', dZf, dm, dt, dA, dD,
            ZT.subst, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
            subst_size, subst_compSum_local, subst_rem_local, subst_quo_local,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show triProdZB.val c' (Syn.shift dXG) = triProdZB.val c' dX from rfl, hs]
        exact zt_mul_congr
          (ZT.derive (by simp only [ZB.toZ_val]; rw [natEq (congrInst2 _ hdA_e hpair1), natEq (congrInst2 _ hdA_e hpair1)]))
          (ZT.derive (by simp only [ZB.toZ_val]; rw [natEq (congrInst2 _ hdD_e hpair2), natEq (congrInst2 _ hdD_e hpair2)]))
      have hb1_eq : Δc ⊢[PRAAx] ZT.eq
          ((LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body aZB
              (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB)).val c'
            (pairT smm (pairT (pairT (Syn.shift dL) (pairT (pairT p' k') (pairT x' zf')))
              (pairT smt (pairT (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf')))))))
          (aZB.val A' (pairT (Syn.shift dL) (pairT (pairT p' k') (pairT x' zf'))) *
            (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB).val q
              (pairT smt (pairT (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf'))))) :=
        ZT.derive (by simp only [ZT.toZ]; rw [natEq hb1.andE₁, natEq hb1.andE₂])
      have hb2_eq : Δc ⊢[PRAAx] ZT.eq
          ((LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB).val q
            (pairT smt (pairT (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf')))))
          (uZB.val U' (Syn.shift uData) * dZB.val D' (pairT (pairT p' t') (pairT k' zf'))) :=
        ZT.derive (by simp only [ZT.toZ]; rw [natEq hb2.andE₁, natEq hb2.andE₂])
      apply ZT.derive
      change ZT.toZ Δc ((indScaleZB (sgB triInd) triProdZB).val c' (pairT (Syn.shift dL) (Syn.shift dXG))) =
        ZT.toZ Δc ((LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body aZB
            (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB)).val c'
          (pairT smm (pairT (pairT (Syn.shift dL) (pairT (pairT p' k') (pairT x' zf')))
            (pairT smt (pairT (Syn.shift uData) (pairT (pairT p' t') (pairT k' zf')))))))
      rw [ZT.toZ_eq hl1, ZT.toZ_mul, ZT.toZ_ofNat, inst2_sgB, natEq (sg_congr htri_c), natEq hsg_mul,
          ZT.toZ_eq htp, ZT.toZ_mul, ZT.toZ_eq hb1_eq, ZT.toZ_mul, ZT.toZ_eq hb2_eq,
          ZT.toZ_mul, ZT.toZ_eq ha1, ZT.toZ_eq hd1, ZT.toZ_mul, ZT.toZ_mul,
          ZT.toZ_ofNat, ZT.toZ_ofNat, inst2_sgB, inst2_sgB]
      simp only [uZB, ZB.ofNat, ZB.toZ_val, inst2_sgB,
        show inst2 zero U' (Syn.shift uData) = zero from PTm.subst_zero _,
        Q.mk_zero, map_zero, sub_zero, Q.mk_mul, map_mul]
      ring
    have hu_eq : ZT.toZ Γ (uZB.sum (size p m t) uData) =
        ZT.toZ Γ (ZT.ofNat (rank (rowMaskRectInd (colRowMask w M)) (size p m t) uData)) := by
      have hz0 : Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) (size p m t) uData ≐ zero := by
        have haux : ∀ (Δ : List (Fm PTm n)) (M' x' : PTm n),
            Δ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) M' x' ≐ zero := by
          intro Δ M' x'
          ipra_induct M' using [subst_ap2]
          · exact sum_zero (zero : PTm 2) x'
          · exact (sum_succ (zero : PTm 2) (var 0) (Syn.shift x')).eqTrans
              ((congrAdd Prf.hyp0 (by rw [PTm.subst_zero]; exact .eqRefl zero)).eqTrans (add_zero zero))
        exact haux Γ (size p m t) uData
      simp only [uZB, ZB.toZ_sum, ZB.ofNat, ZT.toZ_ofNat]
      rw [natEq hz0, Q.mk_zero, map_zero, sub_zero]
    have ha_eq : ZT.toZ Γ (aZB.sum (size p m m) (pairT dL (pairT (pairT p k) (pairT x zf)))) =
        ZT.toZ Γ ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p m m) (pairT dL (pairT (pairT p k) (pairT x zf)))) := by
      refine ZB.toZ_sum_congr _ _ _ _ _ ?_
      ipra_enter [_hA] using [ZT.subst_eq, ZB.subst_val, subst_inst2, subst_sg_local, subst_mbuData]
      let ΔA := lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift m)) :: List.map Fm.shift Γ
      have hsg := sg_of_bool_eq (maskedBlockUpperGLInd_cases (Γ := ΔA) w M
        (Syn.shift p) (Syn.shift k) (Syn.shift x) (Syn.shift zM) (var 0))
      exact zt_eq_trans (indScaleZB_val' (Γ := ΔA) _ _ _ _ _)
        (zt_eq_trans (zt_mul_congr (ZT.derive (by
          simp only [ZT.toZ_ofNat, inst2_sgB]
          rw [show Syn.subst (fun i => var i.succ) dL = mbuData (Syn.shift p) (Syn.shift k) (Syn.shift x) (Syn.shift zM) from by
            simp only [dL, shift_eq_subst, subst_mbuData]]
          exact natEq hsg)) zt_eq_refl)
          (zt_eq_symm (indScaleZB_val' (Γ := ΔA) _ _ _ _ _)))
    have hd_eq : ZT.toZ Γ (dZB.sum (size p t t) (pairT (pairT p t) (pairT k zf))) =
        ZT.toZ Γ ((indScaleZB glInd f).sum (size p t t) (pairT (pairT p t) (pairT k zf))) := by
      refine ZB.toZ_sum_congr _ _ _ _ _ ?_
      ipra_enter [_hD] using [ZT.subst_eq, ZB.subst_val, subst_inst2, subst_sg_local]
      let ΔD := lt (var 0) (size (Syn.shift p) (Syn.shift t) (Syn.shift t)) :: List.map Fm.shift Γ
      have hsg := sg_of_bool_eq (glInd_cases (Γ := ΔD) (Syn.shift p) (Syn.shift t) (var 0))
      exact zt_eq_trans (indScaleZB_val' (Γ := ΔD) _ _ _ _ _)
        (zt_eq_trans (zt_mul_congr (ZT.derive (by
          simp only [ZT.toZ_ofNat, inst2_sgB]
          exact natEq hsg)) zt_eq_refl)
          (zt_eq_symm (indScaleZB_val' (Γ := ΔD) _ _ _ _ _)))
    apply ZT.derive
    rw [ZT.toZ_eq hpt, haud]
    let sb := LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct.body uZB dZB
    let p_sb := pairT (size p m t) (pairT uData (pairT (pairT p t) (pairT k zf)))
    rw [show ZT.toZ Γ (sb.sum (size p m t * size p t t) p_sb) =
          ZT.toZ Γ (sb.sum (size p t t * size p m t) p_sb) from by
      simp only [ZB.toZ_sum]
      rw [natEq (congrAp2 (sumF sb.pos) (mul_comm _ _) (.eqRefl _)),
          natEq (congrAp2 (sumF sb.neg) (mul_comm _ _) (.eqRefl _))]]
    rw [hud, hu_eq, ha_eq, hd_eq, ZT.toZ_mul, ZT.toZ_mul]
    ring
  have hrect : Γ ⊢[PRAAx]
      rank (rowMaskRectInd (colRowMask w M)) (size p m t) uData ≐
      pw p (maskedColRows w M k x zM * t) :=
    (rowMaskRect_card (colRowMask w M) (t := t) hp.andE₁ hrow_bool).eqTrans
      (congrAp2 powF (congrMul (sum_colRowMask_eq_maskedColRows w M k k x zM) (.eqRefl t)) (.eqRefl p))
  have hlhs_sz : Γ ⊢[PRAAx]
      size p (compSum w (succ k) x) (compSum w (succ k) x) ≐ size p N N := by
    ipra_rw [hsum_succ] using [subst_size]
  apply ZT.derive
  simp only [ZB.toZ_sum]
  rw [natEq (congrAp2 _ hlhs_sz (.eqRefl _)), natEq (congrAp2 _ hlhs_sz (.eqRefl _))]
  exact (ZT.toZ_eq hreidx).trans ((ZT.toZ_eq hfact).trans (by
    dsimp only [dL]
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq hrect]))

private theorem maskedBlockUpper_diag_prod_sum_upto (w M : PTm 2) (f : ZB)
    {p K k x zM zf : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M K zM) :
    Γ ⊢[PRAAx] le k K ⟶
      ZT.eq
        ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p (compSum w k x) (compSum w k x))
          (pairT (mbuData p k x zM) (pairT (pairT p k) (pairT x zf))))
        (ZT.ofNat (pw p (maskedUpperArea w M k x zM)) *
          zprod (glBlockSumZB w f) k (pairT (pairT p x) zf)) := by
  have h1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  ipra_induct k using [subst_le, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_sum,
    subst_size, subst_compSum_local, subst_mbuData, subst_pairT, subst_maskedUpperArea, subst_zprod,
    subst_pw_local]
  · refine .impI ?_
    have hsz : le zero K :: Γ ⊢[PRAAx] size p (compSum w zero x) (compSum w zero x) ≐ one := by
      have hc0 : le zero K :: Γ ⊢[PRAAx] compSum w zero x ≐ zero := sum_zero w x
      ipra_rw [hc0] using [subst_size]
      exact (congrAp2 powF (.eqRefl zero) (.eqRefl _)).eqTrans (pw_zero _)
    have harea0 : le zero K :: Γ ⊢[PRAAx] maskedUpperArea w M zero x zM ≐ zero :=
      sum_zero (maskedUpperAreaStep w M) (pairT x zM)
    have hprod0 := zprod_zero (Γ := le zero K :: Γ) (glBlockSumZB w f) (pairT (pairT p x) zf)
    have hbase := indScaleZB_val' (Γ := le zero K :: Γ) (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f) zero
      (mbuData p zero x zM) (pairT (pairT p zero) (pairT x zf))
    have hdp0 := zt_eq_trans (mbuDiagProdZB_val (Γ := le zero K :: Γ) w f p zero x zf zero)
      (zprod_zero (mbuDiagFactorZB w f) _)
    -- `maskedBlockUpperGLInd` at `k = 0, A = 0` is `1`.
    have hgl0 : le zero K :: Γ ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w M) zero (mbuData p zero x zM) ≐ one := by
      have hb0 : le zero K :: Γ ⊢[PRAAx] isBoolBlockMask M zero zM := by
        unfold isBoolBlockMask
        ipra_enter [ha, _hb, _hab] using [subst_lt]
        exact lt_zero_absurd _ ha
      have hc0 := maskedBlockUpper_gl_card w M (x := x) hp.wk hb0
      have h0_sz : le zero K :: Γ ⊢[PRAAx] size p (compSum w zero x) (compSum w zero x) ≐ one := hsz
      have h0_rhs : le zero K :: Γ ⊢[PRAAx] pw p (maskedUpperArea w M zero x zM) * compProdGLOrder w p zero x ≐ one :=
        (congrMul ((congrAp2 powF harea0 (.eqRefl p)).eqTrans (pw_zero p))
          (prod_zero _ _)).eqTrans (one_mul one)
      have hr1 : le zero K :: Γ ⊢[PRAAx] sg (inst2 (maskedBlockUpperGLInd w M) zero (mbuData p zero x zM)) ≐ one := by
        have hstep : le zero K :: Γ ⊢[PRAAx] rank (maskedBlockUpperGLInd w M) (size p (compSum w zero x) (compSum w zero x)) (mbuData p zero x zM) ≐
            sg (inst2 (maskedBlockUpperGLInd w M) zero (mbuData p zero x zM)) := by
          unfold rank
          exact (congrAp2 _ h0_sz (.eqRefl _)).eqTrans
            ((sum_succ _ zero _).eqTrans ((congrAdd (sum_zero _ _) (by
              change _ ⊢[PRAAx] inst2 (sgB (maskedBlockUpperGLInd w M)) zero (mbuData p zero x zM) ≐ _
              rw [inst2_sgB]; exact .eqRefl _)).eqTrans (zero_add _)))
        exact hstep.eqSymm.eqTrans (hc0.eqTrans h0_rhs)
      exact (sg_of_bool_eq (maskedBlockUpperGLInd_cases w M p zero x zM zero)).eqSymm.eqTrans hr1
    apply ZT.derive
    simp only [ZB.toZ_sum]
    rw [natEq (congrAp2 _ hsz (.eqRefl _)), natEq (congrAp2 _ hsz (.eqRefl _))]
    let p0 := pairT (mbuData p zero x zM) (pairT (pairT p zero) (pairT x zf))
    let f0 := indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)
    have hsp : le zero K :: Γ ⊢[PRAAx] ap2 (sumF f0.pos) (succ zero) p0 ≐ (f0.val zero p0).pos :=
      (sum_succ f0.pos zero p0).eqTrans ((congrAdd (sum_zero f0.pos p0) (.eqRefl _)).eqTrans (zero_add _))
    have hsn : le zero K :: Γ ⊢[PRAAx] ap2 (sumF f0.neg) (succ zero) p0 ≐ (f0.val zero p0).neg :=
      (sum_succ f0.neg zero p0).eqTrans ((congrAdd (sum_zero f0.neg p0) (.eqRefl _)).eqTrans (zero_add _))
    rw [natEq hsp, natEq hsn]
    change ZT.toZ (le zero K :: Γ) (f0.val zero p0) = _
    rw [ZT.toZ_eq hbase, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_eq hdp0, ZT.toZ_ofNat,
        ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_eq hprod0, ZT.toZ_ofNat,
        natEq (congrAp2 powF harea0 (.eqRefl _)), natEq (pw_zero _), natEq hgl0]
  · ipra_step [ih] with [hp, h1, hbool] using [subst_le, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat,
      ZB.subst_sum, subst_size, subst_compSum_local, subst_mbuData, subst_pairT,
      subst_maskedUpperArea, subst_zprod, subst_pw_local]
    ipra_scope k' sh Δ shifting [p, K, x, zM, zf]
    refine .impI ?_
    let Δs := le (succ k') K' :: Δ
    have hk_le : Δs ⊢[PRAAx] le k' K' := le_trans (le_succ_self k') Prf.hyp0
    have hlt_K : Δs ⊢[PRAAx] lt k' K' := Prf.hyp0
    have ih' : Δs ⊢[PRAAx] ZT.eq
        ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p' (compSum w k' x') (compSum w k' x'))
          (pairT (mbuData p' k' x' zM') (pairT (pairT p' k') (pairT x' zf'))))
        (ZT.ofNat (pw p' (maskedUpperArea w M k' x' zM')) *
          zprod (glBlockSumZB w f) k' (pairT (pairT p' x') zf')) := ih.wk.impE hk_le
    have hbool_s : Δs ⊢[PRAAx] isBoolBlockMask M (succ k') zM' := by
      unfold isBoolBlockMask
      ipra_enter [ha, hb, hab] with [hbool.wk, hlt_K] using [subst_lt, subst_inst2, subst_pairT]
      exact isBoolBlockMask_at hbool.wk (lt_of_lt_of_le ha hlt_K) (lt_of_lt_of_le hb hlt_K) hab
    have hstep : Δs ⊢[PRAAx] ZT.eq
        ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
          (size p' (compSum w (succ k') x') (compSum w (succ k') x'))
          (pairT (mbuData p' (succ k') x' zM') (pairT (pairT p' (succ k')) (pairT x' zf'))))
        (ZT.ofNat (pw p' (maskedColRows w M k' x' zM' * inst2 w k' x')) *
          ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
            (size p' (compSum w k' x') (compSum w k' x'))
            (pairT (mbuData p' k' x' zM') (pairT (pairT p' k') (pairT x' zf'))) *
          (indScaleZB glInd f).sum
            (size p' (inst2 w k' x') (inst2 w k' x'))
            (pairT (pairT p' (inst2 w k' x')) (pairT k' zf')))) :=
      maskedBlockUpper_diag_prod_sum_step w M f (p := p') (k := k') (x := x') (zM := zM') (zf := zf') hp.wk hbool_s
    have harea_s : Δs ⊢[PRAAx] pw p' (maskedUpperArea w M (succ k') x' zM') ≐
        pw p' (maskedUpperArea w M k' x' zM') * pw p' (maskedColRows w M k' x' zM' * inst2 w k' x') :=
      (congrAp2 powF ((sum_succ (maskedUpperAreaStep w M) k' (pairT x' zM')).eqTrans
        (congrAdd (.eqRefl _) (maskedUpperAreaStep_at w M x' zM' k'))) (.eqRefl _)).eqTrans (pw_add _ _ _)
    have hprod_s := zprod_succ (Γ := Δs) (glBlockSumZB w f) k' (pairT (pairT p' x') zf')
    have hgb := glBlockSumZB_val (Γ := Δs) w f p' x' zf' k'
    apply ZT.derive
    change ZT.toZ Δs ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
        (size p' (compSum w (succ k') x') (compSum w (succ k') x'))
        (pairT (mbuData p' (succ k') x' zM') (pairT (pairT p' (succ k')) (pairT x' zf')))) =
      ZT.toZ Δs (ZT.ofNat (pw p' (maskedUpperArea w M (succ k') x' zM')) *
        zprod (glBlockSumZB w f) (succ k') (pairT (pairT p' x') zf'))
    rw [ZT.toZ_eq hstep, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq ih', ZT.toZ_mul,
        ZT.toZ_mul, ZT.toZ_eq hprod_s, ZT.toZ_mul, ZT.toZ_eq hgb,
        ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq harea_s, Q.mk_mul, map_mul]
    ring

/-- 11. Full inductive factorization of a diagonal-block product sum over `maskedBlockUpperGLInd w M`. -/
theorem maskedBlockUpper_diag_prod_sum (w M : PTm 2) (f : ZB)
    {p k x zM zf : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M k zM) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w f)).sum
        (size p (compSum w k x) (compSum w k x))
        (pairT (mbuData p k x zM) (pairT (pairT p k) (pairT x zf))))
      (ZT.ofNat (pw p (maskedUpperArea w M k x zM)) *
        zprod (glBlockSumZB w f) k (pairT (pairT p x) zf)) :=
  (maskedBlockUpper_diag_prod_sum_upto w M f hp hbool).impE (le_refl k)

/-- 12. Cleared squared primary-weight norm over any masked block-upper-triangular subgroup
`maskedBlockUpperGLInd w M`: multiplying by `∏_{a<k, w_a≥1} (p^{w_a} - 1)` yields
`(∏_{a<k, w_a≥1} m_a) · |maskedBlockUpperGLInd w M|`. -/
theorem maskedBlockUpper_primary_sq_sum_cleared (w M dH mult : PTm 2)
    {p k x zM zD zMlt : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbool : Γ ⊢[PRAAx] isBoolBlockMask M k zM)
    (hspec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      le one (inst2 w (var 0) (Syn.shift x)) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 mult (var 0) (Syn.shift zMlt)) ⋏
      inst2 w (var 0) (Syn.shift x) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 mult (var 0) (Syn.shift zMlt))) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (ap2 (prodF (clearFactor w)) k (pairT p x)) *
        (indScaleZB (maskedBlockUpperGLInd w M) (mbuDiagProdZB w (mbuPrimarySqFactorZB w dH))).sum
          (size p (compSum w k x) (compSum w k x))
          (pairT (mbuData p k x zM) (pairT (pairT p k) (pairT x (pairT (pairT p x) zD)))))
      (ZT.ofNat (ap2 (prodF (multFactor w mult)) k (pairT x zMlt) *
        rank (maskedBlockUpperGLInd w M) (size p (compSum w k x) (compSum w k x)) (mbuData p k x zM))) := by
  let zf := pairT (pairT p x) zD
  let cfZB : ZB := ZB.ofNat (clearFactor w)
  let mfZB : ZB := ZB.ofNat (multFactor w mult)
  let glZB : ZB := ZB.ofNat (let px := fstT (var 1); glOrder (fstT px) (inst2 w (var 0) (sndT px)))
  have hfact := maskedBlockUpper_diag_prod_sum w M (mbuPrimarySqFactorZB w dH) (p := p) (k := k) (x := x) (zM := zM) (zf := zf) hp hbool
  have hcard := maskedBlockUpper_gl_card w M (p := p) (k := k) (x := x) (zM := zM) hp hbool
  have hcf := zprod_ofNat_eq_prod (Γ := Γ) (clearFactor w) k (pairT p x)
  have hmf := zprod_ofNat_eq_prod (Γ := Γ) (multFactor w mult) k (pairT x zMlt)
  have hgl_prod : Γ ⊢[PRAAx] ZT.eq
      (zprod glZB k (pairT (pairT p x) zMlt))
      (ZT.ofNat (compProdGLOrder w p k x)) := by
    refine zt_eq_trans (zprod_ofNat_eq_prod _ k _) ?_
    apply ZT.derive; simp only [ZT.toZ_ofNat]
    refine natEq (prod_congr_bounded _ _ _ _ _ ?_)
    ipra_enter [_ha] using [subst_pairT, subst_fstT, subst_sndT, subst_inst2, subst_glOrder]
    let p' := Syn.shift p; let x' := Syn.shift x; let zMlt' := Syn.shift zMlt
    have hL : lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ ⊢[PRAAx]
        inst2 (let px := fstT (var 1); glOrder (fstT px) (inst2 w (var 0) (sndT px))) (var 0) (pairT (pairT p' x') zMlt') ≐
        glOrder p' (inst2 w (var 0) x') := by
      have hs : inst2 (let px := fstT (var 1); glOrder (fstT px) (inst2 w (var 0) (sndT px))) (var 0) (pairT (pairT p' x') zMlt') =
          glOrder (fstT (fstT (pairT (pairT p' x') zMlt')))
            (inst2 w (var 0) (sndT (fstT (pairT (pairT p' x') zMlt')))) := by
        change Syn.subst ![var 0, pairT (pairT p' x') zMlt'] _ = _
        simp only [subst_glOrder, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
      have hp' := (fst_congr (fst_pair (Γ := Δ) (pairT p' x') zMlt')).eqTrans (fst_pair p' x')
      have hx' := (snd_congr (fst_pair (Γ := Δ) (pairT p' x') zMlt')).eqTrans (snd_pair p' x')
      ipra_rw [hp', hx'] using [subst_glOrder, subst_inst2]
    have hR : lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ ⊢[PRAAx]
        inst2 (LeanProofs.IPRA.Combinatorics.ParabolicFlags.compGLBody w) (var 0) (pairT p' x') ≐
        glOrder p' (inst2 w (var 0) x') := by
      have hs : inst2 (LeanProofs.IPRA.Combinatorics.ParabolicFlags.compGLBody w) (var 0) (pairT p' x') =
          glOrder (fstT (pairT p' x')) (inst2 w (var 0) (sndT (pairT p' x'))) := by
        change Syn.subst ![var 0, pairT p' x'] _ = _
        simp only [LeanProofs.IPRA.Combinatorics.ParabolicFlags.compGLBody,
          subst_glOrder, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      ipra_rw [fst_pair p' x', snd_pair p' x'] using [subst_glOrder, subst_inst2]
    exact hL.eqTrans hR.eqSymm
  -- Pairwise factor identity inside `zprod`.
  let cfP : ZB :=
    let px := fstT (var 1); let p' := fstT px; let x' := sndT px
    let v := cfZB.val (var 0) (pairT p' x')
    ⟨v.pos, v.neg⟩
  let gsP : ZB :=
    let px := fstT (var 1); let zf' := fstT (sndT (var 1))
    let v := (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val (var 0) (pairT px zf')
    ⟨v.pos, v.neg⟩
  let mfP : ZB :=
    let px := fstT (var 1); let x' := sndT px; let mlt := sndT (sndT (var 1))
    let v := mfZB.val (var 0) (pairT x' mlt)
    ⟨v.pos, v.neg⟩
  let glP : ZB := glZB
  let P_all := pairT (pairT p x) (pairT zf zMlt)
  have hcf_eq : Γ ⊢[PRAAx] ZT.eq (zprod cfZB k (pairT p x)) (zprod cfP k P_all) := by
    refine zprod_ext _ _ ?_
    ipra_enter [_ha] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
    have hpx := fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt))
    have hp' := (fst_congr hpx).eqTrans (fst_pair _ _)
    have hx' := (snd_congr hpx).eqTrans (snd_pair _ _)
    have hs : cfP.val (var 0) (Syn.shift P_all) =
        cfZB.val (var 0) (pairT (fstT (fstT (Syn.shift P_all))) (sndT (fstT (Syn.shift P_all)))) := by
      apply zt_ext <;> (change Syn.subst ![var 0, Syn.shift P_all] _ = _; simp only [cfP, cfZB, ZB.ofNat, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
    apply ZT.derive
    change ZT.toZ Δ (cfZB.val (var 0) (pairT (Syn.shift p) (Syn.shift x))) =
      ZT.toZ Δ (cfP.val (var 0) (Syn.shift P_all))
    rw [show ZT.toZ Δ (cfP.val (var 0) (Syn.shift P_all)) = _ from congrArg (ZT.toZ Δ) hs]
    simp only [ZB.toZ_val]
    have heq := pair_congr hp' hx'
    dsimp only [P_all]
    rw [natEq (congrInst2 cfZB.pos (.eqRefl (var 0)) heq.eqSymm),
        natEq (congrInst2 cfZB.neg (.eqRefl (var 0)) heq.eqSymm)]
    rw [show Syn.shift (pairT (pairT p x) (pairT zf zMlt)) =
        pairT (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)) from by
      simp only [shift_eq_subst, subst_pairT]]
  have hgs_eq : Γ ⊢[PRAAx] ZT.eq
      (zprod (glBlockSumZB w (mbuPrimarySqFactorZB w dH)) k (pairT (pairT p x) zf))
      (zprod gsP k P_all) := by
    refine zprod_ext _ _ ?_
    ipra_enter [_ha] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
    have hpx := fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt))
    have hzf' := (fst_congr (snd_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)))).eqTrans (fst_pair _ _)
    have hs : gsP.val (var 0) (Syn.shift P_all) =
        (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val (var 0) (pairT (fstT (Syn.shift P_all)) (fstT (sndT (Syn.shift P_all)))) := by
      apply zt_ext <;> (change Syn.subst ![var 0, Syn.shift P_all] _ = _; simp only [gsP, glBlockSumZB, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
    apply ZT.derive
    change ZT.toZ Δ ((glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zf))) =
      ZT.toZ Δ (gsP.val (var 0) (Syn.shift P_all))
    rw [show ZT.toZ Δ (gsP.val (var 0) (Syn.shift P_all)) = _ from congrArg (ZT.toZ Δ) hs]
    simp only [ZB.toZ_val]
    have heq := pair_congr hpx hzf'
    dsimp only [P_all]
    rw [natEq (congrInst2 (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).pos (.eqRefl (var 0)) heq.eqSymm),
        natEq (congrInst2 (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).neg (.eqRefl (var 0)) heq.eqSymm)]
    rw [show Syn.shift (pairT (pairT p x) (pairT zf zMlt)) =
        pairT (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)) from by
      simp only [shift_eq_subst, subst_pairT]]
  have hmf_eq : Γ ⊢[PRAAx] ZT.eq (zprod mfZB k (pairT x zMlt)) (zprod mfP k P_all) := by
    refine zprod_ext _ _ ?_
    ipra_enter [_ha] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
    have hx' := (snd_congr (fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)))).eqTrans (snd_pair _ _)
    have hm' := (snd_congr (snd_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)))).eqTrans (snd_pair _ _)
    have hs : mfP.val (var 0) (Syn.shift P_all) =
        mfZB.val (var 0) (pairT (sndT (fstT (Syn.shift P_all))) (sndT (sndT (Syn.shift P_all)))) := by
      apply zt_ext <;> (change Syn.subst ![var 0, Syn.shift P_all] _ = _; simp only [mfP, mfZB, ZB.ofNat, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
    apply ZT.derive
    change ZT.toZ Δ (mfZB.val (var 0) (pairT (Syn.shift x) (Syn.shift zMlt))) =
      ZT.toZ Δ (mfP.val (var 0) (Syn.shift P_all))
    rw [show ZT.toZ Δ (mfP.val (var 0) (Syn.shift P_all)) = _ from congrArg (ZT.toZ Δ) hs]
    simp only [ZB.toZ_val]
    have heq := pair_congr hx' hm'
    dsimp only [P_all]
    rw [natEq (congrInst2 mfZB.pos (.eqRefl (var 0)) heq.eqSymm),
        natEq (congrInst2 mfZB.neg (.eqRefl (var 0)) heq.eqSymm)]
    rw [show Syn.shift (pairT (pairT p x) (pairT zf zMlt)) =
        pairT (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt)) from by
      simp only [shift_eq_subst, subst_pairT]]
  have hgl_eq : Γ ⊢[PRAAx] ZT.eq (zprod glZB k (pairT (pairT p x) zMlt)) (zprod glP k P_all) := by
    refine zprod_ext _ _ ?_
    ipra_enter [_ha] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let Δ := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
    have hpx := fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift zf) (Syn.shift zMlt))
    apply ZT.derive
    simp only [glP, glZB, ZB.ofNat, ZB.toZ_val]
    have hL : Δ ⊢[PRAAx] inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt)) ≐
        glOrder (Syn.shift p) (inst2 w (var 0) (Syn.shift x)) := by
      have hs : inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt)) =
          glOrder (fstT (fstT (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt))))
            (inst2 w (var 0) (sndT (fstT (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt))))) := by
        change Syn.subst ![var 0, _] _ = _
        simp only [subst_glOrder, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      have hp' := (fst_congr (fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt))).eqTrans
        (fst_pair (Syn.shift p) (Syn.shift x))
      have hx' := (snd_congr (fst_pair (Γ := Δ) (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt))).eqTrans
        (snd_pair (Syn.shift p) (Syn.shift x))
      ipra_rw [hp', hx'] using [subst_glOrder, subst_inst2]
    have hR : Δ ⊢[PRAAx] inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (Syn.shift P_all) ≐
        glOrder (Syn.shift p) (inst2 w (var 0) (Syn.shift x)) := by
      have hs : inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (Syn.shift P_all) =
          glOrder (fstT (fstT (Syn.shift P_all)))
            (inst2 w (var 0) (sndT (fstT (Syn.shift P_all)))) := by
        change Syn.subst ![var 0, _] _ = _
        simp only [subst_glOrder, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs]
      have hpx' : Δ ⊢[PRAAx] fstT (Syn.shift P_all) ≐ pairT (Syn.shift p) (Syn.shift x) := by
        simpa only [P_all, shift_eq_subst, subst_pairT] using hpx
      have hp' := (fst_congr hpx').eqTrans (fst_pair _ _)
      have hx' := (snd_congr hpx').eqTrans (snd_pair _ _)
      ipra_rw [hp', hx'] using [subst_glOrder, subst_inst2]
    change Groth.ι (Q.mk Δ (inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt)))) -
        Groth.ι (Q.mk Δ (inst2 zero (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt)))) =
      Groth.ι (Q.mk Δ (inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) (var 0) (Syn.shift P_all))) -
        Groth.ι (Q.mk Δ (inst2 zero (var 0) (Syn.shift P_all)))
    rw [natEq (hL.eqTrans hR.eqSymm),
      show inst2 zero (var 0) (pairT (pairT (Syn.shift p) (Syn.shift x)) (Syn.shift zMlt)) = zero from PTm.subst_zero _,
      show inst2 zero (var 0) (Syn.shift P_all) = zero from PTm.subst_zero _]
  have hmid : Γ ⊢[PRAAx] ZT.eq
      (zprod cfZB k (pairT p x) * zprod (glBlockSumZB w (mbuPrimarySqFactorZB w dH)) k (pairT (pairT p x) zf))
      (zprod mfZB k (pairT x zMlt) * zprod glZB k (pairT (pairT p x) zMlt)) := by
    have hmulL := zprod_mul_distrib (Γ := Γ) cfP gsP k P_all
    have hmulR := zprod_mul_distrib (Γ := Γ) mfP glP k P_all
    have hpt : Γ ⊢[PRAAx] ZT.eq
        (zprod (let v := cfP.val (var 0) (var 1) * gsP.val (var 0) (var 1); ⟨v.pos, v.neg⟩) k P_all)
        (zprod (let v := mfP.val (var 0) (var 1) * glP.val (var 0) (var 1); ⟨v.pos, v.neg⟩) k P_all) := by
      refine zprod_ext _ _ ?_
      ipra_enter [ha] with [hp, hspec] using [subst_lt, subst_prime_local, ZT.subst_eq, ZB.subst_val, subst_pairT]
      let p' := Syn.shift p; let x' := Syn.shift x; let zD' := Syn.shift zD; let zMlt' := Syn.shift zMlt
      let a' : PTm (n + 1) := var 0
      let wa' := inst2 w a' x'
      let h1' := le_trans Common.one_le_two hp.andE₁
      let Δa := lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
      have hPa_eq : Syn.shift P_all = pairT (pairT p' x') (pairT (Syn.shift zf) zMlt') := by
        simp only [P_all, p', x', zMlt', shift_eq_subst, subst_pairT]
      have hpx_a : Δa ⊢[PRAAx] fstT (Syn.shift P_all) ≐ pairT p' x' := by
        rw [hPa_eq]; exact fst_pair _ _
      have hp_a : Δa ⊢[PRAAx] fstT (fstT (Syn.shift P_all)) ≐ p' := (fst_congr hpx_a).eqTrans (fst_pair _ _)
      have hx_a : Δa ⊢[PRAAx] sndT (fstT (Syn.shift P_all)) ≐ x' := (snd_congr hpx_a).eqTrans (snd_pair _ _)
      have hzf_a : Δa ⊢[PRAAx] fstT (sndT (Syn.shift P_all)) ≐ Syn.shift zf := by
        rw [hPa_eq]; exact (fst_congr (snd_pair _ _)).eqTrans (fst_pair _ _)
      have hm_a : Δa ⊢[PRAAx] sndT (sndT (Syn.shift P_all)) ≐ zMlt' := by
        rw [hPa_eq]; exact (snd_congr (snd_pair _ _)).eqTrans (snd_pair _ _)
      have hcfP_val : Δa ⊢[PRAAx] ZT.eq (cfP.val a' (Syn.shift P_all)) (ZT.ofNat (inst2 (clearFactor w) a' (pairT p' x'))) := by
        have hs : cfP.val a' (Syn.shift P_all) =
            cfZB.val a' (pairT (fstT (fstT (Syn.shift P_all))) (sndT (fstT (Syn.shift P_all)))) := by
          apply zt_ext <;> (change Syn.subst ![a', Syn.shift P_all] _ = _; simp only [cfP, cfZB, ZB.ofNat, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
        rw [hs]; apply ZT.derive
        simp only [cfZB, ZB.ofNat, ZB.toZ_val, ZT.toZ_ofNat]
        rw [natEq (congrInst2 (clearFactor w) (.eqRefl a') (pair_congr hp_a hx_a)),
            show inst2 zero a' (pairT (fstT (fstT (Syn.shift P_all))) (sndT (fstT (Syn.shift P_all)))) = zero from PTm.subst_zero _,
            Q.mk_zero, map_zero, sub_zero]
      have hgsP_val : Δa ⊢[PRAAx] ZT.eq (gsP.val a' (Syn.shift P_all))
          ((glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val a' (pairT (pairT p' x') (Syn.shift zf))) := by
        have hs : gsP.val a' (Syn.shift P_all) =
            (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val a' (pairT (fstT (Syn.shift P_all)) (fstT (sndT (Syn.shift P_all)))) := by
          apply zt_ext <;> (change Syn.subst ![a', Syn.shift P_all] _ = _; simp only [gsP, glBlockSumZB, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
        rw [hs]; apply ZT.derive
        simp only [ZB.toZ_val]
        have heq := pair_congr hpx_a hzf_a
        rw [natEq (congrInst2 (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).pos (.eqRefl a') heq),
            natEq (congrInst2 (glBlockSumZB w (mbuPrimarySqFactorZB w dH)).neg (.eqRefl a') heq)]
      have hmfP_val : Δa ⊢[PRAAx] ZT.eq (mfP.val a' (Syn.shift P_all)) (ZT.ofNat (inst2 (multFactor w mult) a' (pairT x' zMlt'))) := by
        have hs : mfP.val a' (Syn.shift P_all) =
            mfZB.val a' (pairT (sndT (fstT (Syn.shift P_all))) (sndT (sndT (Syn.shift P_all)))) := by
          apply zt_ext <;> (change Syn.subst ![a', Syn.shift P_all] _ = _; simp only [mfP, mfZB, ZB.ofNat, ZB.val, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
        rw [hs]; apply ZT.derive
        simp only [mfZB, ZB.ofNat, ZB.toZ_val, ZT.toZ_ofNat]
        rw [natEq (congrInst2 (multFactor w mult) (.eqRefl a') (pair_congr hx_a hm_a)),
            show inst2 zero a' (pairT (sndT (fstT (Syn.shift P_all))) (sndT (sndT (Syn.shift P_all)))) = zero from PTm.subst_zero _,
            Q.mk_zero, map_zero, sub_zero]
      have hglP_val : Δa ⊢[PRAAx] ZT.eq (glP.val a' (Syn.shift P_all)) (ZT.ofNat (glOrder p' wa')) := by
        apply ZT.derive
        simp only [glP, glZB, ZB.ofNat, ZB.toZ_val, ZT.toZ_ofNat]
        have hs : inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) a' (Syn.shift P_all) =
            glOrder (fstT (fstT (Syn.shift P_all))) (inst2 w a' (sndT (fstT (Syn.shift P_all)))) := by
          change Syn.subst ![a', Syn.shift P_all] _ = _
          simp only [subst_glOrder, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        have hgl_e : Δa ⊢[PRAAx] glOrder (fstT (fstT (Syn.shift P_all))) (inst2 w a' (sndT (fstT (Syn.shift P_all)))) ≐ glOrder p' wa' := by
          ipra_rw [hp_a, hx_a] using [subst_glOrder, subst_inst2]
        change Groth.ι (Q.mk Δa (inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) a' (Syn.shift P_all))) -
            Groth.ι (Q.mk Δa (inst2 zero a' (Syn.shift P_all))) =
          Groth.ι (Q.mk Δa (glOrder p' wa'))
        rw [show inst2 (glOrder (fstT (fstT (var 1))) (inst2 w (var 0) (sndT (fstT (var 1))))) a' (Syn.shift P_all) = _ from hs,
            natEq hgl_e,
            show inst2 zero a' (Syn.shift P_all) = zero from PTm.subst_zero _,
            Q.mk_zero, map_zero, sub_zero]
      have hLHS_body : (let v := cfP.val (var 0) (var 1) * gsP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all) =
          cfP.val a' (Syn.shift P_all) * gsP.val a' (Syn.shift P_all) := by
        change ZT.subst ![a', Syn.shift P_all] (cfP.val (var 0) (var 1) * gsP.val (var 0) (var 1)) = _
        rw [ZT.subst_mul]; apply zt_ext <;> simp only [ZT.subst, ZB.val, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hRHS_body : (let v := mfP.val (var 0) (var 1) * glP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all) =
          mfP.val a' (Syn.shift P_all) * glP.val a' (Syn.shift P_all) := by
        change ZT.subst ![a', Syn.shift P_all] (mfP.val (var 0) (var 1) * glP.val (var 0) (var 1)) = _
        rw [ZT.subst_mul]; apply zt_ext <;> simp only [ZT.subst, ZB.val, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine .orE (eq_or_ne wa' zero) ?_ ?_
      · let Δ0 := (wa' ≐ zero) :: lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
        have hw0 : Δ0 ⊢[PRAAx] wa' ≐ zero := Prf.hyp0
        have hcf0 := clearFactor_at_zero w (p := p') hw0
        have hmf0 := multFactor_at_zero w mult (zMlt := zMlt') hw0
        have hgl0 : Δ0 ⊢[PRAAx] glOrder p' wa' ≐ one :=
          (by ipra_rw [hw0] using [subst_glOrder] : Δ0 ⊢[PRAAx] glOrder p' wa' ≐ glOrder p' zero).eqTrans (glOrder_zero p')
        have hsz0 : Δ0 ⊢[PRAAx] size p' wa' wa' ≐ one := by
          ipra_rw [hw0] using [subst_size]
          exact pw_zero _
        have hft0 : Δ0 ⊢[PRAAx] frameTest p' wa' wa' zero ≐ one := by
          have hgc : Δ0 ⊢[PRAAx] LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular.frameCount p' wa' wa' ≐ glOrder p' wa' :=
            glCount_eq_glOrder (Γ := Δ0) p' wa' hp.wk
          have hstep : Δ0 ⊢[PRAAx] LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular.frameCount p' wa' wa' ≐
              frameTest p' wa' wa' zero := by
            unfold LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular.frameCount
            exact (congrAp2 (sumF frameIndBody) hsz0 (.eqRefl _)).eqTrans
              ((sum_succ frameIndBody zero _).eqTrans
                ((congrAdd (sum_zero frameIndBody _) (frameIndBody_at (Γ := Δ0) p' wa' wa' zero)).eqTrans (zero_add _)))
          exact hstep.eqSymm.eqTrans (hgc.eqTrans hgl0)
        have hgs0 : Δ0 ⊢[PRAAx] ZT.eq
            ((glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val a' (pairT (pairT p' x') (Syn.shift zf)))
            (ZT.ofNat one) := by
          have hgv := glBlockSumZB_val (Γ := Δ0) w (mbuPrimarySqFactorZB w dH) p' x' (Syn.shift zf) a'
          have hsc := indScaleZB_val' (Γ := Δ0) glInd (mbuPrimarySqFactorZB w dH) zero
            (pairT p' wa') (pairT a' (Syn.shift zf))
          have hfv := mbuPrimarySqFactorZB_val_zero w dH (p := p') (x := x') (zD := zD') (D := zero) hw0
          apply ZT.derive
          rw [ZT.toZ_eq hgv]
          simp only [ZB.toZ_sum]
          rw [natEq (congrAp2 _ hsz0 (.eqRefl _)), natEq (congrAp2 _ hsz0 (.eqRefl _)),
              natEq (sum_succ _ zero _), natEq (sum_succ _ zero _),
              natEq (congrAdd (sum_zero _ _) (.eqRefl _)), natEq (congrAdd (sum_zero _ _) (.eqRefl _)),
              natEq (zero_add _), natEq (zero_add _)]
          change ZT.toZ Δ0 ((indScaleZB glInd (mbuPrimarySqFactorZB w dH)).val zero
              (pairT (pairT p' wa') (pairT a' (Syn.shift zf)))) =
            ZT.toZ Δ0 (ZT.ofNat one)
          rw [ZT.toZ_eq hsc, ZT.toZ_mul, ZT.toZ_ofNat, natEq (glInd_at (Γ := Δ0) p' wa' zero), natEq hft0,
              show Syn.shift zf = pairT (pairT p' x') zD' from by
                simp only [zf, p', x', zD', shift_eq_subst, subst_pairT],
              ZT.toZ_eq hfv, ZT.toZ_ofNat, Q.mk_one, map_one, _root_.one_mul]
        apply ZT.derive
        change ZT.toZ Δ0 ((let v := cfP.val (var 0) (var 1) * gsP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all)) =
          ZT.toZ Δ0 ((let v := mfP.val (var 0) (var 1) * glP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all))
        rw [congrArg (ZT.toZ Δ0) hLHS_body, congrArg (ZT.toZ Δ0) hRHS_body,
            ZT.toZ_mul, ZT.toZ_mul,
            ZT.toZ_eq hcfP_val.wk, ZT.toZ_eq hgsP_val.wk, ZT.toZ_eq hmfP_val.wk, ZT.toZ_eq hglP_val.wk,
            ZT.toZ_eq hgs0, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
            natEq hcf0, natEq hmf0, natEq hgl0]
      · let Δ1 := neg (wa' ≐ zero) :: lt (var 0) (Syn.shift k) :: List.map Fm.shift Γ
        have hw1 : Δ1 ⊢[PRAAx] le one wa' :=
          .orE (lt_or_le zero wa') Prf.hyp0
            (.botE _ (Prf.hyp1.impE (Order.eq_zero_of_lt_one (lt_of_le_of_lt Prf.hyp0 Order.zero_lt_one))))
        have hsp : Δ1 ⊢[PRAAx]
            valid p' (fstT (inst2 dH a' zD')) (sndT (inst2 dH a' zD')) ⋏
              neg (fstT (inst2 dH a' zD') ≐ one ⋏ sndT (inst2 dH a' zD') ≐ zero) ⋏
              le one (inst2 mult a' zMlt') ⋏
              wa' ≐ fstT (inst2 dH a' zD') * inst2 mult a' zMlt' := by
          have h0 := Prf.allE a' (hspec.wk (ψ := neg (wa' ≐ zero)))
          simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq,
            subst_lt, subst_le, subst_inst2, subst_valid, subst_fstT, subst_sndT,
            PTm.subst_mul, PTm.subst_zero, PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
            subst_inst_up_shift] at h0
          exact (h0.impE ha.wk).impE hw1
        have hvd := hsp.andE₁
        have hnd := hsp.andE₂.andE₁
        have hm1 := hsp.andE₂.andE₂.andE₁
        have hwm := hsp.andE₂.andE₂.andE₂
        let d' := fstT (inst2 dH a' zD'); let H' := sndT (inst2 dH a' zD'); let mult' := inst2 mult a' zMlt'
        have hnorm := primary_gl_sq_sum_cleared hvd hnd hm1
        have hcf1 := clearFactor_at_pos w (p := p') hw1
        have hmf1 := multFactor_at_pos w mult (zMlt := zMlt') hw1
        have hgl_m : Δ1 ⊢[PRAAx] glOrder p' wa' ≐ glOrder p' (d' * mult') := by
          ipra_rw [hwm] using [subst_glOrder]
        have hgs_eq' : Δ1 ⊢[PRAAx] ZT.eq
            ((glBlockSumZB w (mbuPrimarySqFactorZB w dH)).val a' (pairT (pairT p' x') (Syn.shift zf)))
            ((indScaleZB glInd primarySqZB).sum (size p' (d' * mult') (d' * mult'))
              (pairT (pairT p' (d' * mult')) (pairT (pairT p' (d' * mult')) (pairT d' H')))) := by
          refine zt_eq_trans (glBlockSumZB_val w (mbuPrimarySqFactorZB w dH) p' x' (Syn.shift zf) a') ?_
          apply ZT.derive
          have hsz_m : Δ1 ⊢[PRAAx] size p' wa' wa' ≐ size p' (d' * mult') (d' * mult') := by
            ipra_rw [hwm] using [subst_size]
          simp only [ZB.toZ_sum]
          rw [natEq (congrAp2 _ hsz_m (.eqRefl _)), natEq (congrAp2 _ hsz_m (.eqRefl _))]
          refine ZB.toZ_sum_congr _ _ _ _ _ ?_
          ipra_enter [_hD] with [hw1, hwm] using [ZT.subst_eq, ZB.subst_val, subst_inst2, subst_pairT, subst_le]
          let s1 : PTm (n + 1) → PTm (n + 2) := Syn.subst (fun i => var i.succ)
          let ΔD := lt (var 0) (size (s1 p') (s1 d' * s1 mult') (s1 d' * s1 mult')) :: List.map Fm.shift Δ1
          have hdm : s1 (d' * mult') = s1 d' * s1 mult' := by simp only [s1, PTm.subst_mul]
          have hwa_s : s1 wa' = inst2 w (s1 a') (s1 x') := by simp only [s1, wa', subst_inst2]
          have hs1 := indScaleZB_val' (Γ := ΔD) glInd (mbuPrimarySqFactorZB w dH) (var 0)
            (pairT (s1 p') (inst2 w (s1 a') (s1 x'))) (pairT (s1 a') (s1 (Syn.shift zf)))
          have hs2 := indScaleZB_val' (Γ := ΔD) glInd primarySqZB (var 0)
            (pairT (s1 p') (s1 d' * s1 mult'))
            (pairT (pairT (s1 p') (s1 d' * s1 mult')) (pairT (s1 d') (s1 H')))
          have hw1' : ΔD ⊢[PRAAx] le one (inst2 w (s1 a') (s1 x')) := by
            rw [← hwa_s]; exact hw1
          have hv1 := mbuPrimarySqFactorZB_val_pos (Γ := ΔD) w dH
            (p := s1 p') (x := s1 x') (zD := s1 zD') (a := s1 a') (D := var 0) hw1'
          have hv2 := primarySqZB_val (Γ := ΔD) (s1 p') (s1 d' * s1 mult') (s1 d') (s1 H') (var 0)
          apply ZT.derive
          change ZT.toZ ΔD ((indScaleZB glInd (mbuPrimarySqFactorZB w dH)).val (var 0)
              (pairT (pairT (s1 p') (inst2 w (s1 a') (s1 x'))) (pairT (s1 a') (s1 (Syn.shift zf))))) =
            ZT.toZ ΔD ((indScaleZB glInd primarySqZB).val (var 0)
              (pairT (pairT (s1 p') (s1 d' * s1 mult'))
                (pairT (pairT (s1 p') (s1 d' * s1 mult')) (pairT (s1 d') (s1 H')))))
          have hwm' : ΔD ⊢[PRAAx] inst2 w (s1 a') (s1 x') ≐ s1 d' * s1 mult' := by
            have hwm_eq : s1 d' * s1 mult' =
                fstT (inst2 dH (s1 a') (s1 zD')) * inst2 mult (s1 a') (s1 zMlt') := by
              simp only [s1, d', mult', subst_fstT, subst_inst2]
            rw [← hwa_s, hwm_eq]; exact hwm
          have hft_m : ΔD ⊢[PRAAx] frameTest (s1 p') (inst2 w (s1 a') (s1 x')) (inst2 w (s1 a') (s1 x')) (var 0) ≐
              frameTest (s1 p') (s1 d' * s1 mult') (s1 d' * s1 mult') (var 0) := by
            ipra_rw [hwm'] using [subst_frameTest]
          have hpv_m : ΔD ⊢[PRAAx] ZT.eq
              (primaryValue (s1 p') (inst2 w (s1 a') (s1 x')) (s1 d') (s1 H') (var 0))
              (primaryValue (s1 p') (s1 d' * s1 mult') (s1 d') (s1 H') (var 0)) := by
            ipra_rw [hwm'] using [ZT.subst_eq, subst_primaryValue]; exact zt_eq_refl
          rw [ZT.toZ_eq hs1, ZT.toZ_eq hs2, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
              natEq (glInd_at (Γ := ΔD) _ _ _), natEq (glInd_at (Γ := ΔD) _ _ _),
              show s1 (Syn.shift zf) = pairT (pairT (s1 p') (s1 x')) (s1 zD') from by
                simp only [s1, zf, p', x', zD', shift_eq_subst, subst_pairT],
              ZT.toZ_eq hv1, ZT.toZ_eq hv2, ZT.toZ_sq, ZT.toZ_sq,
              show fstT (inst2 dH (s1 a') (s1 zD')) = s1 d' from by simp only [s1, d', subst_fstT, subst_inst2],
              show sndT (inst2 dH (s1 a') (s1 zD')) = s1 H' from by simp only [s1, H', subst_sndT, subst_inst2],
              natEq hft_m, ZT.toZ_eq hpv_m]
        apply ZT.derive
        change ZT.toZ Δ1 ((let v := cfP.val (var 0) (var 1) * gsP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all)) =
          ZT.toZ Δ1 ((let v := mfP.val (var 0) (var 1) * glP.val (var 0) (var 1); (⟨v.pos, v.neg⟩ : ZB)).val a' (Syn.shift P_all))
        rw [congrArg (ZT.toZ Δ1) hLHS_body, congrArg (ZT.toZ Δ1) hRHS_body,
            ZT.toZ_mul, ZT.toZ_mul,
            ZT.toZ_eq hcfP_val.wk, ZT.toZ_eq hgsP_val.wk, ZT.toZ_eq hmfP_val.wk, ZT.toZ_eq hglP_val.wk,
            ZT.toZ_eq hgs_eq', ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
            natEq hcf1, natEq hmf1]
        rw [natEq (congrMonus (congrAp2 powF hwm (.eqRefl _)) (.eqRefl one))]
        rw [← ZT.toZ_ofNat (monus (pw p' (d' * mult')) one), ← ZT.toZ_mul, ZT.toZ_eq hnorm, ZT.toZ_ofNat,
            Q.mk_mul, map_mul, natEq hgl_m]
    exact zt_eq_trans (zt_mul_congr hcf_eq hgs_eq)
      (zt_eq_trans (zt_eq_symm hmulL) (zt_eq_trans hpt (zt_eq_trans hmulR (zt_mul_congr (zt_eq_symm hmf_eq) (zt_eq_symm hgl_eq)))))
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_eq hfact, ZT.toZ_mul, ← ZT.toZ_eq hcf]
  calc ZT.toZ Γ (zprod cfZB k (pairT p x)) *
        (ZT.toZ Γ (ZT.ofNat (pw p (maskedUpperArea w M k x zM))) *
          ZT.toZ Γ (zprod (glBlockSumZB w (mbuPrimarySqFactorZB w dH)) k (pairT (pairT p x) zf)))
      = ZT.toZ Γ (ZT.ofNat (pw p (maskedUpperArea w M k x zM))) *
          (ZT.toZ Γ (zprod cfZB k (pairT p x)) *
            ZT.toZ Γ (zprod (glBlockSumZB w (mbuPrimarySqFactorZB w dH)) k (pairT (pairT p x) zf))) := by ring
    _ = ZT.toZ Γ (ZT.ofNat (pw p (maskedUpperArea w M k x zM))) *
          (ZT.toZ Γ (zprod mfZB k (pairT x zMlt)) * ZT.toZ Γ (zprod glZB k (pairT (pairT p x) zMlt))) := by
        rw [← ZT.toZ_mul, ZT.toZ_eq hmid, ZT.toZ_mul]
    _ = ZT.toZ Γ (zprod mfZB k (pairT x zMlt)) *
          (ZT.toZ Γ (ZT.ofNat (pw p (maskedUpperArea w M k x zM))) *
            ZT.toZ Γ (zprod glZB k (pairT (pairT p x) zMlt))) := by ring
    _ = ZT.toZ Γ (ZT.ofNat (ap2 (prodF (multFactor w mult)) k (pairT x zMlt) *
          rank (maskedBlockUpperGLInd w M) (size p (compSum w k x) (compSum w k x)) (mbuData p k x zM))) := by
        rw [ZT.toZ_eq hmf, ZT.toZ_eq hgl_prod, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
            Q.mk_mul, map_mul, natEq hcard, Q.mk_mul, map_mul]

#print axioms filtered_signed_sum_eq
#print axioms conj_signed_sum_eq
#print axioms twoFlag_jointStab_signed_sum_to_mbu
#print axioms survivors_eq_glOrder
#print axioms primary_raw_sq_sum_cleared
#print axioms primary_gl_sq_sum_cleared
#print axioms mbuDiagBlock_triangular_prefix
#print axioms mbuDiagBlock_triangular_last
#print axioms mbuDiagProdZB_triangular_succ
#print axioms maskedBlockUpper_diag_prod_sum_step
#print axioms maskedBlockUpper_diag_prod_sum
#print axioms maskedBlockUpper_primary_sq_sum_cleared

end LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization
