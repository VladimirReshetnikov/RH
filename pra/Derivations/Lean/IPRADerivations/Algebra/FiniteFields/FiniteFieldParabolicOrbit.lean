import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! # Concrete single-flag parabolic stabilizer, two-flag orbit factorizations & unipotent coset invariance in `GL_N(𝔽_p)`

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
building on `FiniteFieldTwoFlagStabilizer`, `FiniteFieldMaskedBlockTriangular`,
`FiniteFieldBlockTriangular`, `FiniteFieldTwoFlagBruhat`, `Combinatorics.TwoFlagStabilizer`,
`Combinatorics.SignedReindex`, and `RationalPermutationSum`:

1. **Section 1 — Concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)`** (7 theorems):
   - `flagStepWidth_at`, `compSum_flagStepWidth_eq_dim`, `compSum_flagStepWidth_eq_iter`,
     `flagStabInd_eq_one_iff`, `flag_stabilizer_card`, `flag_stabilizer_mul`,
     `flag_stabilizer_inv`.
2. **Section 2 — Concrete two-flag marginals & parabolic/Bruhat orbit-size factorizations** (7 theorems):
   - `twoFlag_rowSum_eq_flagStepWidth`, `twoFlag_colSum_eq_flagStepWidth`,
     `flag_stabilizer_card_eq_rowParabolic`, `flag_stabilizer_card_eq_colParabolic`,
     `concrete_parabolic_twoFlag_orbit_row`, `concrete_parabolic_twoFlag_orbit_col`,
     `concrete_gl_parabolic_card`.
3. **Section 3 — Concrete unipotent block-shearing & strict-block cancellation over `conjugate p N L P A`** (4 theorems):
   - `conjUnipotent_isGL`, `conjugate_mul_conjUnipotent`,
     `unipotent_right_coset_signed_sum_eq`, `unipotent_right_coset_rational_sum_eq`. -/

set_option autoImplicit false

open private leftAffineBody leftAffineInvBody rightAffineBody rightAffineInvBody affineData
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockTriangular

namespace LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size unit subst_unit add subst_add mul subst_mul entry subst_entry
   triangular subst_triangular conjugate subst_conjugate
   basisChange subst_basisChange basisChange_reverse
   frameTest subst_frameTest frameTest_cases frameTest_of
   frameInverse subst_frameInverse frameInverse_spec
   unit_lt add_lt mul_lt unit_mul mul_unit mul_assoc mul_eq
   conjugate_lt conjugate_inverse)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (subspaceDim subst_subspaceDim subspace_dim_le_of_subset)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_of_left_inv isGL_unit isGL_mul isGL_conjugate_iff
   frameCount glCount_eq_glOrder triangular_isGL_iff
   unipotent_right_mul unipotent_left_mul unipotent_left_coset_permutes)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag isFlag_subspace isFlag_step isFlag_zero isFlag_top
   isFlag_dim_zero isFlag_dim_top preservesFlag subst_preservesFlag
   subst_preservesSubspace preservesSubspace_unit preservesSubspace_mul
   flagBasisIter subst_flagBasisIter flagBasis_spec
   flag_stabilizer_entry_zero flag_stabilizer_iff)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting
  (cellDimBody cellDim_rowSum_colSum_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagData subst_twoFlagData twoFlagDimTable
   twoFlag_gridZeroLeft twoFlag_gridZeroTop twoFlag_gridSupermod
   twoFlag_dimTable_right_edge twoFlag_dimTable_bottom_edge)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf subst_blockOf blockOf_lt blockOf_eq_of_interval
   isMaskedBlockUpper subst_isMaskedBlockUpper isTransitiveMask
   mbuData subst_mbuData maskedBlockUpperInd maskedBlockUpperGLInd
   maskedBlockUpperInd_eq_one_iff parabolic_gl_card maskedBlockUpper_inv)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (conjIndData subst_conjIndData conjInd conjugate_mul_compat conjugate_frameInverse
   rank_conjInd_eq twoFlagJointStabData twoFlagJointStabInd twoFlag_joint_stabilizer_card)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum compProdGLOrder compGLBody compGLBody_at
   upperArea upperAreaStep upperAreaStep_at
   parabolicStabOrder qMultinomial glOrder glOrder_parabolic)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal rowSum rowSumBody rowSumBody_at colSum colSumBody colSumBody_at
   totalByRows totalByCols)
open LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer
  (invUpperArea prodRowQMultinomial prodColQMultinomial twoFlagStabOrder
   parabolicStab_twoFlag_row parabolicStab_twoFlag_col)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds signed_sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum
  (permutes subst_permutes reindexes sum_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and reflection helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem subst_affineData {k r : ℕ} (σ : Fin k → PTm r) (p m t M X : PTm k) :
    Syn.subst σ (affineData p m t M X) =
      affineData (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ M) (Syn.subst σ X) := by
  simp [affineData, subst_pairT]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem inst2_one_eq (a b : PTm n) :
    inst2 (one : PTm 2) a b = one := by
  simp [inst2, one]

private theorem congrPairT {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem subspaceDim_congr_data {W : PTm 2} {p N z₁ z₂ : PTm n}
    (h : Γ ⊢[PRAAx] z₁ ≐ z₂) :
    Γ ⊢[PRAAx] subspaceDim W p N z₁ ≐ subspaceDim W p N z₂ := by
  ipra_rw [h] using [subst_subspaceDim]

private theorem glOrder_congr_dim {Q m₁ m₂ : PTm n} (h : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] glOrder Q m₁ ≐ glOrder Q m₂ := by
  ipra_rw [h] using [Combinatorics.ParabolicFlags.subst_glOrder]

private theorem size_congr_sq {p N₁ N₂ : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] size p N₁ N₁ ≐ size p N₂ N₂ := by
  ipra_rw [h] using [subst_size]

private theorem entry_congr_size {p N₁ N₂ A r c : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] entry p N₁ A r c ≐ entry p N₂ A r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_zero_of_size_eq {p N₁ N₂ A r c : PTm n}
    (h : Γ ⊢[PRAAx] N₁ ≐ N₂) (h0 : Γ ⊢[PRAAx] entry p N₂ A r c ≐ zero) :
    Γ ⊢[PRAAx] entry p N₁ A r c ≐ zero :=
  (entry_congr_size h).eqTrans h0

private theorem frameTest_congr_size {p N₁ N₂ A : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] frameTest p N₁ N₁ A ≐ frameTest p N₂ N₂ A := by
  ipra_rw [h] using [subst_frameTest]

private theorem one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := by
  show Γ ⊢[PRAAx] monus (succ zero) (succ a) ≐ zero
  exact (succ_monus_succ zero a).eqTrans (zero_monus a)

private theorem one_le_pw_local {p : PTm n} (h1 : Γ ⊢[PRAAx] le one p) (k : PTm n) :
    Γ ⊢[PRAAx] le one (pw p k) := by
  ipra_induct k using [subst_le, subst_pw_local, subst_one_local]
  · exact le_congr (.eqRefl one) (pw_zero p).eqSymm (le_refl one)
  · ipra_step [ih] with [h1] using [subst_le, subst_pw_local, subst_one_local]
    ipra_scope m sh Δ shifting [p]
    have hs1 : Δ ⊢[PRAAx] le (one * one) (p' * one) := mul_le_mul_right one h1
    have hs2 : Δ ⊢[PRAAx] le (p' * one) (p' * pw p' m) := mul_le_mul_left p' ih
    have hs3 : Δ ⊢[PRAAx] le (p' * pw p' m) (pw p' m * p') :=
      le_congr (.eqRefl _) (mul_comm p' (pw p' m)) (le_refl _)
    exact le_congr (one_mul one) (pw_succ p' m).eqSymm (le_trans (le_trans hs1 hs2) hs3)

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  (monus_zero a).eqSymm.eqTrans ((succ_monus_succ a zero).eqSymm.eqTrans h)

private theorem compSum_mono_le (w : PTm 2) {a b x : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (compSum w a x) (compSum w b x) := by
  have hsp := sum_split_of_eq w (x := x) (eq_add_of_le hab)
  exact le_congr (.eqRefl _) hsp.eqSymm (le_add_right _ _)

private theorem compSum_congr_bounded {w₁ w₂ : PTm 2} {k x₁ x₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] compSum w₁ k x₁ ≐ compSum w₂ k x₂ :=
  sum_congr_bounded w₁ w₂ x₁ x₂ k h

private theorem all_lt_at {w₁ w₂ : PTm 2} {k x₁ x₂ j : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂)))
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inst2 w₁ j x₁ ≐ inst2 w₂ j x₂ := by
  have hq := Prf.allE j h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
    Syn.subst_var, Syn.inst_zero, Syn.shift, subst_inst_shift_raw] at hq
  exact hq.impE hj

private theorem upperArea_congr_bounded {w₁ w₂ : PTm 2} {k x₁ x₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] upperArea w₁ k x₁ ≐ upperArea w₂ k x₂ := by
  unfold upperArea
  refine sum_congr_bounded (upperAreaStep w₁) (upperAreaStep w₂) x₁ x₂ k ?_
  ipra_enter [hj] with [h] using [subst_lt, subst_inst2, subst_up_shift_raw]
  ipra_scope j sh Δ shifting [k, x₁, x₂]
  have hpref : Δ ⊢[PRAAx] compSum w₁ j x₁' ≐ compSum w₂ j x₂' := by
    refine compSum_congr_bounded ?_
    ipra_enter [hl] with [h, hj] using [subst_lt, subst_inst2, subst_up_shift_raw]
    ipra_scope l sh2 Δ2 shifting [j, k', x₁', x₂']
    exact all_lt_at h (lt_of_lt_of_le hl (le_of_lt hj))
  have hcur : Δ ⊢[PRAAx] inst2 w₁ j x₁' ≐ inst2 w₂ j x₂' := all_lt_at h hj
  exact (upperAreaStep_at w₁ j x₁').eqTrans
    ((congrMul hpref hcur).eqTrans (upperAreaStep_at w₂ j x₂').eqSymm)

private theorem compProdGLOrder_congr_bounded {w₁ w₂ : PTm 2} {Q k x₁ x₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] compProdGLOrder w₁ Q k x₁ ≐ compProdGLOrder w₂ Q k x₂ := by
  unfold compProdGLOrder
  refine prod_congr_bounded (compGLBody w₁) (compGLBody w₂) (pairT Q x₁) (pairT Q x₂) k ?_
  ipra_enter [hj] with [h] using [subst_lt, subst_inst2, subst_pairT, subst_up_shift_raw]
  ipra_scope j sh Δ shifting [Q, k, x₁, x₂]
  have hcur : Δ ⊢[PRAAx] inst2 w₁ j x₁' ≐ inst2 w₂ j x₂' := all_lt_at h hj
  exact (compGLBody_at w₁ Q' x₁' j).eqTrans
    ((glOrder_congr_dim hcur).eqTrans (compGLBody_at w₂ Q' x₂' j).eqSymm)

private theorem parabolicStabOrder_congr_bounded {w₁ w₂ : PTm 2} {Q k x₁ x₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] parabolicStabOrder w₁ Q k x₁ ≐ parabolicStabOrder w₂ Q k x₂ :=
  congrMul (congrAp2 powF (upperArea_congr_bounded h) (.eqRefl Q))
    (compProdGLOrder_congr_bounded h)

private theorem isGL_congr_size {p N₁ N₂ A : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    (Γ ⊢[PRAAx] isGL p N₁ A) ↔ (Γ ⊢[PRAAx] isGL p N₂ A) := by
  constructor <;> intro hg
  · ipra_rw [h] at hg using [subst_isGL]; exact hg
  · ipra_rw [h.eqSymm] at hg using [subst_isGL]; exact hg

private theorem isMaskedBlockUpper_congr_mat {w M : PTm 2} {p k x zM A₁ A₂ : PTm n}
    (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A₁) ↔
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A₂) := by
  constructor <;> intro hm
  · ipra_rw [h] at hm using [subst_isMaskedBlockUpper]; exact hm
  · ipra_rw [h.eqSymm] at hm using [subst_isMaskedBlockUpper]; exact hm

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

private theorem isMaskedBlockUpper_of_all {w M : PTm 2} {p k x zM A : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (compSum w k x)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (compSum w k x))) ⟶
        (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1)) ⋎
          (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
                (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)) ⋏
            inst2 M (pairT
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)))
              (Syn.shift (Syn.shift zM)) ≐ zero)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift (compSum w k x))) (Syn.shift (Syn.shift A))
          (var 1) (var 0) ≐ zero))) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A := h

private theorem not_inst2_one_zero {m : ℕ} {Δ : List (Fm PTm m)} (a b : PTm m) :
    Δ ⊢[PRAAx] neg (inst2 (one : PTm 2) a b ≐ zero) := by
  rw [inst2_one_eq]
  exact .impI (one_ne_zero Fm.bot Prf.hyp0)

private theorem isTransitiveMask_one (k : PTm n) :
    Γ ⊢[PRAAx] isTransitiveMask (one : PTm 2) k zero := by
  unfold isTransitiveMask
  ipra_enter [_ha, _hb, _hc, _hab, _hbc, _hMab, _hMbc]
    using [subst_lt, subst_inst2, subst_pairT]
  exact not_inst2_one_zero _ _

private theorem isFlag_imp_N_zero {F : PTm 2} {p N z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N zero z) :
    Γ ⊢[PRAAx] N ≐ zero := by
  refine .orE (zero_or_succ N) Prf.hyp0 ?_
  let Δ := (N ≐ succ (pred N)) :: Γ
  have h1 : Δ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.wk.andE₁
  have hsz : Δ ⊢[PRAAx] le two (size p N one) := by
    have hpw : Δ ⊢[PRAAx] le p (pw p N) := by
      have hpN : Δ ⊢[PRAAx] pw p N ≐ pw p (succ (pred N)) :=
        congrAp2 powF Prf.hyp0 (.eqRefl p)
      have hmul : Δ ⊢[PRAAx] pw p (succ (pred N)) ≐ pw p (pred N) * p := pw_succ p (pred N)
      have hpos : Δ ⊢[PRAAx] le one (pw p (pred N)) := one_le_pw_local h1 (pred N)
      have hle : Δ ⊢[PRAAx] le (one * p) (pw p (pred N) * p) := mul_le_mul_right p hpos
      exact le_congr (one_mul p) (hpN.eqTrans hmul).eqSymm hle
    have hsz1 : Δ ⊢[PRAAx] size p N one ≐ pw p N := by
      unfold size
      exact (congrAp2 powF (.eqRefl one) (.eqRefl _)).eqTrans (pw_one (pw p N))
    exact le_congr (.eqRefl two) hsz1.eqSymm (le_trans hp.wk.andE₁ hpw)
  have htop := isFlag_top hF.wk hsz
  have hzero := isFlag_zero hF.wk hsz htop
  exact .botE _ (one_ne_zero _ hzero)

private theorem isFlag_preserves_of_N_zero {F : PTm 2} {p N s A z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (_hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hN : Γ ⊢[PRAAx] N ≐ zero) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] preservesFlag F p N s A z := by
  have h1 := le_trans Common.one_le_two hp
  have hsz0 : Γ ⊢[PRAAx] size p N N ≐ one := by
    unfold size
    exact (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_zero _)
  have hA0 : Γ ⊢[PRAAx] A ≐ zero := eq_zero_of_lt_one (lt_congr (.eqRefl A) hsz0 hA)
  have hu0 : Γ ⊢[PRAAx] unit p N ≐ zero := by
    have hlt := unit_lt N h1
    exact eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz0 hlt)
  have hAu : Γ ⊢[PRAAx] A ≐ unit p N := hA0.eqTrans hu0.eqSymm
  unfold preservesFlag
  ipra_enter [_hj] with [hAu, hp] using [subst_le, subst_preservesSubspace, subst_pairT]
  ipra_rw [hAu] using [subst_preservesSubspace]
  exact preservesSubspace_unit hp

private theorem isGL_of_N_zero {p N A : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] N ≐ zero)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] isGL p N A := by
  have hsz : Γ ⊢[PRAAx] size p N N ≐ one := by
    unfold size
    exact (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_zero _)
  have hlt_u := unit_lt N hp
  have hu0 : Γ ⊢[PRAAx] unit p N ≐ zero := eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz hlt_u)
  have hmul : Γ ⊢[PRAAx] mul p N N N (unit p N) A ≐ unit p N := by
    have hltm := mul_lt N N N (unit p N) A hp
    exact (eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz hltm)).eqTrans hu0.eqSymm
  exact .andI hA (frameTest_of hlt_u hmul)

private theorem conjInd_at (K : PTm 2) (p N P L z A : PTm n) :
    Γ ⊢[PRAAx] inst2 (conjInd K) A (pairT (conjIndData p N P L) z) ≐
      inst2 K (conjugate p N L P A) z := by
  have hEq : inst2 (conjInd K) A (pairT (conjIndData p N P L) z) =
      inst2 K (inst2 (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.conjEncBody) A
          (fstT (pairT (conjIndData p N P L) z)))
        (sndT (pairT (conjIndData p N P L) z)) := by
    rw [inst2_unfold]
    simp only [conjInd, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h1 : Γ ⊢[PRAAx]
      inst2 LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.conjEncBody A
        (fstT (pairT (conjIndData p N P L) z)) ≐
      conjugate p N L P A := by
    refine (congrInst2 _ (.eqRefl A) (fst_pair _ _)).eqTrans ?_
    ipra_eval [LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.conjEncBody,
      conjIndData, subst_conjugate]
  exact congrInst2 K h1 (snd_pair _ _)

private theorem blockOf_bounds {w : PTm 2} {k x r : PTm n}
    (hr : Γ ⊢[PRAAx] lt r (compSum w k x)) :
    Γ ⊢[PRAAx]
      le (compSum w (blockOf w k x r) x) r ⋏
      lt r (compSum w (succ (blockOf w k x r)) x) :=
  (blockOf_lt w hr).andE₂

private theorem embeds_of_permutes {p q : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] embeds p q N N z := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_permutes]
  ipra_scope i sh Δ shifting [N, z]
  exact .andI (range_at p N' z' i h.andE₁ hi)
    (inverse_at p q N' z' i h.andE₂.andE₂.andE₁ hi)

/-! ## Section 1 — Concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)` -/

/-- Packed parameter tuple `⟨⟨p, N⟩, z⟩` for a single flag `F`. -/
def flagData (p N z : PTm n) : PTm n :=
  pairT (pairT p N) z

ipra_subst flagData

/-- Step-dimension composition `j ↦ dim(F_{j+1}) ∸ dim(F_j)` with parameter `⟨⟨p, N⟩, z⟩`. -/
def flagStepWidth (F : PTm 2) : PTm 2 :=
  let x := var 1
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let z := sndT x
  monus (subspaceDim F p N (pairT (succ (var 0)) z))
    (subspaceDim F p N (pairT (var 0) z))

/-- Packed parameter tuple `⟨⟨⟨p, N⟩, s⟩, z⟩` for the single-flag parabolic stabilizer indicator. -/
def flagStabData (p N s z : PTm n) : PTm n :=
  pairT (pairT (pairT p N) s) z

ipra_subst flagStabData

/-- Indicator for matrices in `GL_N(𝔽_p)` whose `flagBasis`-conjugate is block-upper-triangular
for `flagStepWidth F` (i.e. `M = 1`). -/
def flagStabInd (F : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT (fstT a))
  let N := sndT (fstT (fstT a))
  let s := sndT (fstT a)
  let z := sndT a
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  let w := flagStepWidth F
  let x := flagData p N z
  let B := conjugate p N L P (var 0)
  frameTest p N N (var 0) * inst2 (maskedBlockUpperInd w (one : PTm 2)) B (mbuData p s x zero)

private theorem flagStabInd_at (F : PTm 2) (p N s z A : PTm n) :
    let P := sndT (flagBasisIter F p N z s)
    let L := frameInverse p N N P
    let w := flagStepWidth F
    let x := flagData p N z
    Γ ⊢[PRAAx] inst2 (flagStabInd F) A (flagStabData p N s z) ≐
      frameTest p N N A *
        inst2 (maskedBlockUpperInd w (one : PTm 2)) (conjugate p N L P A) (mbuData p s x zero) := by
  intro P L w x
  have hEq : inst2 (flagStabInd F) A (flagStabData p N s z) =
      frameTest (fstT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z)))) A *
      inst2 (maskedBlockUpperInd (flagStepWidth F) (one : PTm 2))
        (conjugate (fstT (fstT (fstT (flagStabData p N s z))))
          (sndT (fstT (fstT (flagStabData p N s z))))
          (frameInverse (fstT (fstT (fstT (flagStabData p N s z))))
            (sndT (fstT (fstT (flagStabData p N s z))))
            (sndT (fstT (fstT (flagStabData p N s z))))
            (sndT (flagBasisIter F (fstT (fstT (fstT (flagStabData p N s z))))
              (sndT (fstT (fstT (flagStabData p N s z))))
              (sndT (flagStabData p N s z))
              (sndT (fstT (flagStabData p N s z))))))
          (sndT (flagBasisIter F (fstT (fstT (fstT (flagStabData p N s z))))
            (sndT (fstT (fstT (flagStabData p N s z))))
            (sndT (flagStabData p N s z))
            (sndT (fstT (flagStabData p N s z))))) A)
        (mbuData (fstT (fstT (fstT (flagStabData p N s z))))
          (sndT (fstT (flagStabData p N s z)))
          (flagData (fstT (fstT (fstT (flagStabData p N s z))))
            (sndT (fstT (fstT (flagStabData p N s z))))
            (sndT (flagStabData p N s z)))
          zero) := by
    rw [inst2_unfold]
    simp only [flagStabInd, PTm.subst_mul, subst_frameTest, subst_inst2, subst_conjugate,
      subst_frameInverse, subst_flagBasisIter, subst_mbuData, subst_flagData,
      subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h_p : Γ ⊢[PRAAx] fstT (fstT (fstT (flagStabData p N s z))) ≐ p := by ipra_eval [flagStabData]
  have h_N : Γ ⊢[PRAAx] sndT (fstT (fstT (flagStabData p N s z))) ≐ N := by ipra_eval [flagStabData]
  have h_s : Γ ⊢[PRAAx] sndT (fstT (flagStabData p N s z)) ≐ s := by ipra_eval [flagStabData]
  have h_z : Γ ⊢[PRAAx] sndT (flagStabData p N s z) ≐ z := by ipra_eval [flagStabData]
  have hft : Γ ⊢[PRAAx] frameTest (fstT (fstT (fstT (flagStabData p N s z))))
      (sndT (fstT (fstT (flagStabData p N s z))))
      (sndT (fstT (fstT (flagStabData p N s z)))) A ≐ frameTest p N N A := by
    ipra_rw [h_p, h_N] using [subst_frameTest]
  have hB : Γ ⊢[PRAAx] conjugate (fstT (fstT (fstT (flagStabData p N s z))))
      (sndT (fstT (fstT (flagStabData p N s z))))
      (frameInverse (fstT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z))))
        (sndT (flagBasisIter F (fstT (fstT (fstT (flagStabData p N s z))))
          (sndT (fstT (fstT (flagStabData p N s z))))
          (sndT (flagStabData p N s z))
          (sndT (fstT (flagStabData p N s z))))))
      (sndT (flagBasisIter F (fstT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z))))
        (sndT (flagStabData p N s z))
        (sndT (fstT (flagStabData p N s z))))) A ≐ conjugate p N L P A := by
    ipra_rw [h_p, h_N, h_s, h_z] using
      [subst_conjugate, subst_frameInverse, subst_flagBasisIter, subst_sndT]
  have hD : Γ ⊢[PRAAx] mbuData (fstT (fstT (fstT (flagStabData p N s z))))
      (sndT (fstT (flagStabData p N s z)))
      (flagData (fstT (fstT (fstT (flagStabData p N s z))))
        (sndT (fstT (fstT (flagStabData p N s z))))
        (sndT (flagStabData p N s z)))
      zero ≐ mbuData p s x zero := by
    ipra_rw [h_p, h_N, h_s, h_z] using [subst_mbuData, subst_flagData]
  exact congrMul hft (congrInst2 (maskedBlockUpperInd w (one : PTm 2)) hB hD)

/-- 1. Pointwise evaluation of `flagStepWidth`. -/
theorem flagStepWidth_at (F : PTm 2) (p N z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (flagStepWidth F) j (flagData p N z) ≐
      monus (subspaceDim F p N (pairT (succ j) z)) (subspaceDim F p N (pairT j z)) := by
  have hEq : inst2 (flagStepWidth F) j (flagData p N z) =
      monus (subspaceDim F (fstT (fstT (flagData p N z))) (sndT (fstT (flagData p N z)))
          (pairT (succ j) (sndT (flagData p N z))))
        (subspaceDim F (fstT (fstT (flagData p N z))) (sndT (fstT (flagData p N z)))
          (pairT j (sndT (flagData p N z)))) := by
    rw [inst2_unfold]
    simp only [flagStepWidth, PTm.subst_monus, subst_subspaceDim, subst_pairT,
      PTm.subst_succ, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h_p : Γ ⊢[PRAAx] fstT (fstT (flagData p N z)) ≐ p := by ipra_eval [flagData]
  have h_N : Γ ⊢[PRAAx] sndT (fstT (flagData p N z)) ≐ N := by ipra_eval [flagData]
  have h_z : Γ ⊢[PRAAx] sndT (flagData p N z) ≐ z := by ipra_eval [flagData]
  ipra_rw [h_p, h_N, h_z] using [PTm.subst_monus, subst_subspaceDim, subst_pairT]

/-- 2. For `t ≤ s`, the prefix sum of `flagStepWidth F` equals `subspaceDim F p N (pairT t z)`. -/
theorem compSum_flagStepWidth_eq_dim {F : PTm 2} {p N s z t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] compSum (flagStepWidth F) t (flagData p N z) ≐
      subspaceDim F p N (pairT t z) := by
  have hgen : Γ ⊢[PRAAx] le t s ⟶
      compSum (flagStepWidth F) t (flagData p N z) ≐ subspaceDim F p N (pairT t z) := by
    ipra_induct t using [subst_le, subst_compSum_local, subst_flagData, subst_subspaceDim, subst_pairT]
    · ipra_enter [_h0] with [hp, hF]
        using [subst_compSum_local, subst_flagData, subst_subspaceDim, subst_pairT]
      unfold compSum
      exact (sum_zero (flagStepWidth F) _).eqTrans (isFlag_dim_zero hp hF).eqSymm
    · ipra_step [ih] with [hp, hF]
        using [subst_le, subst_compSum_local, subst_flagData, subst_subspaceDim, subst_pairT]
      ipra_scope m sh Δ shifting [p, N, s, z]
      refine .impI ?_
      let Δm := le (succ m) s' :: Δ
      have hlt : Δm ⊢[PRAAx] lt m s' := Prf.hyp0
      have hxs : Syn.subst (fun k => var k.succ) (flagData p N z) = flagData p' N' z' := by
        dsimp only [p', N', z', Syn.shift]; simp only [subst_flagData]
      have hih' : Δm ⊢[PRAAx] le m s' ⟶
          compSum (flagStepWidth F) m (flagData p' N' z') ≐ subspaceDim F p' N' (pairT m z') := ih.wk
      have hprev : Δm ⊢[PRAAx] compSum (flagStepWidth F) m (flagData p' N' z') ≐
          subspaceDim F p' N' (pairT m z') := hih'.impE (le_of_lt hlt)
      have hmono : Δm ⊢[PRAAx] le (subspaceDim F p' N' (pairT m z'))
          (subspaceDim F p' N' (pairT (succ m) z')) :=
        subspace_dim_le_of_subset hp.wk
          (isFlag_subspace hF.wk (le_of_lt hlt))
          (isFlag_subspace hF.wk hlt)
          (isFlag_step hF.wk hlt)
      have hstep := flagStepWidth_at (Γ := Δm) F p' N' z' m
      have hsum : Δm ⊢[PRAAx] compSum (flagStepWidth F) (succ m) (flagData p' N' z') ≐
          subspaceDim F p' N' (pairT m z') +
          monus (subspaceDim F p' N' (pairT (succ m) z')) (subspaceDim F p' N' (pairT m z')) := by
        unfold compSum
        exact (sum_succ (flagStepWidth F) m (flagData p' N' z')).eqTrans (congrAdd hprev hstep)
      exact hsum.eqTrans (eq_add_of_le hmono).eqSymm
  exact hgen.impE ht

/-- 3. For `t ≤ s`, the prefix sum of `flagStepWidth F` equals the adapted basis cursor
`fstT (flagBasisIter F p N z t)`. -/
theorem compSum_flagStepWidth_eq_iter {F : PTm 2} {p N s z t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] compSum (flagStepWidth F) t (flagData p N z) ≐
      fstT (flagBasisIter F p N z t) := by
  have hdim := compSum_flagStepWidth_eq_dim hp hF ht
  have spec := (flagBasis_spec hp hF).andE₂.andE₂
  have ht_spec := Prf.allE t spec
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
    subst_fstT, subst_sndT, subst_subspaceDim, subst_size, subst_frameTest,
    subst_pairT, subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ht_spec
  exact hdim.eqTrans (ht_spec.impE ht).andE₁.eqSymm

private theorem flag_mbu_iff_preserves {F : PTm 2} {p N s z A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    let w := flagStepWidth F
    let x := flagData p N z
    let P := sndT (flagBasisIter F p N z s)
    let L := frameInverse p N N P
    (Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p s x zero (conjugate p N L P A)) ↔
    (Γ ⊢[PRAAx] preservesFlag F p N s A z) := by
  intro w x P L
  have _ := hA
  have hsumN : Γ ⊢[PRAAx] compSum w s x ≐ N :=
    (compSum_flagStepWidth_eq_iter hp hF (le_refl s)).eqTrans (flagBasis_spec hp hF).andE₁
  constructor
  · intro hm
    refine (flag_stabilizer_iff hp hF).mpr ?_
    ipra_enter [hj, hrN, hc, hr] with [hm, hsumN, hp, hF]
      using [subst_le, subst_lt, subst_flagBasisIter, subst_fstT, subst_entry, subst_conjugate]
    let p3 := Syn.shift (Syn.shift (Syn.shift p))
    let N3 := Syn.shift (Syn.shift (Syn.shift N))
    let s3 := Syn.shift (Syn.shift (Syn.shift s))
    let z3 := Syn.shift (Syn.shift (Syn.shift z))
    let A3 := Syn.shift (Syn.shift (Syn.shift A))
    let P3 := sndT (flagBasisIter F p3 N3 z3 s3)
    let L3 := frameInverse p3 N3 N3 P3
    let x3 := flagData p3 N3 z3
    let j : PTm (n + 3) := var 2
    let r : PTm (n + 3) := var 1
    let c : PTm (n + 3) := var 0
    have hdj := compSum_flagStepWidth_eq_iter hp hF hj
    have hxs : Syn.shift (Syn.shift (Syn.shift x)) = x3 := by
      dsimp only [x, x3, p3, N3, z3, Syn.shift]; simp only [subst_flagData]
    have hsumN3 := (compSum_flagStepWidth_eq_iter hp hF (le_refl s3)).eqTrans (flagBasis_spec hp hF).andE₁
    have hc_bound := lt_of_lt_of_le hc (le_of_lt (lt_of_le_of_lt hr hrN))
    have hrC := lt_congr (.eqRefl r) hsumN3.eqSymm hrN
    have hcC := lt_congr (.eqRefl c) hsumN3.eqSymm hc_bound
    have hlow := (blockOf_bounds (w := w) hcC).andE₁
    have hup := (blockOf_bounds (w := w) hrC).andE₂
    have hbc_lt_aux : ∀ {Δ : List (Fm PTm (n + 3))} {c' j' b' : PTm (n + 3)},
        (Δ ⊢[PRAAx] le (compSum w b' x3) c') →
        (Δ ⊢[PRAAx] lt c' (compSum w j' x3)) →
        (Δ ⊢[PRAAx] lt b' j') := fun h1 h2 =>
      .orE (lt_or_le _ _) Prf.hyp0
        (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le h2.wk (le_trans (compSum_mono_le w (x := x3) Prf.hyp0) h1.wk))))
    have hbr_ge_aux : ∀ {Δ : List (Fm PTm (n + 3))} {r' j' b' : PTm (n + 3)},
        (Δ ⊢[PRAAx] lt r' (compSum w (succ b') x3)) →
        (Δ ⊢[PRAAx] le (compSum w j' x3) r') →
        (Δ ⊢[PRAAx] le j' b') := fun h1 h2 =>
      .orE (lt_or_le _ _)
        (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le h1.wk (le_trans (compSum_mono_le w (x := x3) Prf.hyp0) h2.wk))))
        Prf.hyp0
    have hbc_lt := hbc_lt_aux hlow (lt_congr (.eqRefl c) hdj.eqSymm hc)
    have hbr_ge := hbr_ge_aux hup (le_congr hdj.eqSymm (.eqRefl r) hr)
    have hLs : Syn.shift (Syn.shift (Syn.shift L)) = L3 := by
      dsimp only [L, L3, P, P3, p3, N3, s3, z3, Syn.shift]
      simp only [subst_frameInverse, subst_sndT, subst_flagBasisIter]
    have hPs : Syn.shift (Syn.shift (Syn.shift P)) = P3 := by
      dsimp only [P, P3, p3, N3, s3, z3, Syn.shift]
      simp only [subst_sndT, subst_flagBasisIter]
    have hms := hm
    dsimp only [p3, N3, s3, A3, Syn.shift] at hxs hLs hPs hms ⊢
    rw [hxs, hLs, hPs] at hms
    have hent := isMaskedBlockUpper_at hms hrC hcC (.orI₁ (lt_of_lt_of_le hbc_lt hbr_ge))
    exact entry_zero_of_size_eq hsumN3.eqSymm hent
  · intro hpres
    refine isMaskedBlockUpper_of_all ?_
    ipra_enter [hr, hc, hforb] with [hpres, hsumN, hp, hF]
      using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_conjugate,
             subst_inst2, subst_pairT]
    let p2 := Syn.shift (Syn.shift p)
    let N2 := Syn.shift (Syn.shift N)
    let s2 := Syn.shift (Syn.shift s)
    let z2 := Syn.shift (Syn.shift z)
    let A2 := Syn.shift (Syn.shift A)
    let x2 := Syn.shift (Syn.shift x)
    let r : PTm (n + 2) := var 1
    let c : PTm (n + 2) := var 0
    have hxs : x2 = flagData p2 N2 z2 := by
      dsimp only [x2, x, p2, N2, z2, Syn.shift]; simp only [subst_flagData]
    let Δ2 := (lt (blockOf w s2 x2 c) (blockOf w s2 x2 r) ⋎
        (lt (blockOf w s2 x2 r) (blockOf w s2 x2 c) ⋏
          inst2 (one : PTm 2) (pairT (blockOf w s2 x2 r) (blockOf w s2 x2 c)) zero ≐ zero)) ::
      lt c (compSum w s2 x2) :: lt r (compSum w s2 x2) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hsumN2 : Δ2 ⊢[PRAAx] compSum w s2 x2 ≐ N2 := by
      have hh := (compSum_flagStepWidth_eq_iter hp hF (le_refl s2)).eqTrans (flagBasis_spec hp hF).andE₁
      dsimp only [p2, N2, s2, z2, Syn.shift] at hxs hh ⊢
      rw [hxs]; exact hh
    have hbc_lt_br := Prf.orE hforb Prf.hyp0 (.botE _ ((not_inst2_one_zero _ _).impE Prf.hyp0.andE₂))
    have hbr_lt := (blockOf_lt w hr).andE₁
    let j := succ (blockOf w s2 x2 c)
    have hj_le_br := hbc_lt_br
    have hj_le_s := le_trans hj_le_br (le_of_lt hbr_lt)
    have hdj : Δ2 ⊢[PRAAx] compSum w j x2 ≐ fstT (flagBasisIter F p2 N2 z2 j) := by
      have hh := compSum_flagStepWidth_eq_iter hp hF hj_le_s
      dsimp only [p2, N2, s2, z2, Syn.shift] at hxs hh ⊢
      rw [hxs]; exact hh
    have hrb := blockOf_bounds (w := w) hr
    have hcb := blockOf_bounds (w := w) hc
    have hc_dj := lt_congr (.eqRefl c) hdj hcb.andE₂
    have hr_dj := le_congr hdj (.eqRefl r) (le_trans (compSum_mono_le w (x := x2) hj_le_br) hrb.andE₁)
    have hrN := lt_congr (.eqRefl r) hsumN2 hr
    have hent := flag_stabilizer_entry_zero hp hF hpres hj_le_s hr_dj hrN hc_dj
    have hLs : Syn.shift (Syn.shift L) = frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 s2)) := by
      dsimp only [L, P, p2, N2, s2, z2, Syn.shift]
      simp only [subst_frameInverse, subst_sndT, subst_flagBasisIter]
    have hPs : Syn.shift (Syn.shift P) = sndT (flagBasisIter F p2 N2 z2 s2) := by
      dsimp only [P, p2, N2, s2, z2, Syn.shift]
      simp only [subst_sndT, subst_flagBasisIter]
    have hres := entry_zero_of_size_eq hsumN2 hent
    dsimp only [p2, N2, s2, z2, A2, Syn.shift] at hLs hPs
    dsimp only [L, P, Syn.shift] at hLs hPs hres ⊢
    rw [← hLs, ← hPs] at hres
    exact hres

/-- 4. Exact indicator reflection for the concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)`. -/
theorem flagStabInd_eq_one_iff {F : PTm 2} {p N s z A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] inst2 (flagStabInd F) A (flagStabData p N s z) ≐ one) ↔
    (Γ ⊢[PRAAx] isGL p N A ⋏ preservesFlag F p N s A z) := by
  let w := flagStepWidth F
  let x := flagData p N z
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  let B := conjugate p N L P A
  have hat := flagStabInd_at (Γ := Γ) F p N s z A
  have hmb_iff := flag_mbu_iff_preserves hp hF hA
  constructor
  · intro hone
    have hprod := hat.eqSymm.eqTrans hone
    have hft1 : Γ ⊢[PRAAx] frameTest p N N A ≐ one :=
      .orE (frameTest_cases p N N A)
        (.botE _ (one_ne_zero _ (hprod.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))))
        Prf.hyp0
    have hmb1 : Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w (one : PTm 2)) B (mbuData p s x zero) ≐ one :=
      (one_mul _).eqSymm.eqTrans ((congrMul hft1.eqSymm (.eqRefl _)).eqTrans hprod)
    have hmbu := (maskedBlockUpperInd_eq_one_iff w (one : PTm 2) p s x zero B).mp hmb1
    exact .andI (.andI hA hft1) (hmb_iff.mp hmbu)
  · intro h
    have hmbu := hmb_iff.mpr h.andE₂
    have hmb1 := (maskedBlockUpperInd_eq_one_iff w (one : PTm 2) p s x zero B).mpr hmbu
    exact hat.eqTrans ((congrMul h.andE₁.andE₂ hmb1).eqTrans (one_mul one))

/-- 5. Exact cardinality of the concrete single-flag parabolic stabilizer equals
`ParabolicFlags.parabolicStabOrder`. -/
theorem flag_stabilizer_card {F : PTm 2} {p N s z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    Γ ⊢[PRAAx] rank (flagStabInd F) (size p N N) (flagStabData p N s z) ≐
      parabolicStabOrder (flagStepWidth F) p s (flagData p N z) := by
  let w := flagStepWidth F
  let x := flagData p N z
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (flagBasis_spec hp hF).andE₂.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum w s x ≐ N :=
    (compSum_flagStepWidth_eq_iter hp hF (le_refl s)).eqTrans (flagBasis_spec hp hF).andE₁
  have hrank_eq : Γ ⊢[PRAAx]
      rank (flagStabInd F) (size p N N) (flagStabData p N s z) ≐
      rank (conjInd (maskedBlockUpperGLInd w (one : PTm 2))) (size p N N)
        (pairT (conjIndData p N P L) (mbuData p s x zero)) := by
    refine sum_congr_bounded (sgB (flagStabInd F))
      (sgB (conjInd (maskedBlockUpperGLInd w (one : PTm 2)))) _ _ (size p N N) ?_
    ipra_enter [hA] with [hp, hbc, hsumN] using [subst_lt, subst_inst2, subst_pairT, subst_size, subst_compSum_local]
    rw [inst2_sgB, inst2_sgB]
    refine Common.congrSg ?_
    let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s; let z' := Syn.shift z
    let P' := Syn.shift P; let L' := Syn.shift L; let x' := Syn.shift x
    let A : PTm (n + 1) := var 0
    let B := conjugate p' N' L' P' A
    let dA := mbuData p' s' x' zero
    let ΔA := lt A (size p' N' N') :: Γ.map Fm.shift
    have hL1 := flagStabInd_at (Γ := ΔA) F p' N' s' z' A
    have hR1 := conjInd_at (Γ := ΔA) (maskedBlockUpperGLInd w (one : PTm 2)) p' N' P' L' dA A
    have hR2 : ΔA ⊢[PRAAx]
        inst2 (maskedBlockUpperGLInd w (one : PTm 2)) B dA ≐
        frameTest p' (compSum w s' x') (compSum w s' x') B *
        inst2 (maskedBlockUpperInd w (one : PTm 2)) B dA := by
      have hEq : inst2 (maskedBlockUpperGLInd w (one : PTm 2)) B dA =
          frameTest (fstT (fstT dA)) (compSum w (sndT (fstT dA)) (fstT (sndT dA)))
            (compSum w (sndT (fstT dA)) (fstT (sndT dA))) B *
          inst2 (maskedBlockUpperInd w (one : PTm 2)) B dA := by
        rw [inst2_unfold]
        simp only [maskedBlockUpperGLInd, PTm.subst_mul, subst_frameTest, subst_compSum_local,
          subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hEq]
      have h_p : ΔA ⊢[PRAAx] fstT (fstT dA) ≐ p' := by ipra_eval [dA, mbuData]
      have h_k : ΔA ⊢[PRAAx] sndT (fstT dA) ≐ s' := by ipra_eval [dA, mbuData]
      have h_x : ΔA ⊢[PRAAx] fstT (sndT dA) ≐ x' := by ipra_eval [dA, mbuData]
      have hft : ΔA ⊢[PRAAx] frameTest (fstT (fstT dA))
          (compSum w (sndT (fstT dA)) (fstT (sndT dA)))
          (compSum w (sndT (fstT dA)) (fstT (sndT dA))) B ≐
          frameTest p' (compSum w s' x') (compSum w s' x') B := by
        ipra_rw [h_p, h_k, h_x] using [subst_frameTest, subst_compSum_local]
      exact congrMul hft (.eqRefl _)
    have hft_eq : ΔA ⊢[PRAAx] frameTest p' N' N' A ≐
        frameTest p' (compSum w s' x') (compSum w s' x') B := by
      refine (?_ : ΔA ⊢[PRAAx] frameTest p' N' N' A ≐ frameTest p' N' N' B).eqTrans
        (frameTest_congr_size hsumN.eqSymm)
      refine .orE (frameTest_cases p' N' N' A) ?_ ?_
      · let Δ0 := (frameTest p' N' N' A ≐ zero) :: ΔA
        have hB0 : Δ0 ⊢[PRAAx] frameTest p' N' N' B ≐ zero := by
          refine .orE (frameTest_cases p' N' N' B) Prf.hyp0 ?_
          let Δ01 := (frameTest p' N' N' B ≐ one) :: Δ0
          have hgA := (isGL_conjugate_iff (Γ := Δ01) hp.andE₁.wk.wk hbc.wk.wk hA.wk.wk).mp
            (.andI (conjugate_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁.wk.wk)) Prf.hyp0)
          exact .botE _ (one_ne_zero _ (hgA.andE₂.eqSymm.eqTrans Prf.hyp1))
        exact Prf.hyp0.eqTrans hB0.eqSymm
      · let Δ1 := (frameTest p' N' N' A ≐ one) :: ΔA
        have hgB := (isGL_conjugate_iff (Γ := Δ1) hp.andE₁.wk hbc.wk hA.wk).mpr
          (.andI hA.wk Prf.hyp0)
        exact Prf.hyp0.eqTrans hgB.andE₂.eqSymm
    have hLs : L' = frameInverse p' N' N' (sndT (flagBasisIter F p' N' z' s')) := by
      dsimp only [L', P', L, P, p', N', s', z', Syn.shift]
      simp only [subst_frameInverse, subst_sndT, subst_flagBasisIter]
    have hPs : P' = sndT (flagBasisIter F p' N' z' s') := by
      dsimp only [P', P, p', N', s', z', Syn.shift]
      simp only [subst_sndT, subst_flagBasisIter]
    have hxs : x' = flagData p' N' z' := by
      dsimp only [x', x, p', N', z', Syn.shift]; simp only [subst_flagData]
    dsimp only [P, L, w, x] at hL1; rw [← hLs, ← hPs, ← hxs] at hL1
    exact hL1.eqTrans ((congrMul hft_eq (.eqRefl _)).eqTrans (hR2.eqSymm.eqTrans hR1.eqSymm))
  have hconj := rank_conjInd_eq (maskedBlockUpperGLInd w (one : PTm 2)) hp.andE₁ hbc
    (z := mbuData p s x zero)
  have hpar := parabolic_gl_card w (k := s) (x := x) hp
  exact hrank_eq.eqTrans (hconj.eqTrans
    ((congrAp2 (sumF (sgB (maskedBlockUpperGLInd w (one : PTm 2)))) (size_congr_sq hsumN.eqSymm)
      (.eqRefl _)).eqTrans hpar))

/-- 6. The concrete single-flag parabolic stabilizer is closed under matrix multiplication. -/
theorem flag_stabilizer_mul {F : PTm 2} {p N s z A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (_hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hA : Γ ⊢[PRAAx] preservesFlag F p N s A z)
    (hB : Γ ⊢[PRAAx] preservesFlag F p N s B z) :
    Γ ⊢[PRAAx] preservesFlag F p N s (mul p N N N A B) z := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  unfold preservesFlag
  ipra_enter [hj] with [h1, hA, hB] using [subst_le, subst_preservesSubspace, subst_mul, subst_pairT]
  exact preservesSubspace_mul h1
    (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.preservesFlag_at hA hj)
    (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.preservesFlag_at hB hj)

/-- 7. The concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)` is closed under matrix inversion. -/
theorem flag_stabilizer_inv {F : PTm 2} {p N s z A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hA : Γ ⊢[PRAAx] isGL p N A)
    (hstab : Γ ⊢[PRAAx] preservesFlag F p N s A z) :
    Γ ⊢[PRAAx] preservesFlag F p N s (frameInverse p N N A) z := by
  let w := flagStepWidth F
  let x := flagData p N z
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  let B := conjugate p N L P A
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (flagBasis_spec hp hF).andE₂.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum w s x ≐ N :=
    (compSum_flagStepWidth_eq_iter hp hF (le_refl s)).eqTrans (flagBasis_spec hp hF).andE₁
  have hmbuB := (flag_mbu_iff_preserves hp hF hA.andE₁).mpr hstab
  have hglB := (isGL_congr_size hsumN.eqSymm).mp
    ((isGL_conjugate_iff hp.andE₁ hbc hA.andE₁).mpr hA)
  have hmbuBinv := maskedBlockUpper_inv w (one : PTm 2) hp
    (isTransitiveMask_one s) hglB hmbuB
  have hfinv_eq : Γ ⊢[PRAAx] frameInverse p (compSum w s x) (compSum w s x) B ≐
      frameInverse p N N B := by
    ipra_rw [hsumN] using [subst_frameInverse]
  have hcfinv := conjugate_frameInverse hp.andE₁ hbc hA
  have hmbu_inv := (isMaskedBlockUpper_congr_mat (hfinv_eq.eqTrans hcfinv.eqSymm)).mp hmbuBinv
  exact (flag_mbu_iff_preserves hp hF (frameInverse_spec hA.andE₂).andE₁).mp hmbu_inv

/-! ## Section 2 — Concrete two-flag marginals & parabolic/Bruhat orbit-size factorizations -/

/-- 8. Row sums of the two-flag cell dimension table recover `flagStepWidth F`. -/
theorem twoFlag_rowSum_eq_flagStepWidth {F G : PTm 2} {p N r s zF zG i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx]
      rowSum (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG) ≐
      inst2 (flagStepWidth F) i (flagData p N zF) := by
  let D := twoFlagDimTable F G
  let xFG := twoFlagData p N zF zG
  have hsup := twoFlag_gridSupermod hp hF hG
  have hzl := twoFlag_gridZeroLeft hp hF hG
  have hzt := twoFlag_gridZeroTop hp hF hG
  refine .orE (zero_or_succ s) ?_ ?_
  · let Δ := (s ≐ zero) :: Γ
    have hG0 : Δ ⊢[PRAAx] isFlag G p N zero zG := by
      have hGw : Δ ⊢[PRAAx] isFlag G p N s zG := hG.wk
      have hs0 : Δ ⊢[PRAAx] s ≐ zero := Prf.hyp0
      ipra_rw [hs0] at hGw using [subst_isFlag]; exact hGw
    have hN0 := isFlag_imp_N_zero hp.wk hG0
    have hFi : Δ ⊢[PRAAx] _ := isFlag_subspace (Γ := Δ) hF.wk (le_of_lt hi.wk)
    have hFi1 : Δ ⊢[PRAAx] _ := isFlag_subspace (Γ := Δ) hF.wk hi.wk
    have hdim_le : Δ ⊢[PRAAx] subspaceDim F p N (pairT i zF) ≐ zero := by
      have h := isFlag_dim_top (Γ := Δ) hp.wk hF.wk
      exact le_antisymm
        (le_congr (.eqRefl _) (h.eqTrans hN0)
          (subspace_dim_le_of_subset hp.wk hFi (isFlag_subspace hF.wk (le_refl r))
            (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_le hF.wk (le_of_lt hi.wk) (le_refl r))))
        (zero_le _)
    have hdim_le1 : Δ ⊢[PRAAx] subspaceDim F p N (pairT (succ i) zF) ≐ zero := by
      have h := isFlag_dim_top (Γ := Δ) hp.wk hF.wk
      exact le_antisymm
        (le_congr (.eqRefl _) (h.eqTrans hN0)
          (subspace_dim_le_of_subset hp.wk hFi1 (isFlag_subspace hF.wk (le_refl r))
            (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_le hF.wk hi.wk (le_refl r))))
        (zero_le _)
    have hrow0 : Δ ⊢[PRAAx] rowSum (cellDimBody D) s i xFG ≐ zero := by
      unfold rowSum LeanProofs.IPRA.Combinatorics.ParabolicFlags.vecSum
      exact (congrAp2 (sumF (cellDimBody D)) Prf.hyp0 (.eqRefl _)).eqTrans (sum_zero _ _)
    have hfw0 : Δ ⊢[PRAAx] inst2 (flagStepWidth F) i (flagData p N zF) ≐ zero :=
      (flagStepWidth_at F p N zF i).eqTrans
        ((congrMonus hdim_le1 hdim_le).eqTrans (monus_zero zero))
    exact hrow0.eqTrans hfw0.eqSymm
  · let Δ := (s ≐ succ (pred s)) :: Γ
    have hj0 : Δ ⊢[PRAAx] lt zero s :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred s))
    have hmarg := (cellDim_rowSum_colSum_eq D hsup.wk hzl.wk hzt.wk hi.wk hj0).andE₁
    have hr0 := twoFlag_dimTable_right_edge (Γ := Δ) hp.wk hF.wk hG.wk (le_of_lt hi.wk)
    have hr1 := twoFlag_dimTable_right_edge (Γ := Δ) hp.wk hF.wk hG.wk hi.wk
    have hadd : Δ ⊢[PRAAx] rowSum (cellDimBody D) s i xFG + subspaceDim F p N (pairT i zF) ≐
        subspaceDim F p N (pairT (succ i) zF) :=
      (congrAdd (.eqRefl _) hr0.eqSymm).eqTrans (hmarg.eqTrans hr1)
    have hmon := (add_monus _ _).eqSymm.eqTrans (congrMonus hadd (.eqRefl _))
    exact hmon.eqTrans (flagStepWidth_at F p N zF i).eqSymm

/-- 9. Column sums of the two-flag cell dimension table recover `flagStepWidth G`. -/
theorem twoFlag_colSum_eq_flagStepWidth {F G : PTm 2} {p N r s zF zG j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx]
      colSum (cellDimBody (twoFlagDimTable F G)) r j (twoFlagData p N zF zG) ≐
      inst2 (flagStepWidth G) j (flagData p N zG) := by
  let D := twoFlagDimTable F G
  let xFG := twoFlagData p N zF zG
  have hsup := twoFlag_gridSupermod hp hF hG
  have hzl := twoFlag_gridZeroLeft hp hF hG
  have hzt := twoFlag_gridZeroTop hp hF hG
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ := (r ≐ zero) :: Γ
    have hF0 : Δ ⊢[PRAAx] isFlag F p N zero zF := by
      have hFw : Δ ⊢[PRAAx] isFlag F p N r zF := hF.wk
      have hr0 : Δ ⊢[PRAAx] r ≐ zero := Prf.hyp0
      ipra_rw [hr0] at hFw using [subst_isFlag]; exact hFw
    have hN0 := isFlag_imp_N_zero hp.wk hF0
    have hGj : Δ ⊢[PRAAx] _ := isFlag_subspace (Γ := Δ) hG.wk (le_of_lt hj.wk)
    have hGj1 : Δ ⊢[PRAAx] _ := isFlag_subspace (Γ := Δ) hG.wk hj.wk
    have hdim_le : Δ ⊢[PRAAx] subspaceDim G p N (pairT j zG) ≐ zero := by
      have h := isFlag_dim_top (Γ := Δ) hp.wk hG.wk
      exact le_antisymm
        (le_congr (.eqRefl _) (h.eqTrans hN0)
          (subspace_dim_le_of_subset hp.wk hGj (isFlag_subspace hG.wk (le_refl s))
            (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_le hG.wk (le_of_lt hj.wk) (le_refl s))))
        (zero_le _)
    have hdim_le1 : Δ ⊢[PRAAx] subspaceDim G p N (pairT (succ j) zG) ≐ zero := by
      have h := isFlag_dim_top (Γ := Δ) hp.wk hG.wk
      exact le_antisymm
        (le_congr (.eqRefl _) (h.eqTrans hN0)
          (subspace_dim_le_of_subset hp.wk hGj1 (isFlag_subspace hG.wk (le_refl s))
            (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_le hG.wk hj.wk (le_refl s))))
        (zero_le _)
    have hcol0 : Δ ⊢[PRAAx] colSum (cellDimBody D) r j xFG ≐ zero := by
      unfold colSum LeanProofs.IPRA.Combinatorics.ParabolicFlags.vecSum
      exact (congrAp2 (sumF _) Prf.hyp0 (.eqRefl _)).eqTrans (sum_zero _ _)
    have hgw0 : Δ ⊢[PRAAx] inst2 (flagStepWidth G) j (flagData p N zG) ≐ zero :=
      (flagStepWidth_at G p N zG j).eqTrans
        ((congrMonus hdim_le1 hdim_le).eqTrans (monus_zero zero))
    exact hcol0.eqTrans hgw0.eqSymm
  · let Δ := (r ≐ succ (pred r)) :: Γ
    have hi0 : Δ ⊢[PRAAx] lt zero r :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred r))
    have hmarg := (cellDim_rowSum_colSum_eq D hsup.wk hzl.wk hzt.wk hi0 hj.wk).andE₂
    have hb0 := twoFlag_dimTable_bottom_edge (Γ := Δ) hp.wk hF.wk hG.wk (le_of_lt hj.wk)
    have hb1 := twoFlag_dimTable_bottom_edge (Γ := Δ) hp.wk hF.wk hG.wk hj.wk
    have hadd : Δ ⊢[PRAAx] colSum (cellDimBody D) r j xFG + subspaceDim G p N (pairT j zG) ≐
        subspaceDim G p N (pairT (succ j) zG) :=
      (congrAdd (.eqRefl _) hb0.eqSymm).eqTrans (hmarg.eqTrans hb1)
    have hmon := (add_monus _ _).eqSymm.eqTrans (congrMonus hadd (.eqRefl _))
    exact hmon.eqTrans (flagStepWidth_at G p N zG j).eqSymm

/-- 10. Single-flag stabilizer cardinality matches the row-parabolic order of the two-flag table. -/
theorem flag_stabilizer_card_eq_rowParabolic {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let xFG := twoFlagData p N zF zG
    Γ ⊢[PRAAx] rank (flagStabInd F) (size p N N) (flagStabData p N r zF) ≐
      parabolicStabOrder (rowSumBody A_tbl) p r (pairT s xFG) := by
  intro A_tbl xFG
  refine (flag_stabilizer_card hp hF).eqTrans (parabolicStabOrder_congr_bounded ?_)
  ipra_enter [hi] with [hp, hF, hG] using [subst_lt, subst_inst2, subst_pairT, subst_flagData, subst_twoFlagData]
  have h1 := twoFlag_rowSum_eq_flagStepWidth hp hF hG hi
  have hx1 : Syn.shift xFG = twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG) := by
    dsimp only [xFG, Syn.shift]; simp only [subst_twoFlagData]
  dsimp only [Syn.shift] at hx1
  rw [← hx1] at h1
  have hrb := rowSumBody_at (Γ := lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ)
    A_tbl (var 0) (Syn.shift s) (Syn.shift xFG)
  exact (hrb.eqTrans h1).eqSymm

/-- 11. Single-flag stabilizer cardinality matches the column-parabolic order of the two-flag table. -/
theorem flag_stabilizer_card_eq_colParabolic {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let xFG := twoFlagData p N zF zG
    Γ ⊢[PRAAx] rank (flagStabInd G) (size p N N) (flagStabData p N s zG) ≐
      parabolicStabOrder (colSumBody A_tbl) p s (pairT r xFG) := by
  intro A_tbl xFG
  refine (flag_stabilizer_card hp hG).eqTrans (parabolicStabOrder_congr_bounded ?_)
  ipra_enter [hj] with [hp, hF, hG] using [subst_lt, subst_inst2, subst_pairT, subst_flagData, subst_twoFlagData]
  have h1 := twoFlag_colSum_eq_flagStepWidth hp hF hG hj
  have hx1 : Syn.shift xFG = twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG) := by
    dsimp only [xFG, Syn.shift]; simp only [subst_twoFlagData]
  dsimp only [Syn.shift] at hx1
  rw [← hx1] at h1
  have hcb := colSumBody_at (Γ := lt (var 0) (Syn.shift s) :: List.map Fm.shift Γ)
    A_tbl (var 0) (Syn.shift r) (Syn.shift xFG)
  exact (hcb.eqTrans h1).eqSymm

/-- 12. Concrete row-parabolic two-flag orbit-size factorization in `GL_N(𝔽_p)`. -/
theorem concrete_parabolic_twoFlag_orbit_row {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let xFG := twoFlagData p N zF zG
    Γ ⊢[PRAAx] rank (flagStabInd F) (size p N N) (flagStabData p N r zF) ≐
      rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) *
        (pw p (invUpperArea A_tbl r s xFG) * prodRowQMultinomial A_tbl p r s xFG) := by
  intro A_tbl xFG
  have h1 := le_trans Common.one_le_two hp.andE₁
  exact (flag_stabilizer_card_eq_rowParabolic hp hF hG).eqTrans
    ((parabolicStab_twoFlag_row A_tbl r s xFG h1).eqTrans
      (congrMul (twoFlag_joint_stabilizer_card hp hF hG).eqSymm (.eqRefl _)))

/-- 13. Concrete column-parabolic two-flag orbit-size factorization in `GL_N(𝔽_p)`. -/
theorem concrete_parabolic_twoFlag_orbit_col {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let xFG := twoFlagData p N zF zG
    Γ ⊢[PRAAx] rank (flagStabInd G) (size p N N) (flagStabData p N s zG) ≐
      rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) *
        (pw p (invUpperArea A_tbl r s xFG) * prodColQMultinomial A_tbl p r s xFG) := by
  intro A_tbl xFG
  have h1 := le_trans Common.one_le_two hp.andE₁
  exact (flag_stabilizer_card_eq_colParabolic hp hF hG).eqTrans
    ((parabolicStab_twoFlag_col A_tbl r s xFG h1).eqTrans
      (congrMul (twoFlag_joint_stabilizer_card hp hF hG).eqSymm (.eqRefl _)))

/-- 14. Concrete orbit-stabilizer identity for a partial flag in `GL_N(𝔽_p)`:
`|GL_N(𝔽_p)| = |Stab(F)| · qMultinomial (flagStepWidth F) p s (flagData p N z)`. -/
theorem concrete_gl_parabolic_card {F : PTm 2} {p N s z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    Γ ⊢[PRAAx] frameCount p N N ≐
      rank (flagStabInd F) (size p N N) (flagStabData p N s z) *
        qMultinomial (flagStepWidth F) p s (flagData p N z) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (flagStepWidth F) s (flagData p N z) ≐ N :=
    (compSum_flagStepWidth_eq_iter hp hF (le_refl s)).eqTrans (flagBasis_spec hp hF).andE₁
  exact (glCount_eq_glOrder p N hp).eqTrans
    ((glOrder_congr_dim hsumN.eqSymm).eqTrans
      ((glOrder_parabolic (flagStepWidth F) s (flagData p N z) h1).eqTrans
        (congrMul (flag_stabilizer_card hp hF).eqSymm (.eqRefl _))))

/-! ## Section 3 — Concrete unipotent block-shearing & strict-block cancellation -/

/-- Conjugated 2×2 block unitriangular matrix `P · tri(I_m, Y, I_t) · L`. -/
def conjUnipotent (p N P L m t Y : PTm n) : PTm n :=
  conjugate p N P L (triangular p N m t (unit p m) Y (unit p t))

ipra_subst conjUnipotent [subst_conjugate, subst_triangular, subst_unit]

/-- Packed parameter tuple `⟨⟨⟨p, N⟩, ⟨P, L⟩⟩, ⟨⟨m, t⟩, ⟨⟨D, T⟩, z⟩⟩⟩` for unipotent right cosets. -/
def rightCosetData (p N P L m t D T z : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT P L)) (pairT (pairT m t) (pairT (pairT D T) z))

ipra_subst rightCosetData

/-- Coset summand body `Y ↦ f(P · tri(D, Y, T) · L, z)`. -/
def rightCosetBody (f : PTm 2) : PTm 2 :=
  let a := var 1
  let h1 := fstT a
  let h2 := sndT a
  let p := fstT (fstT h1)
  let N := sndT (fstT h1)
  let P := fstT (sndT h1)
  let L := sndT (sndT h1)
  let m := fstT (fstT h2)
  let t := sndT (fstT h2)
  let D := fstT (fstT (sndT h2))
  let T := sndT (fstT (sndT h2))
  let z := sndT (sndT h2)
  inst2 f (conjugate p N P L (triangular p N m t D (var 0) T)) z

private theorem rightCosetBody_at (f : PTm 2) (p N P L m t D T z Y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightCosetBody f) Y (rightCosetData p N P L m t D T z) ≐
      inst2 f (conjugate p N P L (triangular p N m t D Y T)) z := by
  have hEq : inst2 (rightCosetBody f) Y (rightCosetData p N P L m t D T z) =
      inst2 f (conjugate
        (fstT (fstT (fstT (rightCosetData p N P L m t D T z))))
        (sndT (fstT (fstT (rightCosetData p N P L m t D T z))))
        (fstT (sndT (fstT (rightCosetData p N P L m t D T z))))
        (sndT (sndT (fstT (rightCosetData p N P L m t D T z))))
        (triangular
          (fstT (fstT (fstT (rightCosetData p N P L m t D T z))))
          (sndT (fstT (fstT (rightCosetData p N P L m t D T z))))
          (fstT (fstT (sndT (rightCosetData p N P L m t D T z))))
          (sndT (fstT (sndT (rightCosetData p N P L m t D T z))))
          (fstT (fstT (sndT (sndT (rightCosetData p N P L m t D T z)))))
          Y
          (sndT (fstT (sndT (sndT (rightCosetData p N P L m t D T z)))))))
        (sndT (sndT (sndT (rightCosetData p N P L m t D T z)))) := by
    rw [inst2_unfold]
    simp only [rightCosetBody, subst_inst2, subst_conjugate, subst_triangular,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT (rightCosetData p N P L m t D T z))) ≐ p := by ipra_eval [rightCosetData]
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT (rightCosetData p N P L m t D T z))) ≐ N := by ipra_eval [rightCosetData]
  have hP : Γ ⊢[PRAAx] fstT (sndT (fstT (rightCosetData p N P L m t D T z))) ≐ P := by ipra_eval [rightCosetData]
  have hL : Γ ⊢[PRAAx] sndT (sndT (fstT (rightCosetData p N P L m t D T z))) ≐ L := by ipra_eval [rightCosetData]
  have hm : Γ ⊢[PRAAx] fstT (fstT (sndT (rightCosetData p N P L m t D T z))) ≐ m := by ipra_eval [rightCosetData]
  have ht : Γ ⊢[PRAAx] sndT (fstT (sndT (rightCosetData p N P L m t D T z))) ≐ t := by ipra_eval [rightCosetData]
  have hD : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT (rightCosetData p N P L m t D T z)))) ≐ D := by ipra_eval [rightCosetData]
  have hT : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT (rightCosetData p N P L m t D T z)))) ≐ T := by ipra_eval [rightCosetData]
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT (rightCosetData p N P L m t D T z))) ≐ z := by ipra_eval [rightCosetData]
  ipra_rw [hp, hN, hP, hL, hm, ht, hD, hT, hz] using [subst_inst2, subst_conjugate, subst_triangular]

/-- Signed right-coset summand bundle `⟨rightCosetBody f.pos, rightCosetBody f.neg⟩`. -/
def rightCosetZB (f : ZB) : ZB :=
  ⟨rightCosetBody f.pos, rightCosetBody f.neg⟩

/-- Packed parameter tuple `⟨⟨⟨p, N⟩, ⟨P, L⟩⟩, ⟨⟨m, t⟩, ⟨A, z⟩⟩⟩` for shifted coset sums. -/
def rightCosetShiftData (p N P L m t A z : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT P L)) (pairT (pairT m t) (pairT A z))

ipra_subst rightCosetShiftData

/-- Shifted right-coset summand body `Y ↦ f(A · conjUnipotent p N P L m t Y, z)`. -/
def rightCosetShiftBody (f : PTm 2) : PTm 2 :=
  let a := var 1
  let h1 := fstT a
  let h2 := sndT a
  let p := fstT (fstT h1)
  let N := sndT (fstT h1)
  let P := fstT (sndT h1)
  let L := sndT (sndT h1)
  let m := fstT (fstT h2)
  let t := sndT (fstT h2)
  let A := fstT (sndT h2)
  let z := sndT (sndT h2)
  inst2 f (mul p N N N A (conjUnipotent p N P L m t (var 0))) z

private theorem rightCosetShiftBody_at (f : PTm 2) (p N P L m t A z Y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightCosetShiftBody f) Y (rightCosetShiftData p N P L m t A z) ≐
      inst2 f (mul p N N N A (conjUnipotent p N P L m t Y)) z := by
  have hEq : inst2 (rightCosetShiftBody f) Y (rightCosetShiftData p N P L m t A z) =
      inst2 f (mul
        (fstT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
        (sndT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
        (sndT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
        (sndT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
        (fstT (sndT (sndT (rightCosetShiftData p N P L m t A z))))
        (conjUnipotent
          (fstT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
          (sndT (fstT (fstT (rightCosetShiftData p N P L m t A z))))
          (fstT (sndT (fstT (rightCosetShiftData p N P L m t A z))))
          (sndT (sndT (fstT (rightCosetShiftData p N P L m t A z))))
          (fstT (fstT (sndT (rightCosetShiftData p N P L m t A z))))
          (sndT (fstT (sndT (rightCosetShiftData p N P L m t A z)))) Y))
        (sndT (sndT (sndT (rightCosetShiftData p N P L m t A z)))) := by
    rw [inst2_unfold]
    simp only [rightCosetShiftBody, subst_inst2, subst_mul, subst_conjUnipotent,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT (rightCosetShiftData p N P L m t A z))) ≐ p := by ipra_eval [rightCosetShiftData]
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT (rightCosetShiftData p N P L m t A z))) ≐ N := by ipra_eval [rightCosetShiftData]
  have hP : Γ ⊢[PRAAx] fstT (sndT (fstT (rightCosetShiftData p N P L m t A z))) ≐ P := by ipra_eval [rightCosetShiftData]
  have hL : Γ ⊢[PRAAx] sndT (sndT (fstT (rightCosetShiftData p N P L m t A z))) ≐ L := by ipra_eval [rightCosetShiftData]
  have hm : Γ ⊢[PRAAx] fstT (fstT (sndT (rightCosetShiftData p N P L m t A z))) ≐ m := by ipra_eval [rightCosetShiftData]
  have ht : Γ ⊢[PRAAx] sndT (fstT (sndT (rightCosetShiftData p N P L m t A z))) ≐ t := by ipra_eval [rightCosetShiftData]
  have hA : Γ ⊢[PRAAx] fstT (sndT (sndT (rightCosetShiftData p N P L m t A z))) ≐ A := by ipra_eval [rightCosetShiftData]
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT (rightCosetShiftData p N P L m t A z))) ≐ z := by ipra_eval [rightCosetShiftData]
  ipra_rw [hp, hN, hP, hL, hm, ht, hA, hz] using [subst_inst2, subst_mul, subst_conjUnipotent]

/-- Signed shifted right-coset summand bundle `⟨rightCosetShiftBody f.pos, rightCosetShiftBody f.neg⟩`. -/
def rightCosetShiftZB (f : ZB) : ZB :=
  ⟨rightCosetShiftBody f.pos, rightCosetShiftBody f.neg⟩

/-- 15. Every conjugated block unitriangular matrix belongs to `GL_N(𝔽_p)`. -/
theorem conjUnipotent_isGL {p N P L m t Y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hY : Γ ⊢[PRAAx] lt Y (size p m t)) :
    Γ ⊢[PRAAx] isGL p N (conjUnipotent p N P L m t Y) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hUm := isGL_unit p m hp.andE₁
  have hUt := isGL_unit p t hp.andE₁
  have htri := (triangular_isGL_iff hp hn hUm.andE₁ hY hUt.andE₁).mpr (.andI hUm hUt)
  have hrev := basisChange_reverse hp.andE₁ hbc
  exact (isGL_conjugate_iff hp.andE₁ (.andI hbc.andE₂.andE₁ (.andI hbc.andE₁ hrev)) htri.andE₁).mpr htri

/-- 16. Right and left multiplication by `conjUnipotent` in the adapted basis shears the
upper-right block `X ↦ D Y + X` (on the right) and `X ↦ Y T + X` (on the left). -/
theorem conjugate_mul_conjUnipotent {p N P L m t A D X T Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hD : Γ ⊢[PRAAx] lt D (size p m m)) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) (_hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T) :
    let U := conjUnipotent p N P L m t Y
    Γ ⊢[PRAAx]
      (conjugate p N L P (mul p N N N A U) ≐
        triangular p N m t D (add p m t (mul p m m t D Y) X) T) ⋏
      (conjugate p N L P (mul p N N N U A) ≐
        triangular p N m t D (add p m t (mul p m t t Y T) X) T) := by
  intro U
  have h1 := le_trans Common.one_le_two hp
  have hU_lt : Γ ⊢[PRAAx] lt U (size p N N) := conjugate_lt N P L _ h1
  have htriU_lt : Γ ⊢[PRAAx] lt (triangular p N m t (unit p m) Y (unit p t)) (size p N N) := by
    unfold triangular
    exact LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.horizontal_lt hn
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_lt m (unit p m) zero h1 hn)
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_lt t Y (unit p t) h1 hn)
  have hcU : Γ ⊢[PRAAx] conjugate p N L P U ≐ triangular p N m t (unit p m) Y (unit p t) :=
    conjugate_inverse hp hbc.andE₂.andE₂ htriU_lt
  have hR := (conjugate_mul_compat hp hbc hA hU_lt).eqTrans
    ((mul_eq p N N N hconj hcU).eqTrans (unipotent_right_mul hp hn hD hX hT))
  have hL := (conjugate_mul_compat hp hbc hU_lt hA).eqTrans
    ((mul_eq p N N N hcU hconj).eqTrans (unipotent_left_mul hp hn hD hX hT))
  exact .andI hR hL

private theorem mul_conjUnipotent_eq_coset {p N P L m t A D X T Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hD : Γ ⊢[PRAAx] lt D (size p m m)) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) (hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T) :
    Γ ⊢[PRAAx] mul p N N N A (conjUnipotent p N P L m t Y) ≐
      conjugate p N P L (triangular p N m t D (add p m t (mul p m m t D Y) X) T) := by
  have h1 := le_trans Common.one_le_two hp
  have hback := conjugate_inverse hp (basisChange_reverse hp hbc)
    (mul_lt N N N A (conjUnipotent p N P L m t Y) h1)
  have hstep := (conjugate_mul_conjUnipotent hp hbc hn hA hD hX hT hY hconj).andE₁
  exact hback.eqSymm.eqTrans (by ipra_rw [hstep] using [subst_conjugate])

/-- 17. Signed finite sum invariance over a right unipotent coset `A · U(Y)`. -/
theorem unipotent_right_coset_signed_sum_eq (f : ZB) {p N P L m t A D X T z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hD : Γ ⊢[PRAAx] isGL p m D) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T) :
    Γ ⊢[PRAAx] ZT.eq
      ((rightCosetShiftZB f).sum (size p m t) (rightCosetShiftData p N P L m t A z))
      ((rightCosetZB f).sum (size p m t) (rightCosetData p N P L m t D T z)) := by
  have hperm := unipotent_left_coset_permutes hp hD hX
  refine signed_sum (embeds_of_permutes hperm) ?_
  ipra_enter [hY] with [hp, hbc, hn, hA, hD, hX, hT, hconj]
    using [subst_size, subst_rightCosetShiftData, subst_rightCosetData, subst_affineData,
           subst_inst2, ZT.subst_eq, subst_pairT]
  let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
  let m' := Syn.shift m; let t' := Syn.shift t; let A' := Syn.shift A
  let D' := Syn.shift D; let X' := Syn.shift X; let T' := Syn.shift T; let z' := Syn.shift z
  let Y : PTm (n + 1) := var 0
  let Δ := lt Y (size p' m' t') :: Γ.map Fm.shift
  have haff : Δ ⊢[PRAAx] inst2 leftAffineBody Y (affineData p' m' t' D' X') ≐
      add p' m' t' (mul p' m' m' t' D' Y) X' := by
    ipra_eval [leftAffineBody, affineData, subst_add, subst_mul]
  have hmat := mul_conjUnipotent_eq_coset hp hbc hn hA hD.andE₁ hX hT hY hconj
  have hpt : ∀ (k : PTm 2), Δ ⊢[PRAAx]
      inst2 (rightCosetShiftBody k) Y (rightCosetShiftData p' N' P' L' m' t' A' z') ≐
      inst2 (rightCosetBody k) (inst2 leftAffineBody Y (affineData p' m' t' D' X'))
        (rightCosetData p' N' P' L' m' t' D' T' z') := fun k =>
    (rightCosetShiftBody_at k p' N' P' L' m' t' A' z' Y).eqTrans
      ((congrInst2 k hmat (.eqRefl z')).eqTrans
        ((rightCosetBody_at k p' N' P' L' m' t' D' T' z' _).eqSymm.eqTrans
          (congrInst2 (rightCosetBody k) haff.eqSymm (.eqRefl _))))
  apply ZT.derive
  have hpos := hpt f.pos
  have hneg := hpt f.neg
  dsimp only [Δ, p', N', P', L', m', t', A', D', X', T', z', Y, Syn.shift] at hpos hneg
  simp only [ZT.toZ, ZB.val, rightCosetShiftZB, rightCosetZB]
  rw [natEq hpos, natEq hneg]

/-- 18. Rational finite sum invariance over a right unipotent coset `A · U(Y)`. -/
theorem unipotent_right_coset_rational_sum_eq (f : PTm 2) {p N P L m t A D X T z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hD : Γ ⊢[PRAAx] isGL p m D) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T) :
    Γ ⊢[PRAAx]
      LeanProofs.IPRA.Analysis.RationalFiniteSum.sum (rightCosetShiftBody f) (size p m t) (rightCosetShiftData p N P L m t A z) ≐
      LeanProofs.IPRA.Analysis.RationalFiniteSum.sum (rightCosetBody f) (size p m t) (rightCosetData p N P L m t D T z) := by
  have hperm := unipotent_left_coset_permutes hp hD hX
  refine (sum_eq hperm (f := rightCosetBody f) (g := rightCosetShiftBody f)
    (x := rightCosetData p N P L m t D T z)
    (y := rightCosetShiftData p N P L m t A z) ?_).eqSymm
  unfold reindexes
  ipra_enter [hY] with [hp, hbc, hn, hA, hD, hX, hT, hconj]
    using [subst_size, subst_rightCosetShiftData, subst_rightCosetData, subst_affineData, subst_inst2]
  let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
  let m' := Syn.shift m; let t' := Syn.shift t; let A' := Syn.shift A
  let D' := Syn.shift D; let X' := Syn.shift X; let T' := Syn.shift T; let z' := Syn.shift z
  let Y : PTm (n + 1) := var 0
  let Δ := lt Y (size p' m' t') :: Γ.map Fm.shift
  have haff : Δ ⊢[PRAAx] inst2 leftAffineBody Y (affineData p' m' t' D' X') ≐
      add p' m' t' (mul p' m' m' t' D' Y) X' := by
    ipra_eval [leftAffineBody, affineData, subst_add, subst_mul]
  have hmat := mul_conjUnipotent_eq_coset hp hbc hn hA hD.andE₁ hX hT hY hconj
  exact ((congrInst2 (rightCosetBody f) haff (.eqRefl _)).eqTrans
    ((rightCosetBody_at f p' N' P' L' m' t' D' T' z' _).eqTrans
      ((congrInst2 f hmat.eqSymm (.eqRefl z')).eqTrans
        (rightCosetShiftBody_at f p' N' P' L' m' t' A' z' Y).eqSymm)))

/-! ## Axiom checks (18 public theorems) -/

#print axioms flagStepWidth_at
#print axioms compSum_flagStepWidth_eq_dim
#print axioms compSum_flagStepWidth_eq_iter
#print axioms flagStabInd_eq_one_iff
#print axioms flag_stabilizer_card
#print axioms flag_stabilizer_mul
#print axioms flag_stabilizer_inv
#print axioms twoFlag_rowSum_eq_flagStepWidth
#print axioms twoFlag_colSum_eq_flagStepWidth
#print axioms flag_stabilizer_card_eq_rowParabolic
#print axioms flag_stabilizer_card_eq_colParabolic
#print axioms concrete_parabolic_twoFlag_orbit_row
#print axioms concrete_parabolic_twoFlag_orbit_col
#print axioms concrete_gl_parabolic_card
#print axioms conjUnipotent_isGL
#print axioms conjugate_mul_conjUnipotent
#print axioms unipotent_right_coset_signed_sum_eq
#print axioms unipotent_right_coset_rational_sum_eq

end LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
