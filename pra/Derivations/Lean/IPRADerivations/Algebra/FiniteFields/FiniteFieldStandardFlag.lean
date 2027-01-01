import IPRADerivations.Algebra.FiniteFields.FiniteFieldFlagOrderIndependence
import IPRADerivations.Algebra.FiniteFields.Words.CompanionOne
import IPRADerivations.Algebra.FiniteFields.Words.PrimarySeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIdentity
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeTest

/-! # Standard coordinate flags, flag-choice independence, identity evaluation & full Gram dichotomy

General finite-field linear-algebra module (`0` direct or transitive `GRH/` file imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) building on `FiniteFieldFlagOrderIndependence` (Wave 92), `Words.CompanionOne`,
`Words.PrimarySeparation`, `MatrixTuples.ColumnIdentity`, and `Riemann.PrimeTest` to establish:

1. **Section 1 — Prefix coordinate subspaces & standard coordinate flag `stdFlag w`**:
   - `coordSubspace_isSubspace`
   - `coordSubspace_dim_eq`
   - `stdFlag_isFlag`
   - `stdFlag_dim_eq`
   - `stdFlag_stepWidth_eq`
   - `stdFlag_preserves_iff_mbu`
   - `stdFlag_flagStab_eq_mbu`
2. **Section 2 — Unconditional flag-choice independence**:
   - `flag_mem_iff_transFlag_stdFlag`
   - `stdFlag_flagPrimaryProd_eq_diagBlock`
   - `inducedFlagPrimary_eq_stdFlag`
3. **Section 3 — Identity evaluation & parabolic factorization**:
   - `primaryValue_at_unit_linear_one`
   - `primaryValue_at_unit_other`
   - `inducedFlagPrimary_stdFlag_at_unit_parabolic`
   - `flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear`
4. **Section 4 — Pigeonhole, missing-pair orthogonality & full Gram dichotomy**:
   - `boundedInjective_missing_of_lt`
   - `inducedFlagPrimary_orthogonal_of_missing_pair`
   - `inducedFlagPrimary_orthogonal_of_missing_pair_right`
   - `inducedFlagPrimary_orthogonal_of_ne_len`
   - `stdFlag_inducedFlagPrimary_gram_dichotomy`
-/

set_option autoImplicit false

open private compSum_zero compSum_succ compSum_mono_le maskedBlockUpperGLInd_at maskedBlockUpperInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular
open private isMaskedBlockUpper_at blockOf_bounds flagStabInd_at glOrder_congr_dim
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit
open private flagStabInd_cases transFlag_at transFlag_mem_iff
  inducedPairZB_val zb_val_congr_params zt_mk_val_eq zb_val_mk_eq
  zt_eq_refl zt_eq_symm zt_eq_trans zt_ofNat_congr zt_mul_congr
  zt_eq_zero_mul_left zt_eq_mul_zero_right
  inducedFlagTermZB_val inducedFlagPrimary_eq_sum transTwoFlagPairZB_val
  mat_mul_assoc frameTest_congr_mat conjSelf_congr_mat congr_flagPrimaryProd
  flagPrimaryProd_congr_params isGL_basisChange frameInverse_mul
  eq_one_zero_bot embeds_of_permutes
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldInducedFlagFunctions
open private entry_zero_col
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldSubspaceSplitting
open private flagStepPrimaryZB_val flagBasis_prefix_col_in_subspace
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPrimaryPairing
open private mulRightBody_at subst_mulRightData
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation

namespace LeanProofs.IPRA.Algebra.FiniteFields.StandardFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (test_of_prime coef_zero_word rem_zero_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size size_eq entry subst_entry add subst_add add_at
   mul subst_mul unit subst_unit unit_lt unit_at mul_unit unit_mul mul_lt mul_at
   conjugate subst_conjugate basisChange subst_basisChange basisChange_reverse
   frameTest subst_frameTest frameTest_of frameTest_cases
   frameInverse subst_frameInverse frameInverse_spec
   copies subst_copies copies_unit homSupport_copies
   lowerPart lowerPart_lt lowerPart_at
   horizontal horizontal_parts horizontal_eq mul_eq
   dot factor factor_at zero_lt ext)
open LeanProofs.IPRA.Algebra.FiniteFields
  (linear_one companion_one primarySupport subst_primarySupport
   primaryValue subst_primaryValue
   primary_on primary_off primary_copies primarySupport_cases primary_overlap)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (isSubspace subst_isSubspace isSubspace_zero isSubspace_add
   subOf subst_subOf subOf_at
   subspaceDim subst_subspaceDim subspaceBasis_spec subspace_card_eq_pw
   colVec colVec_lt
   inFrameSpan subst_inFrameSpan subst_colsInSubspace subst_spansSubspace)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag isFlag_subspace isFlag_step isFlag_zero isFlag_top
   isFlag_dim_zero isFlag_dim_top
   preservesSubspace subst_preservesSubspace preservesSubspace_at
   preservesFlag subst_preservesFlag preservesFlag_at entry_colVec_eq colVec_mul_eq
   flagBasisIter subst_flagBasisIter flagBasis_spec coord_lower_zero_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis (twoFlagDimTable twoFlagData)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_unit isGL_mul isGL_of_left_inv isGL_conjugate_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (isBoolRowMask rowMaskVecData subst_rowMaskVecData rowMaskVecInd
   rowMaskVecInd_cases rowMaskVecInd_eq_one_iff rowMaskVec_card
   blockOf subst_blockOf blockOf_lt blockOf_eq_of_interval
   mbuData subst_mbuData isMaskedBlockUpper subst_isMaskedBlockUpper
   maskedBlockUpperInd maskedBlockUpperGLInd maskedBlockUpperInd_eq_one_iff
   isTransitiveMask subst_isTransitiveMask maskedBlockUpper_inv)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagData subst_flagData flagStepWidth flagStabData subst_flagStabData
   flagStabInd flagStepWidth_at compSum_flagStepWidth_eq_dim
   compSum_flagStepWidth_eq_iter flagStabInd_eq_one_iff flag_stabilizer_card
   twoFlag_rowSum_eq_flagStepWidth twoFlag_colSum_eq_flagStepWidth)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (primaryZB primaryZB_val primary_conjugate_eq primary_distinct_mul_zero
   diagBlock subst_diagBlock diagBlock_lt diagBlock_at diagBlock_unit
   diagBlock_mul_of_blockUpper)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (conjugate_mul_compat twoFlagJointStabInd twoFlagJointStabData)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
  (mulRightData mulRightBody mulRight_permutes indScaleZB)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
  (flagStepWidthVal subst_flagStepWidthVal flagDiagBlock subst_flagDiagBlock
   flagPrimaryProdData subst_flagPrimaryProdData flagStepPrimaryZB
   flagPrimaryProd subst_flagPrimaryProd flagPrimaryProd_val
   twoFlagPrimaryPairData subst_twoFlagPrimaryPairData twoFlagPrimaryPairZB)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization (clearFactor)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation
  (canonPair twoFlag_primary_pairing_dichotomy)
open LeanProofs.IPRA.Algebra.FiniteFields.InducedFlagFunctions
  (transFlagData subst_transFlagData transFlag
   transFlag_isFlag transFlag_stepWidth_eq transFlag_flagStab_eq
   inducedFlagData subst_inducedFlagData inducedFlagTermZB inducedFlagZB
   inducedFlagPrimary subst_inducedFlagPrimary inducedFlagPrimary_at_unit
   inducedPairZB transTwoFlagPairZB
   inducedFlagPrimary_inner_eq_twoFlag_sum
   inducedFlagPrimary_orthogonal_of_missing_label)
open LeanProofs.IPRA.Algebra.FiniteFields.FlagOrderIndependence
  (isPermPair subst_isPermPair
   inducedFlagPrimary_permuted_pairing_cleared
   inducedFlagPrimary_order_independent)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum parabolicStabOrder qMultinomial glOrder glOrder_parabolic subst_glOrder)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius (zprod subst_zprod zprod_zero zprod_succ)
open LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction (zprod_zero_of_zero_factor)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (signed_sum)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (rowMatch rowMatchBody inst2_rowMatchBody unsplitRows unsplitCols
   unsplit_row_col_roundtrip labelCompat labelCompat_at)
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (alternatingProduct subst_alternatingProduct)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB all_elim all_intro exB wit ex_cases ex_intro ex_elim ex_none sgB inst2_sgB one_ne_zero
   eqb_cases eq_of_eqb)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto subst_boundedInto boundedRange bounded_into_at
   boundedInjective subst_boundedInjective bounded_injective_at
   boundedPreimage subst_boundedPreimage bounded_preimage_spec bounded_injection_le)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Common (one_le_two one_le_succ monus_le_self)
open LeanProofs.IPRA (monus_zero monus_self le_succ_self pw_one_le pw_lt_pw_exp pw_le_pw_exp)
open LeanProofs.IPRA.Order (succ_le_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and helper lemmas -/

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (t x : PTm k) :
    Syn.subst σ (compSum w t x) = compSum w (Syn.subst σ t) (Syn.subst σ x) := by
  simp only [compSum, subst_ap2]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem subst_sg_local {k r : ℕ} (σ : Fin k → PTm r) (a : PTm k) :
    Syn.subst σ (sg a) = sg (Syn.subst σ a) := by
  simp only [sg, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

private theorem sg_congr_local {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sg a ≐ sg b := by
  ipra_rw [h] using [subst_sg_local]

private theorem pos_of_one_le_local {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] lt zero a := h

private theorem le_add_right_local (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) := by
  ipra_induct b using [subst_le, PTm.subst_add]
  · exact le_congr (.eqRefl a) (add_zero a).eqSymm (le_refl a)
  · ipra_step [ih] using [subst_le, PTm.subst_add]
    exact le_trans ih (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _))

private theorem monus_eq_zero_of_le_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus a b ≐ zero := h

private theorem sg_eq_zero_iff {a : PTm n} :
    (Γ ⊢[PRAAx] sg a ≐ zero) ↔ (Γ ⊢[PRAAx] a ≐ zero) := by
  constructor
  · intro hz
    refine .orE (zero_or_succ a) Prf.hyp0 ?_
    have hs : (a ≐ succ (pred a)) :: Γ ⊢[PRAAx] sg a ≐ one :=
      (sg_congr_local Prf.hyp0).eqTrans (sg_succ (pred a))
    exact .botE _ (one_ne_zero _ (hs.eqSymm.eqTrans hz.wk))
  · intro h0; exact (sg_congr_local h0).eqTrans sg_zero

private theorem sg_eq_one_iff {a : PTm n} :
    (Γ ⊢[PRAAx] sg a ≐ one) ↔ (Γ ⊢[PRAAx] neg (a ≐ zero)) := by
  constructor
  · intro h1
    refine .impI ?_
    have hz : (a ≐ zero) :: Γ ⊢[PRAAx] sg a ≐ zero := (sg_congr_local Prf.hyp0).eqTrans sg_zero
    exact one_ne_zero _ (h1.wk.eqSymm.eqTrans hz)
  · intro hne; exact sg_of_ne hne

private theorem pw_congr_exp {p a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] pw p a ≐ pw p b := by
  ipra_rw [h] using [subst_pw_local]

private theorem pw_inj_local {p a b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (heq : Γ ⊢[PRAAx] pw p a ≐ pw p b) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (le_total a b) ?_ ?_
  · refine .orE (eq_or_ne a b) Prf.hyp0 ?_
    have hlt_ab : neg (a ≐ b) :: le a b :: Γ ⊢[PRAAx] lt a b :=
      Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0
    have hpw_lt := pw_lt_pw_exp hp.wk.wk hlt_ab
    exact .botE _ (lt_irrefl (pw p a) _ (le_congr (.eqRefl _) heq.wk.wk.eqSymm hpw_lt))
  · refine .orE (eq_or_ne b a) Prf.hyp0.eqSymm ?_
    have hlt_ba : neg (b ≐ a) :: le b a :: Γ ⊢[PRAAx] lt b a :=
      Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0
    have hpw_lt := pw_lt_pw_exp hp.wk.wk hlt_ba
    exact .botE _ (lt_irrefl (pw p b) _ (le_congr (.eqRefl _) heq.wk.wk hpw_lt))

private theorem entry_zero_vec {p N r : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entry p N zero r zero ≐ zero :=
  entry_zero_col.eqTrans (coef_zero_word h1 r)

private theorem entry_add_col {p N u v r : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] entry p N (add p N one u v) r zero ≐
      rem (entry p N u r zero + entry p N v r zero) p :=
  add_at u v h1 hr (one_le_succ zero)

private theorem entry_mul_col {p N A v r : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] entry p N (mul p N N one A v) r zero ≐
      rem (dot p N N A v r zero) p :=
  mul_at N A v h1 hr (one_le_succ zero)

private theorem sum_congr_body_local {f g : PTm 2} {k z₁ z₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 f (var 0) (Syn.shift z₁) ≐ inst2 g (var 0) (Syn.shift z₂))) :
    Γ ⊢[PRAAx] ap2 (sumF f) k z₁ ≐ ap2 (sumF g) k z₂ := by
  have hind : ∀ t : PTm n, Γ ⊢[PRAAx] le t k ⟶ ap2 (sumF f) t z₁ ≐ ap2 (sumF g) t z₂ := by
    intro t
    ipra_induct t using [subst_le, subst_ap2]
    · exact .impI ((sum_zero f _).eqTrans (sum_zero g _).eqSymm)
    · ipra_step [ih] with [h] using [subst_le, subst_ap2]
      let t' : PTm (n + 1) := var 0
      let k' := Syn.shift k; let z₁' := Syn.shift z₁; let z₂' := Syn.shift z₂
      refine .impI ?_
      let Δt := le (succ t') k' :: (le t' k' ⟶ ap2 (sumF f) t' z₁' ≐ ap2 (sumF g) t' z₂') :: Γ.map Fm.shift
      have hlt : Δt ⊢[PRAAx] lt t' k' := Prf.hyp0
      have hprev : Δt ⊢[PRAAx] ap2 (sumF f) t' z₁' ≐ ap2 (sumF g) t' z₂' := ih.wk.impE (le_of_lt hlt)
      have hq := Prf.allE t' (h.wk (ψ := le (succ t') k'))
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact (sum_succ f t' z₁').eqTrans ((congrAdd hprev (hq.impE hlt)).eqTrans (sum_succ g t' z₂').eqSymm)
  exact (hind k).impE (le_refl k)

private theorem sum_zero_of_all_zero {f : PTm 2} {k z : PTm n}
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶ inst2 f (var 0) (Syn.shift z) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) k z ≐ zero := by
  have h1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 f (var 0) (Syn.shift z) ≐ inst2 (zero : PTm 2) (var 0) (Syn.shift z)) := by
    ipra_enter [hi] with [hall] using [subst_lt, subst_inst2]
    have hq := Prf.allE (var 0) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    exact (hq.impE hi).eqTrans (by simp only [inst2_unfold, PTm.subst_zero]; exact .eqRefl zero)
  refine (sum_congr_body_local h1).eqTrans ?_
  have hz : ∀ t : PTm n, Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) t z ≐ zero := by
    intro t
    ipra_induct t using [subst_ap2]
    · exact sum_zero (zero : PTm 2) z
    · ipra_step [ih] using [subst_ap2]
      exact (sum_succ (zero : PTm 2) (var 0) (Syn.shift z)).eqTrans
        ((congrAdd ih (by simp only [PTm.subst_zero]; exact .eqRefl zero)).eqTrans (add_zero zero))
  exact hz k

private theorem blockOf_lt_of_lt_compSum {w : PTm 2} {k x c j : PTm n}
    (hc : Γ ⊢[PRAAx] lt c (compSum w k x))
    (hlt : Γ ⊢[PRAAx] lt c (compSum w j x)) :
    Γ ⊢[PRAAx] lt (blockOf w k x c) j := by
  have hb := blockOf_bounds (w := w) hc
  refine .orE (le_total j (blockOf w k x c)) ?_ ?_
  · have hm : (le j (blockOf w k x c) :: Γ) ⊢[PRAAx] le (compSum w j x) (compSum w (blockOf w k x c) x) := compSum_mono_le w Prf.hyp0
    exact .botE _ (lt_irrefl c .bot (le_trans hlt.wk (le_trans hm hb.andE₁.wk)))
  · refine .orE (eq_or_ne (blockOf w k x c) j) ?_ ?_
    · have heq : (blockOf w k x c ≐ j) :: le (blockOf w k x c) j :: Γ ⊢[PRAAx] le j (blockOf w k x c) := le_congr (.eqRefl j) Prf.hyp0.eqSymm (le_refl j)
      have hm := compSum_mono_le w (x := x) heq
      exact .botE _ (lt_irrefl c .bot (le_trans hlt.wk.wk (le_trans hm hb.andE₁.wk.wk)))
    · exact Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0

private theorem le_blockOf_of_compSum_le {w : PTm 2} {k x r j : PTm n}
    (hr : Γ ⊢[PRAAx] lt r (compSum w k x))
    (hle : Γ ⊢[PRAAx] le (compSum w j x) r) :
    Γ ⊢[PRAAx] le j (blockOf w k x r) := by
  have hb := blockOf_bounds (w := w) hr
  refine .orE (le_total j (blockOf w k x r)) Prf.hyp0 ?_
  refine .orE (eq_or_ne j (blockOf w k x r)) (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _)) ?_
  have hlt : neg (j ≐ blockOf w k x r) :: le (blockOf w k x r) j :: Γ ⊢[PRAAx] le (succ (blockOf w k x r)) j :=
    Order.lt_of_le_of_ne Prf.hyp1 (Order.ne_symm Prf.hyp0)
  have hm := compSum_mono_le w (x := x) hlt
  exact .botE _ (lt_irrefl r .bot (le_trans hb.andE₂.wk.wk (le_trans hm hle.wk.wk)))

/-! ## Section 1 — Prefix coordinate subspaces & standard coordinate flag `stdFlag w` -/

/-- Row mask `(r, d) ↦ sg(d ∸ r)`: `1` for `r < d`, `0` for `d ≤ r`. -/
def prefixMask : PTm 2 := sg (monus (var 1) (var 0))

private theorem prefixMask_at (r d : PTm n) :
    Γ ⊢[PRAAx] inst2 prefixMask r d ≐ sg (monus d r) := by
  have hEq : inst2 prefixMask r d = sg (monus d r) := by
    rw [inst2_unfold]
    simp only [prefixMask, sg, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]; exact .eqRefl _

private theorem prefixMask_eq_one_iff {r d : PTm n} :
    (Γ ⊢[PRAAx] inst2 prefixMask r d ≐ one) ↔ (Γ ⊢[PRAAx] lt r d) := by
  constructor
  · intro h1
    have hne := sg_eq_one_iff.mp ((prefixMask_at r d).eqSymm.eqTrans h1)
    refine .orE (le_total d r) ?_ ?_
    · have hm0 : (le d r :: Γ) ⊢[PRAAx] monus d r ≐ zero := monus_eq_zero_of_le_local Prf.hyp0
      exact .botE _ (hne.wk.impE hm0)
    · refine .orE (eq_or_ne r d) ?_ (Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0)
      have hm0 : (r ≐ d) :: le r d :: Γ ⊢[PRAAx] monus d r ≐ zero :=
        monus_eq_zero_of_le_local (le_congr (.eqRefl d) Prf.hyp0.eqSymm (le_refl d))
      exact .botE _ (hne.wk.wk.impE hm0)
  · intro hlt
    refine (prefixMask_at r d).eqTrans (sg_eq_one_iff.mpr ?_)
    refine .impI ?_
    have hadd : (monus d r ≐ zero) :: Γ ⊢[PRAAx] d ≐ r + monus d r := eq_add_of_le (le_of_lt hlt.wk)
    have hdeq : (monus d r ≐ zero) :: Γ ⊢[PRAAx] d ≐ r := hadd.eqTrans ((congrAdd (.eqRefl r) Prf.hyp0).eqTrans (add_zero r))
    exact lt_irrefl r _ (le_congr (.eqRefl _) hdeq hlt.wk)

private theorem prefixMask_eq_zero_iff {r d : PTm n} :
    (Γ ⊢[PRAAx] inst2 prefixMask r d ≐ zero) ↔ (Γ ⊢[PRAAx] le d r) := by
  constructor
  · intro h0
    have hm0 := sg_eq_zero_iff.mp ((prefixMask_at r d).eqSymm.eqTrans h0)
    refine .orE (le_total d r) Prf.hyp0 ?_
    refine .orE (eq_or_ne r d) (le_congr Prf.hyp0 (.eqRefl _) (le_refl r)) ?_
    have hlt : neg (r ≐ d) :: le r d :: Γ ⊢[PRAAx] lt r d := Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0
    have hne := sg_eq_one_iff.mp ((prefixMask_at r d).eqSymm.eqTrans (prefixMask_eq_one_iff.mpr hlt))
    exact .botE _ (hne.impE hm0.wk.wk)
  · intro hle
    exact (prefixMask_at r d).eqTrans (sg_eq_zero_iff.mpr (monus_eq_zero_of_le_local hle))

private theorem prefixMask_isBool (N d : PTm n) :
    Γ ⊢[PRAAx] isBoolRowMask prefixMask N d := by
  unfold isBoolRowMask
  ipra_enter [_hr]
  exact .orE (zero_or_succ (monus (Syn.shift d) (var 0)))
    (.orI₁ ((prefixMask_at (var 0) (Syn.shift d)).eqTrans ((sg_congr_local Prf.hyp0).eqTrans sg_zero)))
    (.orI₂ ((prefixMask_at (var 0) (Syn.shift d)).eqTrans ((sg_congr_local Prf.hyp0).eqTrans (sg_succ _))))

private theorem prefixMask_sum_eq {N d : PTm n} (hle : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] ap2 (sumF prefixMask) N d ≐ d := by
  have hle_sum : ∀ k : PTm n, Γ ⊢[PRAAx] le k d ⟶ ap2 (sumF prefixMask) k d ≐ k := by
    intro k
    ipra_induct k using [subst_le, subst_ap2]
    · exact .impI (sum_zero prefixMask _)
    · ipra_step [ih] using [subst_le, subst_ap2]
      refine .impI ?_
      let Δk := le (succ (var 0)) (Syn.shift d) :: (le (var 0) (Syn.shift d) ⟶ ap2 (sumF prefixMask) (var 0) (Syn.shift d) ≐ var 0) :: Γ.map Fm.shift
      have hlt : Δk ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
      have hprev : Δk ⊢[PRAAx] ap2 (sumF prefixMask) (var 0) (Syn.shift d) ≐ var 0 := ih.wk.impE (le_of_lt hlt)
      have hpm := prefixMask_eq_one_iff.mpr hlt
      exact (sum_succ prefixMask (var 0) (Syn.shift d)).eqTrans ((congrAdd hprev hpm).eqTrans ((add_succ (var 0) zero).eqTrans (congrSucc (add_zero (var 0)))))
  have hge_sum : ∀ t : PTm n, Γ ⊢[PRAAx] ap2 (sumF prefixMask) (d + t) d ≐ d := by
    intro t
    ipra_induct t using [PTm.subst_add, subst_ap2]
    · exact (congrAp2 (sumF prefixMask) (add_zero d) (.eqRefl d)).eqTrans ((hle_sum d).impE (le_refl d))
    · ipra_step [ih] using [PTm.subst_add, subst_ap2]
      let d' := Syn.shift d; let t' : PTm (n + 1) := var 0
      have hpm : (ap2 (sumF prefixMask) (d' + t') d' ≐ d') :: Γ.map Fm.shift ⊢[PRAAx] inst2 prefixMask (d' + t') d' ≐ zero :=
        prefixMask_eq_zero_iff.mpr (le_add_right_local d' t')
      exact (congrAp2 (sumF prefixMask) (add_succ d' t') (.eqRefl d')).eqTrans
        ((sum_succ prefixMask (d' + t') d').eqTrans ((congrAdd ih hpm).eqTrans (add_zero d')))
  exact (congrAp2 (sumF prefixMask) (eq_add_of_le hle) (.eqRefl d)).eqTrans (hge_sum (monus N d))

/-- Indicator for the prefix coordinate subspace `{v ∈ 𝔽_p^N | ∀ r ∈ [d, N), v_r = 0}`,
under parameter `rowMaskVecData p N d`. -/
def coordSubspaceInd : PTm 2 := rowMaskVecInd prefixMask

theorem coordSubspaceInd_eq_one_iff (p N d v : PTm n) :
    (Γ ⊢[PRAAx] inst2 coordSubspaceInd v (rowMaskVecData p N d) ≐ one) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift d) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift v) (var 0) zero ≐ zero)) := by
  constructor
  · intro h1
    have hall := (rowMaskVecInd_eq_one_iff prefixMask p N d v).mp h1
    ipra_enter [hr, hd] with [hall] using [subst_lt, subst_le, subst_entry]
    have hq := Prf.allE (var 0) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hz : _ ⊢[PRAAx] inst2 prefixMask (var 0) (Syn.subst (fun i => var i.succ) d) ≐ zero :=
      prefixMask_eq_zero_iff.mpr hd
    exact (hq.impE hr).impE hz
  · intro hspec
    refine (rowMaskVecInd_eq_one_iff prefixMask p N d v).mpr ?_
    ipra_enter [hr, hz] with [hspec] using [subst_lt, subst_le, subst_entry, subst_inst2]
    have hq := Prf.allE (var 0) hspec
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hd : _ ⊢[PRAAx] le (Syn.subst (fun i => var i.succ) d) (var 0) :=
      prefixMask_eq_zero_iff.mp hz
    exact (hq.impE hr).impE hd

theorem coordSubspaceInd_ne_zero_iff (p N d v : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 coordSubspaceInd v (rowMaskVecData p N d) ≐ zero)) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift d) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift v) (var 0) zero ≐ zero)) := by
  constructor
  · intro hne
    refine (coordSubspaceInd_eq_one_iff p N d v).mp ?_
    exact .orE (rowMaskVecInd_cases prefixMask p N d v) (.botE _ (hne.wk.impE Prf.hyp0)) Prf.hyp0
  · intro hspec
    have h1 := (coordSubspaceInd_eq_one_iff p N d v).mpr hspec
    exact .impI (one_ne_zero _ (h1.wk.eqSymm.eqTrans Prf.hyp0))

/-- 1. Every prefix coordinate subspace is an `𝔽_p`-subspace of `𝔽_p^N`. -/
theorem coordSubspace_isSubspace {p N d : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] isSubspace coordSubspaceInd p N (rowMaskVecData p N d) := by
  unfold isSubspace
  refine .andI ?_ ?_
  · refine (coordSubspaceInd_ne_zero_iff p N d zero).mpr ?_
    ipra_enter [_hr, _hd] with [h1] using [subst_entry]
    exact entry_zero_vec h1
  · ipra_enter [_hu, hmu, _hv, hmv] with [h1]
      using [subst_lt, subst_entry, subst_add, subst_rowMaskVecData, subst_inst2]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let d2 := Syn.shift (Syn.shift d); let u2 : PTm (n + 2) := var 1; let v2 : PTm (n + 2) := var 0
    have hsu := (coordSubspaceInd_ne_zero_iff p2 N2 d2 u2).mp hmu
    have hsv := (coordSubspaceInd_ne_zero_iff p2 N2 d2 v2).mp hmv
    refine (coordSubspaceInd_ne_zero_iff p2 N2 d2 (add p2 N2 one u2 v2)).mpr ?_
    ipra_enter [hr, hd] with [h1, hsu, hsv] using [subst_lt, subst_le, subst_entry, subst_add]
    have hqu := Prf.allE (var 0) hsu
    have hqv := Prf.allE (var 0) hsv
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hqu hqv
    have heu := (hqu.impE hr).impE hd
    have hev := (hqv.impE hr).impE hd
    have ha := entry_add_col (p := Syn.shift p2) (N := Syn.shift N2)
      (u := Syn.shift u2) (v := Syn.shift v2) (r := var 0) h1 hr
    exact ha.eqTrans ((congrAp2 remF ((congrAdd heu hev).eqTrans (add_zero zero)) (.eqRefl _)).eqTrans (rem_zero_left h1))

/-- 2. The dimension of the `d`-th prefix coordinate subspace is `d` for `d ≤ N`. -/
theorem coordSubspace_dim_eq {p N d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] subspaceDim coordSubspaceInd p N (rowMaskVecData p N d) ≐ d := by
  have h1 := le_trans one_le_two hp.andE₁
  have hW := coordSubspace_isSubspace (N := N) (d := d) h1
  have hspec := subspaceBasis_spec hp hW
  have hcard1 := subspace_card_eq_pw hp.andE₁
    hspec.andE₂.andE₁ hspec.andE₂.andE₂.andE₁ hspec.andE₂.andE₂.andE₂.andE₂
  have hcard2 := rowMaskVec_card prefixMask hp.andE₁ (prefixMask_isBool N d)
  have hsum := prefixMask_sum_eq hd
  have hpw_eq : Γ ⊢[PRAAx] pw p (subspaceDim coordSubspaceInd p N (rowMaskVecData p N d)) ≐ pw p d :=
    hcard1.eqSymm.eqTrans (hcard2.eqTrans (pw_congr_exp hsum))
  exact pw_inj_local hp.andE₁ hpw_eq

/-- Parameter packing `⟨⟨p, N⟩, x⟩` for `stdFlag w`. -/
def stdFlagData (p N x : PTm n) : PTm n := pairT (pairT p N) x

ipra_subst stdFlagData

/-- Standard coordinate flag `F_j = span{e_0, …, e_{S_j - 1}}` where `S_j = compSum w j x`. -/
def stdFlag (w : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let z := sndT (var 1)
  let p := fstT (fstT z)
  let N := sndT (fstT z)
  let x := sndT z
  inst2 coordSubspaceInd (var 0) (rowMaskVecData p N (compSum w j x))

private theorem stdFlag_at (w : PTm 2) (p N x j v : PTm n) :
    Γ ⊢[PRAAx] inst2 (stdFlag w) v (pairT j (stdFlagData p N x)) ≐
      inst2 coordSubspaceInd v (rowMaskVecData p N (compSum w j x)) := by
  let a := pairT j (stdFlagData p N x)
  have hj : Γ ⊢[PRAAx] fstT a ≐ j := fst_pair _ _
  have hz : Γ ⊢[PRAAx] sndT a ≐ stdFlagData p N x := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (sndT a)) ≐ p := (congrFst (congrFst hz)).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hN : Γ ⊢[PRAAx] sndT (fstT (sndT a)) ≐ N := (congrSnd (congrFst hz)).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hx : Γ ⊢[PRAAx] sndT (sndT a) ≐ x := (congrSnd hz).eqTrans (snd_pair _ _)
  have hcs : Γ ⊢[PRAAx] compSum w (fstT a) (sndT (sndT a)) ≐ compSum w j x := by
    ipra_rw [hj, hx] using [subst_compSum_local]
  have hd : Γ ⊢[PRAAx] rowMaskVecData (fstT (fstT (sndT a))) (sndT (fstT (sndT a))) (compSum w (fstT a) (sndT (sndT a))) ≐
      rowMaskVecData p N (compSum w j x) := by
    ipra_rw [hp, hN, hcs] using [subst_rowMaskVecData]
  rw [inst2_unfold]
  simp only [stdFlag, subst_inst2, subst_rowMaskVecData, subst_compSum_local,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 coordSubspaceInd (.eqRefl v) hd

private theorem stdFlag_mem_iff (w : PTm 2) (p N x j v : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 (stdFlag w) v (pairT j (stdFlagData p N x)) ≐ zero)) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift (compSum w j x)) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift v) (var 0) zero ≐ zero)) := by
  have hat := stdFlag_at (Γ := Γ) w p N x j v
  constructor
  · intro hne
    exact (coordSubspaceInd_ne_zero_iff p N (compSum w j x) v).mp
      (.impI (hne.wk.impE (hat.wk.eqTrans Prf.hyp0)))
  · intro hspec
    have hne := (coordSubspaceInd_ne_zero_iff p N (compSum w j x) v).mpr hspec
    exact .impI (hne.wk.impE (hat.wk.eqSymm.eqTrans Prf.hyp0))

private theorem stdFlag_mem_at {w : PTm 2} {p N x j v r : PTm n}
    (hmem : Γ ⊢[PRAAx] neg (inst2 (stdFlag w) v (pairT j (stdFlagData p N x)) ≐ zero))
    (hr : Γ ⊢[PRAAx] lt r N) (hd : Γ ⊢[PRAAx] le (compSum w j x) r) :
    Γ ⊢[PRAAx] entry p N v r zero ≐ zero := by
  have hsp := (stdFlag_mem_iff w p N x j v).mp hmem
  have hq := Prf.allE r hsp
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
  exact (hq.impE hr).impE hd

/-- 3. For any composition `w` with `∑_{i<r} w_i = N`, `stdFlag w` is a complete flag in `𝔽_p^N`. -/
theorem stdFlag_isFlag {w : PTm 2} {p N r x : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) :
    Γ ⊢[PRAAx] isFlag (stdFlag w) p N r (stdFlagData p N x) := by
  have h1 := le_trans one_le_two hp.andE₁
  unfold isFlag
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [_hj] with [h1] using [subst_le, subst_isSubspace, subst_pairT, subst_stdFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let x1 := Syn.shift x; let j : PTm (n + 1) := var 0
    have hcs := coordSubspace_isSubspace (p := p1) (N := N1) (d := compSum w j x1) h1
    unfold isSubspace at hcs ⊢
    refine .andI ?_ ?_
    · exact .impI (hcs.andE₁.wk.impE ((stdFlag_at w p1 N1 x1 j zero).wk.eqSymm.eqTrans Prf.hyp0))
    · ipra_enter [hu, hmu, hv, hmv] with [h1]
        using [subst_lt, subst_le, subst_entry, subst_add, subst_pairT, subst_stdFlagData, subst_inst2]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let x2 := Syn.shift x1; let j2 := Syn.shift j
      let p3 := Syn.shift p2; let N3 := Syn.shift N2; let x3 := Syn.shift x2; let j3 := Syn.shift j2
      have hu' := Prf.impI (φ := inst2 coordSubspaceInd (var 1) (rowMaskVecData p3 N3 (compSum w j3 x3)) ≐ zero)
        (hmu.wk.impE ((stdFlag_at w p3 N3 x3 j3 (var 1)).wk.eqTrans Prf.hyp0))
      have hv' := Prf.impI (φ := inst2 coordSubspaceInd (var 0) (rowMaskVecData p3 N3 (compSum w j3 x3)) ≐ zero)
        (hmv.wk.impE ((stdFlag_at w p3 N3 x3 j3 (var 0)).wk.eqTrans Prf.hyp0))
      have hadd := isSubspace_add (p := p3) (N := N3) (coordSubspace_isSubspace (p := p3) (N := N3) (d := compSum w j3 x3) h1) hu hu' hv hv'
      exact Prf.impI (hadd.wk.impE ((stdFlag_at w p3 N3 x3 j3 (add p3 N3 one (var 1) (var 0))).wk.eqSymm.eqTrans Prf.hyp0))
  · ipra_enter [_hj] with [h1] using [subst_lt, subst_subOf, subst_pairT, subst_stdFlagData]
    unfold subOf
    ipra_enter [_hv, hmem] using [subst_size, subst_inst2, subst_pairT, subst_stdFlagData]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let x2 := Syn.shift (Syn.shift x); let j2 : PTm (n + 2) := var 1; let v2 : PTm (n + 2) := var 0
    have hsp := (stdFlag_mem_iff w p2 N2 x2 j2 v2).mp hmem
    refine (stdFlag_mem_iff w p2 N2 x2 (succ j2) v2).mpr ?_
    ipra_enter [hr, hd] with [hsp] using [subst_lt, subst_le, subst_entry, subst_compSum_local]
    have hq := Prf.allE (var 0) hsp
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero, subst_compSum_local,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    refine (hq.impE hr).impE (le_trans (compSum_mono_le w (le_succ_self _)) hd)
  · ipra_enter [hv, hmem] with [h1] using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_stdFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let x1 := Syn.shift x; let v1 : PTm (n + 1) := var 0
    have hsp := (stdFlag_mem_iff w p1 N1 x1 zero v1).mp hmem
    have hcs0 := compSum_zero (Γ := neg (inst2 (stdFlag w) v1 (pairT zero (stdFlagData p1 N1 x1)) ≐ zero) :: lt v1 (size p1 N1 one) :: Γ.map Fm.shift) w x1
    refine ext h1 hv (zero_lt N1 one h1) ?_
    ipra_enter [hc, hr] with [hsp, hcs0, h1] using [subst_lt, subst_entry]
    have hc0 : _ ⊢[PRAAx] var 1 ≐ zero := Order.eq_zero_of_lt_one hc
    have hq := Prf.allE (var 0) hsp
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have he := (hq.impE hr).impE (le_congr hcs0.eqSymm (.eqRefl _) (zero_le (var 0)))
    ipra_rw [hc0] using [subst_entry]
    exact he.eqTrans (entry_zero_vec h1).eqSymm
  · ipra_enter [_hv] with [hsum] using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_stdFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let x1 := Syn.shift x; let v1 : PTm (n + 1) := var 0
    refine (stdFlag_mem_iff w p1 N1 x1 r1 v1).mpr ?_
    ipra_enter [hr, hd] with [hsum] using [subst_lt, subst_le, subst_entry, subst_compSum_local]
    exact .botE _ (lt_irrefl (var 0) _ (le_trans (le_congr (.eqRefl _) hsum.eqSymm hr) hd))

/-- 4. Dimension of the `j`-th subspace of `stdFlag w` equals `compSum w j x` for `j ≤ r`. -/
theorem stdFlag_dim_eq {w : PTm 2} {p N r x j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hj : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] subspaceDim (stdFlag w) p N (pairT j (stdFlagData p N x)) ≐ compSum w j x := by
  have h1 := le_trans one_le_two hp.andE₁
  have hF : Γ ⊢[PRAAx] isFlag (stdFlag w) p N r (stdFlagData p N x) := stdFlag_isFlag (w := w) hp hsum
  have hFj := isFlag_subspace hF hj
  have hdj : Γ ⊢[PRAAx] le (compSum w j x) N :=
    le_congr (.eqRefl _) hsum (compSum_mono_le w hj)
  have hW := coordSubspace_isSubspace (p := p) (N := N) (d := compSum w j x) h1
  have hsp1 := subspaceBasis_spec hp hFj
  have hsp2 := subspaceBasis_spec hp hW
  have hcard1 := subspace_card_eq_pw hp.andE₁
    hsp1.andE₂.andE₁ hsp1.andE₂.andE₂.andE₁ hsp1.andE₂.andE₂.andE₂.andE₂
  have hcard2 := subspace_card_eq_pw hp.andE₁
    hsp2.andE₂.andE₁ hsp2.andE₂.andE₂.andE₁ hsp2.andE₂.andE₂.andE₂.andE₂
  have hrank_eq : Γ ⊢[PRAAx]
      rank (stdFlag w) (size p N one) (pairT j (stdFlagData p N x)) ≐
      rank coordSubspaceInd (size p N one) (rowMaskVecData p N (compSum w j x)) := by
    unfold rank
    refine sum_congr_body_local ?_
    ipra_enter [_hv] using [subst_lt, subst_inst2, subst_pairT, subst_stdFlagData, subst_rowMaskVecData]
    rw [inst2_sgB, inst2_sgB]
    simp only [subst_compSum_local]
    exact sg_congr_local (stdFlag_at w _ _ _ _ (var 0))
  have hdim_eq := pw_inj_local hp.andE₁ (hcard1.eqSymm.eqTrans (hrank_eq.eqTrans hcard2))
  exact hdim_eq.eqTrans (coordSubspace_dim_eq hp hdj)

/-- 5. Step width `flagStepWidthVal (stdFlag w) p N (stdFlagData p N x) i` equals `inst2 w i x`. -/
theorem stdFlag_stepWidth_eq {w : PTm 2} {p N r x i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] flagStepWidthVal (stdFlag w) p N (stdFlagData p N x) i ≐ inst2 w i x := by
  unfold flagStepWidthVal
  refine (flagStepWidth_at (stdFlag w) p N (stdFlagData p N x) i).eqTrans ?_
  have hd0 := stdFlag_dim_eq hp hsum (le_of_lt hi)
  have hd1 := stdFlag_dim_eq hp hsum hi
  exact (congrMonus hd1 hd0).eqTrans
    ((congrMonus ((compSum_succ w i x).eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans (add_monus _ _))

private theorem mbu_one_lt {a b : PTm n}
    (h : Γ ⊢[PRAAx] lt a b ⋎ (lt b a ⋏ inst2 (one : PTm 2) (pairT b a) zero ≐ zero)) :
    Γ ⊢[PRAAx] lt a b := by
  refine .orE h Prf.hyp0 ?_
  have h10 : (lt b a ⋏ inst2 (one : PTm 2) (pairT b a) zero ≐ zero) :: Γ ⊢[PRAAx] (one : PTm n) ≐ zero := by
    have ht : (lt b a ⋏ inst2 (one : PTm 2) (pairT b a) zero ≐ zero) :: Γ ⊢[PRAAx]
        inst2 (one : PTm 2) (pairT b a) zero ≐ zero := Prf.hyp0.andE₂
    have hEq : inst2 (one : PTm 2) (pairT b a) zero = one := by rw [inst2_unfold, subst_one_local]
    exact (Prf.eqRefl (one : PTm n)).eqTrans (hEq ▸ ht)
  exact .botE _ (one_ne_zero _ h10)

private theorem mbu_entry_zero_of_lt {w : PTm 2} {p N r x A j row col : PTm n}
    (hmbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero A)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hrN : Γ ⊢[PRAAx] lt row N) (hcN : Γ ⊢[PRAAx] lt col N)
    (hrow_ge : Γ ⊢[PRAAx] le (compSum w j x) row)
    (hcol_lt : Γ ⊢[PRAAx] lt col (compSum w j x)) :
    Γ ⊢[PRAAx] entry p N A row col ≐ zero := by
  have hrC := lt_congr (.eqRefl row) hsum.eqSymm hrN
  have hcC := lt_congr (.eqRefl col) hsum.eqSymm hcN
  have hbc_lt := blockOf_lt_of_lt_compSum hcC hcol_lt
  have hbr_ge := le_blockOf_of_compSum_le hrC hrow_ge
  have hforb : Γ ⊢[PRAAx]
      lt (blockOf w r x col) (blockOf w r x row) ⋎
        (lt (blockOf w r x row) (blockOf w r x col) ⋏
          inst2 (one : PTm 2) (pairT (blockOf w r x row) (blockOf w r x col)) zero ≐ zero) :=
    .orI₁ (lt_of_lt_of_le hbc_lt hbr_ge)
  have hA0 := isMaskedBlockUpper_at hmbu hrC hcC hforb
  ipra_rw [hsum] at hA0 using [subst_entry]
  exact hA0

/-- 6a. `A < size p N N` preserves `stdFlag w` iff `A` is masked block-upper-triangular
for composition `w` with mask `one` (i.e. ordinary parabolic block-upper-triangular). -/
theorem stdFlag_preserves_iff_mbu {w : PTm 2} {p N r x A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] preservesFlag (stdFlag w) p N r A (stdFlagData p N x)) ↔
    (Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero A) := by
  have h1 := le_trans one_le_two hp.andE₁
  constructor
  · intro hpres
    unfold isMaskedBlockUpper
    ipra_enter [hrN, hcN, hforb] with [hpres, hsum, h1, hA, hp]
      using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_preservesFlag]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let r2 := Syn.shift (Syn.shift r); let x2 := Syn.shift (Syn.shift x); let A2 := Syn.shift (Syn.shift A)
    let row : PTm (n + 2) := var 1; let col : PTm (n + 2) := var 0
    have hlt_blk := mbu_one_lt hforb
    let j := succ (blockOf w r2 x2 col)
    have hcol_bounds := blockOf_bounds (w := w) hcN
    have hrow_bounds := blockOf_bounds (w := w) hrN
    have hrow_lt_r : _ ⊢[PRAAx] lt (blockOf w r2 x2 row) r2 := (blockOf_lt (k := r2) (x := x2) (r := row) w hrN).andE₁
    have hj_le_r : _ ⊢[PRAAx] le j r2 := le_trans hlt_blk (le_of_lt hrow_lt_r)
    let ec := colVec p2 N2 (unit p2 N2) col
    have hc_lt_N : _ ⊢[PRAAx] lt col N2 := lt_congr (.eqRefl col) hsum hcN
    have hr_lt_N : _ ⊢[PRAAx] lt row N2 := lt_congr (.eqRefl row) hsum hrN
    have hec_lt : _ ⊢[PRAAx] lt ec (size p2 N2 one) := colVec_lt p2 N2 (unit p2 N2) col h1
    have hec_in := (stdFlag_mem_iff w p2 N2 x2 j ec).mpr (by
      ipra_enter [hi, hdi] with [hp, hcol_bounds, hc_lt_N, h1]
        using [subst_lt, subst_le, subst_entry, SubspaceSplitting.subst_colVec, subst_unit]
      let p3 := Syn.subst (fun i => var i.succ) p2
      let N3 := Syn.subst (fun i => var i.succ) N2
      let col3 := Syn.subst (fun i => var i.succ) col
      have hent := entry_colVec_eq (M := unit p3 N3) (c := col3) h1 hi
      have hua := unit_at hp.andE₁ hi hc_lt_N
      have hcol_lt_S := hcol_bounds.andE₂
      have hne : _ ⊢[PRAAx] neg (var 0 ≐ col3) :=
        .impI (lt_irrefl col3 _
          (le_congr (.eqRefl (succ col3)) Prf.hyp0 (lt_of_lt_of_le hcol_lt_S.wk hdi.wk)))
      have hres := hent.eqTrans (hua.eqTrans (eqb_of_ne (Order.ne_symm hne)))
      dsimp only [ec]
      simp only [SubspaceSplitting.subst_colVec, subst_unit]
      exact hres)
    have hmul_in := preservesSubspace_at (preservesFlag_at hpres hj_le_r) hec_lt hec_in
    have hmul_sp := (stdFlag_mem_iff w p2 N2 x2 j (mul p2 N2 N2 one A2 ec)).mp hmul_in
    have hrow_ge : _ ⊢[PRAAx] le (compSum w j x2) row :=
      le_trans (compSum_mono_le w hlt_blk) hrow_bounds.andE₁
    have hq := Prf.allE row hmul_sp
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
    have hzero := (hq.impE hr_lt_N).impE hrow_ge
    have hcol_mul := colVec_mul_eq (p := p2) (N := N2) (k := N2) (A := A2) (P := unit p2 N2) (c := col) h1 hc_lt_N
    have h1' := entry_colVec_eq (M := mul p2 N2 N2 N2 A2 (unit p2 N2)) (c := col) h1 hr_lt_N
    ipra_rw [hcol_mul.eqSymm] at hzero using [subst_entry]
    have hzero2 := h1'.eqSymm.eqTrans hzero
    ipra_rw [mul_unit hp.andE₁ hA] at hzero2 using [subst_entry]
    ipra_rw [hsum.eqSymm] at hzero2 using [subst_entry]
    exact hzero2
  · intro hmbu
    unfold preservesFlag
    ipra_enter [hj] with [hmbu, hsum, h1, hA, hp]
      using [subst_le, subst_preservesSubspace, subst_pairT, subst_stdFlagData, subst_compSum_local]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let x1 := Syn.shift x; let A1 := Syn.shift A; let j : PTm (n + 1) := var 0
    unfold preservesSubspace
    ipra_enter [_hv, hmv] with [hmbu, hsum, h1, hA, hp, hj]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_pairT, subst_stdFlagData, subst_compSum_local]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
    let x2 := Syn.shift x1; let A2 := Syn.shift A1; let j2 := Syn.shift j; let v2 : PTm (n + 2) := var 0
    refine (stdFlag_mem_iff w p2 N2 x2 j2 (mul p2 N2 N2 one A2 v2)).mpr ?_
    ipra_enter [hrN, hrow_ge] with [hmbu, hsum, h1, hmv, hj]
      using [subst_lt, subst_le, subst_entry, subst_mul, subst_inst2, subst_pairT, subst_stdFlagData, subst_compSum_local]
    let row : PTm (n + 3) := var 0
    let p3 := Syn.shift p2; let N3 := Syn.shift N2; let r3 := Syn.shift r2
    let x3 := Syn.shift x2; let A3 := Syn.shift A2; let j3 := Syn.shift j2; let v3 := Syn.shift v2
    have hm := entry_mul_col (p := p3) (N := N3) (A := A3) (v := v3) (r := row) h1 hrN
    refine hm.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_zero_left h1))
    unfold dot
    refine sum_zero_of_all_zero ?_
    ipra_enter [hcN] with [hmbu, hsum, h1, hmv, hrow_ge, hrN, hj]
      using [subst_lt, subst_inst2, subst_pairT, subst_stdFlagData, subst_compSum_local]
    let col : PTm (n + 4) := var 0
    let p4 := Syn.shift p3; let N4 := Syn.shift N3; let r4 := Syn.shift r3
    let x4 := Syn.shift x3; let A4 := Syn.shift A3; let j4 := Syn.shift j3
    let v4 := Syn.shift v3; let row4 := Syn.shift row
    refine .orE (le_total (compSum w j4 x4) col) ?_ ?_
    · have hv0 := stdFlag_mem_at hmv.wk hcN.wk Prf.hyp0
      exact (factor_at p4 N4 N4 A4 v4 row4 zero col).eqTrans ((congrMul (.eqRefl _) hv0).eqTrans (mul_zero _))
    · refine .orE (eq_or_ne col (compSum w j4 x4)) ?_ ?_
      · exact (factor_at p4 N4 N4 A4 v4 row4 zero col).eqTrans
          ((congrMul (.eqRefl _) (stdFlag_mem_at hmv.wk.wk hcN.wk.wk
            (le_congr (.eqRefl (compSum w j4 x4)) Prf.hyp0.eqSymm (le_refl (compSum w j4 x4))))).eqTrans (mul_zero _))
      · exact (factor_at p4 N4 N4 A4 v4 row4 zero col).eqTrans
          ((congrMul (mbu_entry_zero_of_lt hmbu.wk.wk hsum.wk.wk hrN.wk.wk hcN.wk.wk
            hrow_ge.wk.wk (Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0)) (.eqRefl _)).eqTrans (zero_mul _))

/-- 6b. Concrete indicator equality: `flagStabInd (stdFlag w)` equals `maskedBlockUpperGLInd w one`
without any basis change. -/
theorem stdFlag_flagStab_eq_mbu {w : PTm 2} {p N r x A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐
      inst2 (maskedBlockUpperGLInd w (one : PTm 2)) A (mbuData p r x zero) := by
  have hF := stdFlag_isFlag (w := w) hp hsum
  have hmbu_at := maskedBlockUpperGLInd_at (Γ := Γ) w (one : PTm 2) p r x zero A
  have hft_congr : Γ ⊢[PRAAx] frameTest p (compSum w r x) (compSum w r x) A ≐ frameTest p N N A := by
    ipra_rw [hsum] using [subst_frameTest]
  refine .orE (flagStabInd_cases (stdFlag w) p N r (stdFlagData p N x) A) ?_ ?_
  · have hfs0 : (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero) :: Γ ⊢[PRAAx]
        inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero := Prf.hyp0
    refine .orE (frameTest_cases p N N A) ?_ ?_
    · have hmul0 : (frameTest p N N A ≐ zero) :: (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero) :: Γ ⊢[PRAAx] frameTest p (compSum w r x) (compSum w r x) A * inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ zero := (congrMul (hft_congr.wk.wk.eqTrans Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
      exact hfs0.wk.eqTrans (hmbu_at.wk.wk.eqTrans hmul0).eqSymm
    · refine .orE (maskedBlockUpperInd_cases w (one : PTm 2) p r x zero A) ?_ ?_
      · have hmul0 : (inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ zero) :: (frameTest p N N A ≐ one) :: (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero) :: Γ ⊢[PRAAx] frameTest p (compSum w r x) (compSum w r x) A * inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ zero := (congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)
        exact hfs0.wk.wk.eqTrans (hmbu_at.wk.wk.wk.eqTrans hmul0).eqSymm
      · have hmbu_eq : (inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ one) ::
            (frameTest p N N A ≐ one) ::
            (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero) :: Γ ⊢[PRAAx]
            inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ one := Prf.hyp0
        have hft_eq : (inst2 (maskedBlockUpperInd w (one : PTm 2)) A (mbuData p r x zero) ≐ one) ::
            (frameTest p N N A ≐ one) ::
            (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ zero) :: Γ ⊢[PRAAx]
            frameTest p N N A ≐ one := Prf.hyp1
        have hmbu := (maskedBlockUpperInd_eq_one_iff w (one : PTm 2) p r x zero A).mp hmbu_eq
        have hpres := (stdFlag_preserves_iff_mbu hp.wk.wk.wk hsum.wk.wk.wk hA.wk.wk.wk).mpr hmbu
        have hfs1 := (flagStabInd_eq_one_iff hp.wk.wk.wk hF.wk.wk.wk hA.wk.wk.wk).mpr (.andI (.andI hA.wk.wk.wk hft_eq) hpres)
        exact .botE _ (one_ne_zero _ (hfs1.eqSymm.eqTrans hfs0.wk.wk))
  · have hfs1 : (inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ one) :: Γ ⊢[PRAAx]
        inst2 (flagStabInd (stdFlag w)) A (flagStabData p N r (stdFlagData p N x)) ≐ one := Prf.hyp0
    have hgl_pres := (flagStabInd_eq_one_iff hp.wk hF.wk hA.wk).mp hfs1
    have hmbu := (stdFlag_preserves_iff_mbu hp.wk hsum.wk hA.wk).mp hgl_pres.andE₂
    have hmi1 := (maskedBlockUpperInd_eq_one_iff w (one : PTm 2) p r x zero A).mpr hmbu
    exact hfs1.eqTrans (hmbu_at.wk.eqTrans ((congrMul (hft_congr.wk.eqTrans hgl_pres.andE₁.andE₂) hmi1).eqTrans (LeanProofs.IPRA.one_mul (one : PTm n)))).eqSymm

/-! ## Section 2 — Flag transport, standard-flag diagonal readout & flag-choice independence -/

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem zprod_congr_upto (f g : ZB) (k x y : PTm n)
    (hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f k x) (zprod g k y) := by
  have hind : ∀ (m : PTm n), Γ ⊢[PRAAx] le m k ⟶ ZT.eq (zprod f m x) (zprod g m y) := by
    intro m
    ipra_induct m using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod]
    · exact .impI (zt_eq_trans (zprod_zero f x) (zt_eq_symm (zprod_zero g y)))
    · ipra_step [ih] with [hstep]
        using [Fm.subst_imp, subst_le, subst_lt, ZT.subst_eq, subst_zprod]
      ipra_enter [hlt] with [ih, hstep] using [subst_le, subst_lt, ZT.subst_eq, subst_zprod]
      have hq := Prf.allE (var 0) hstep
      simp only [Fm.subst_imp, ZT.subst_eq, ZB.subst_val, subst_lt, Syn.subst_var,
        Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact zt_eq_trans (zprod_succ f _ _)
        (zt_eq_trans (zt_mul_congr (ih.impE (le_of_lt hlt)) (hq.impE hlt)) (zt_eq_symm (zprod_succ g _ _)))
  exact (hind k).impE (le_refl k)

private theorem compSum_flagStepWidth_eq_compSum {F w : PTm 2} {p N r zF x j : PTm n}
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hj : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] compSum (flagStepWidth F) j (flagData p N zF) ≐ compSum w j x := by
  have hind : ∀ (m : PTm n), Γ ⊢[PRAAx] le m r ⟶
      compSum (flagStepWidth F) m (flagData p N zF) ≐ compSum w m x := by
    intro m
    ipra_induct m using [Fm.subst_imp, subst_le, subst_compSum_local, subst_flagData]
    · exact .impI ((compSum_zero (flagStepWidth F) _).eqTrans (compSum_zero w _).eqSymm)
    · ipra_step [ih] with [hmatch_w]
        using [Fm.subst_imp, subst_le, subst_lt, subst_compSum_local, subst_flagData]
      ipra_enter [hlt] with [ih, hmatch_w] using [subst_le, subst_lt, subst_compSum_local, subst_flagData]
      have hq := Prf.allE (var 0) hmatch_w
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_flagStepWidthVal, subst_inst2,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      have hstep : _ ⊢[PRAAx] inst2 (flagStepWidth F) (var 0) (flagData (Syn.shift p) (Syn.shift N) (Syn.shift zF)) ≐
          inst2 w (var 0) (Syn.shift x) := hq.impE hlt
      exact (compSum_succ (flagStepWidth F) _ _).eqTrans
        ((congrAdd (ih.impE (le_of_lt hlt)) hstep).eqTrans (compSum_succ w _ _).eqSymm)
  exact (hind j).impE hj

private theorem isTransitiveMask_one (r : PTm n) :
    Γ ⊢[PRAAx] isTransitiveMask (one : PTm 2) r zero := by
  unfold isTransitiveMask
  ipra_enter [_ha] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_zero]
  ipra_enter [_hb] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_zero]
  ipra_enter [_hc, _hab, _hbc, _h1, _h2] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_zero]
  have hEq : inst2 (one : PTm 2) (pairT (var 2) (var 0)) (zero : PTm (n + 3)) = (one : PTm (n + 3)) := by
    rw [inst2_unfold, subst_one_local]
  exact .impI (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hEq ▸ Prf.hyp0))

private theorem entry_congr_col {p m A i c₁ c₂ : PTm n} (h : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p m A i c₁ ≐ entry p m A i c₂ := by
  ipra_rw [h] using [subst_entry]

private theorem lowerPart_eq_zero_iff_entries {p N d u : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le d N) (hu : Γ ⊢[PRAAx] lt u (size p N one)) :
    (Γ ⊢[PRAAx] lowerPart p d (monus N d) one u ≐ zero) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift d) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift u) (var 0) zero ≐ zero)) := by
  have hsp : Γ ⊢[PRAAx] N ≐ d + monus N d := eq_add_of_le hd
  constructor
  · intro hlz
    ipra_enter [hrN, hdr] with [h1, hsp, hu, hlz] using [subst_lt, subst_le, subst_entry, PTm.subst_zero]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let d1 := Syn.shift d; let u1 := Syn.shift u
    let row : PTm (n + 1) := var 0
    let k := monus row d1
    have hrow_eq : _ ⊢[PRAAx] row ≐ d1 + k := eq_add_of_le hdr
    have hk_lt : _ ⊢[PRAAx] lt k (monus N1 d1) :=
      LeanProofs.IPRA.Order.lt_of_add_lt_add_left (c := d1) (lt_congr hrow_eq hsp hrN)
    have hlp := lowerPart_at h1 hsp hu hk_lt (one_le_succ zero)
    ipra_rw [hrow_eq] using [subst_entry]
    have hlp' := hlp.eqSymm
    ipra_rw [hlz] at hlp' using [subst_entry]
    exact hlp'.eqTrans (entry_zero_vec h1)
  · intro hall
    refine ext h1 (lowerPart_lt d (monus N d) one u h1) (zero_lt (monus N d) one h1) ?_
    ipra_enter [hc, hi] with [h1, hsp, hu, hall] using [subst_lt, subst_entry]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let d2 := Syn.shift (Syn.shift d); let u2 := Syn.shift (Syn.shift u)
    let c : PTm (n + 2) := var 1; let i : PTm (n + 2) := var 0
    have hc0 : _ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
    have hrN : _ ⊢[PRAAx] lt (d2 + i) N2 :=
      lt_congr (.eqRefl _) hsp.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left d2 hi)
    have hlp := lowerPart_at h1 hsp hu hi (one_le_succ zero)
    have hq := Prf.allE (d2 + i) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hz := (hq.impE hrN).impE (le_add_right_local d2 i)
    exact (entry_congr_col hc0).eqTrans
      (hlp.eqTrans (hz.eqTrans ((entry_zero_vec h1).eqSymm.eqTrans (entry_congr_col hc0.eqSymm))))

private theorem mbu_mul_mbu {w : PTm 2} {p N r x A B : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (_hA_lt : Γ ⊢[PRAAx] lt A (size p N N)) (_hB_lt : Γ ⊢[PRAAx] lt B (size p N N))
    (hA : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero A)
    (hB : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero B) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero (mul p N N N A B) := by
  unfold isMaskedBlockUpper
  ipra_enter [hrC, hcC, hforb] with [h1, hsum, hA, hB]
    using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_mul]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let r2 := Syn.shift (Syn.shift r); let x2 := Syn.shift (Syn.shift x)
  let A2 := Syn.shift (Syn.shift A); let B2 := Syn.shift (Syn.shift B)
  let row : PTm (n + 2) := var 1; let col : PTm (n + 2) := var 0
  have hlt_blk := mbu_one_lt hforb
  have hrN : _ ⊢[PRAAx] lt row N2 := lt_congr (.eqRefl row) hsum hrC
  have hcN : _ ⊢[PRAAx] lt col N2 := lt_congr (.eqRefl col) hsum hcC
  have hrow_bounds := blockOf_bounds (w := w) hrC
  have hcol_bounds := blockOf_bounds (w := w) hcC
  let j := succ (blockOf w r2 x2 col)
  have hrow_ge : _ ⊢[PRAAx] le (compSum w j x2) row :=
    le_trans (compSum_mono_le w hlt_blk) hrow_bounds.andE₁
  have hcol_lt_S : _ ⊢[PRAAx] lt col (compSum w j x2) := hcol_bounds.andE₂
  ipra_rw [hsum] using [subst_entry, subst_mul]
  refine (mul_at N2 A2 B2 h1 hrN hcN).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_zero_left h1))
  unfold dot
  refine sum_zero_of_all_zero ?_
  ipra_enter [hkN] with [h1, hsum, hA, hB, hrN, hcN, hrow_ge, hcol_lt_S]
    using [subst_lt, subst_compSum_local]
  let k : PTm (n + 3) := var 0
  let p3 := Syn.shift p2; let N3 := Syn.shift N2; let r3 := Syn.shift r2
  let x3 := Syn.shift x2; let A3 := Syn.shift A2; let B3 := Syn.shift B2
  let row3 := Syn.shift row; let col3 := Syn.shift col; let j3 := Syn.shift j
  refine .orE (le_total (compSum w j3 x3) k) ?_ ?_
  · exact (factor_at p3 N3 N3 A3 B3 row3 col3 k).eqTrans
      ((congrMul (.eqRefl _) (mbu_entry_zero_of_lt hB.wk hsum.wk hkN.wk hcN.wk Prf.hyp0 hcol_lt_S.wk)).eqTrans (mul_zero _))
  · refine .orE (eq_or_ne k (compSum w j3 x3)) ?_ ?_
    · exact (factor_at p3 N3 N3 A3 B3 row3 col3 k).eqTrans
        ((congrMul (.eqRefl _) (mbu_entry_zero_of_lt hB.wk.wk hsum.wk.wk hkN.wk.wk hcN.wk.wk
          (le_congr (.eqRefl (compSum w j3 x3)) Prf.hyp0.eqSymm (le_refl _)) hcol_lt_S.wk.wk)).eqTrans (mul_zero _))
    · exact (factor_at p3 N3 N3 A3 B3 row3 col3 k).eqTrans
        ((congrMul (mbu_entry_zero_of_lt hA.wk.wk hsum.wk.wk hrN.wk.wk hkN.wk.wk
          hrow_ge.wk.wk (Order.lt_of_le_of_ne Prf.hyp1 Prf.hyp0)) (.eqRefl _)).eqTrans (zero_mul _))

private theorem mbu_low_left_zero {w : PTm 2} {p N r x A i : PTm n}
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) (hi : Γ ⊢[PRAAx] lt i r)
    (hA : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero A) :
    let a := compSum w i x
    let wi := inst2 w i x
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift wi) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift A))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) := by
  intro a wi
  have hS_eq : Γ ⊢[PRAAx] compSum w (succ i) x ≐ a + wi := compSum_succ w i x
  have hS_leN : Γ ⊢[PRAAx] le (a + wi) N :=
    le_congr hS_eq hsum (compSum_mono_le w hi)
  dsimp only [a, wi] at hS_leN ⊢
  ipra_enter [ht] with [hsum, hS_leN, hA]
    using [subst_lt, subst_entry, subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_monus, PTm.subst_succ]
  ipra_enter [hc] with [hsum, hS_leN, hA, ht]
    using [subst_lt, subst_entry, subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_monus, PTm.subst_succ]
  let N2 := Syn.shift (Syn.shift N); let i2 := Syn.shift (Syn.shift i); let x2 := Syn.shift (Syn.shift x)
  let a2 := compSum w i2 x2; let wi2 := inst2 w i2 x2
  let t : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  have hrN : _ ⊢[PRAAx] lt (a2 + t) N2 :=
    lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left a2 ht) hS_leN
  have hcN : _ ⊢[PRAAx] lt c N2 :=
    lt_of_lt_of_le hc (le_trans (le_add_right_local a2 wi2) hS_leN)
  exact mbu_entry_zero_of_lt hA hsum hrN hcN (le_add_right_local a2 t) hc

private theorem mbu_low_right_zero {w : PTm 2} {p N r x B i : PTm n}
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) (hi : Γ ⊢[PRAAx] lt i r)
    (hB : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero B) :
    let a := compSum w i x
    let wi := inst2 w i x
    let b := monus N (a + wi)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift wi)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift wi) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
  intro a wi b
  have hS_eq : Γ ⊢[PRAAx] compSum w (succ i) x ≐ a + wi := compSum_succ w i x
  have hS_leN : Γ ⊢[PRAAx] le (a + wi) N :=
    le_congr hS_eq hsum (compSum_mono_le w hi)
  have hn : Γ ⊢[PRAAx] N ≐ (a + wi) + b := eq_add_of_le hS_leN
  dsimp only [a, wi, b] at hS_eq hn ⊢
  ipra_enter [ht] with [hsum, hS_eq, hn, hB]
    using [subst_lt, subst_entry, subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_monus, PTm.subst_succ]
  ipra_enter [hc] with [hsum, hS_eq, hn, hB, ht]
    using [subst_lt, subst_entry, subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_monus, PTm.subst_succ]
  let N2 := Syn.shift (Syn.shift N); let i2 := Syn.shift (Syn.shift i); let x2 := Syn.shift (Syn.shift x)
  let a2 := compSum w i2 x2; let wi2 := inst2 w i2 x2; let b2 := monus N2 (a2 + wi2)
  let t : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  have hrN : _ ⊢[PRAAx] lt (a2 + wi2 + t) N2 :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left (a2 + wi2) ht)
  have hcN : _ ⊢[PRAAx] lt (a2 + c) N2 :=
    lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left a2 hc)
      (le_congr (.eqRefl _) hn.eqSymm (le_add_right_local (a2 + wi2) b2))
  exact mbu_entry_zero_of_lt hB hsum hrN hcN
    (le_congr hS_eq.eqSymm (.eqRefl _) (le_add_right_local (a2 + wi2) t))
    (lt_congr (.eqRefl _) hS_eq.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 hc))

private theorem flagBasis_stdFlag_isMBU {w : PTm 2} {p N r x : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) :
    let Q := sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r)
    Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Q := by
  intro Q
  have h1 := le_trans one_le_two hp.andE₁
  have hF := stdFlag_isFlag (w := w) hp hsum
  unfold isMaskedBlockUpper
  dsimp only [Q]
  ipra_enter [hrC, hcC, hforb] with [hp, h1, hF, hsum]
    using [subst_lt, subst_blockOf, subst_compSum_local, subst_entry, subst_flagBasisIter, subst_sndT, subst_stdFlagData]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let r2 := Syn.shift (Syn.shift r); let x2 := Syn.shift (Syn.shift x)
  let row : PTm (n + 2) := var 1; let col : PTm (n + 2) := var 0
  let Q2 := sndT (flagBasisIter (stdFlag w) p2 N2 (stdFlagData p2 N2 x2) r2)
  have hlt_blk := mbu_one_lt hforb
  let j := succ (blockOf w r2 x2 col)
  have hrow_bounds := blockOf_bounds (w := w) hrC
  have hcol_bounds := blockOf_bounds (w := w) hcC
  have hrow_lt_r : _ ⊢[PRAAx] lt (blockOf w r2 x2 row) r2 := (blockOf_lt w hrC).andE₁
  have hj_le_r : _ ⊢[PRAAx] le j r2 := le_trans hlt_blk (le_of_lt hrow_lt_r)
  have hdj_eq : _ ⊢[PRAAx] fstT (flagBasisIter (stdFlag w) p2 N2 (stdFlagData p2 N2 x2) j) ≐ compSum w j x2 :=
    (compSum_flagStepWidth_eq_iter hp hF hj_le_r).eqSymm.eqTrans
      (compSum_flagStepWidth_eq_compSum (by
        ipra_enter [hi] with [hp, hsum] using [subst_lt, subst_flagStepWidthVal, subst_inst2, subst_stdFlagData, subst_compSum_local]
        exact stdFlag_stepWidth_eq hp hsum hi) hj_le_r)
  have hcol_lt_d : _ ⊢[PRAAx] lt col (fstT (flagBasisIter (stdFlag w) p2 N2 (stdFlagData p2 N2 x2) j)) :=
    lt_congr (.eqRefl col) hdj_eq.eqSymm hcol_bounds.andE₂
  have hmem := flagBasis_prefix_col_in_subspace hp hF hj_le_r hcol_lt_d
  have hrN : _ ⊢[PRAAx] lt row N2 := lt_congr (.eqRefl row) hsum hrC
  have hrow_ge : _ ⊢[PRAAx] le (compSum w j x2) row :=
    le_trans (compSum_mono_le w hlt_blk) hrow_bounds.andE₁
  have hent0 := stdFlag_mem_at hmem hrN hrow_ge
  have hres : _ ⊢[PRAAx] entry p2 N2 Q2 row col ≐ zero :=
    (entry_colVec_eq (M := Q2) (c := col) h1 hrN).eqSymm.eqTrans hent0
  ipra_rw [hsum] using [subst_entry]
  exact hres

private theorem primaryValue_congr {p₁ p₂ t₁ t₂ d₁ d₂ H₁ H₂ T₁ T₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (ht : Γ ⊢[PRAAx] t₁ ≐ t₂)
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hH : Γ ⊢[PRAAx] H₁ ≐ H₂) (hT : Γ ⊢[PRAAx] T₁ ≐ T₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p₁ t₁ d₁ H₁ T₁) (primaryValue p₂ t₂ d₂ H₂ T₂) := by
  ipra_rw [hp, ht, hd, hH, hT] using [ZT.subst_eq, subst_primaryValue]
  exact zt_eq_refl

/-- Packed parameter `⟨⟨⟨p, N⟩, ⟨r, x⟩⟩, ⟨B, zD⟩⟩` for `stdDiagStepPrimaryZB`. -/
def stdDiagProdData (p N r x B zD : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r x)) (pairT B zD)

ipra_subst stdDiagProdData

/-- Signed factor evaluating `primaryValue p w_i d_i H_i (diagBlock p N a_i w_i b_i B)` directly
without basis-change conjugation. -/
def stdDiagStepPrimaryZB (w dH : PTm 2) : ZB :=
  let z := var 1
  let p := fstT (fstT (fstT z))
  let N := sndT (fstT (fstT z))
  let _r := fstT (sndT (fstT z))
  let x := sndT (sndT (fstT z))
  let B := fstT (sndT z)
  let zD := sndT (sndT z)
  let i := var 0
  let a := compSum w i x
  let wi := inst2 w i x
  let b := monus N (a + wi)
  let dHi := inst2 dH i zD
  let v := primaryValue p wi (fstT dHi) (sndT dHi) (diagBlock p N a wi b B)
  ⟨v.pos, v.neg⟩

private theorem stdDiagStepPrimaryZB_val (w dH : PTm 2) (p N r x B zD i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((stdDiagStepPrimaryZB w dH).val i (stdDiagProdData p N r x B zD))
      (primaryValue p (inst2 w i x) (fstT (inst2 dH i zD)) (sndT (inst2 dH i zD))
        (diagBlock p N (compSum w i x) (inst2 w i x) (monus N (compSum w i x + inst2 w i x)) B)) := by
  let z := stdDiagProdData p N r x B zD
  have hev : (stdDiagStepPrimaryZB w dH).val i z =
      primaryValue (fstT (fstT (fstT z))) (inst2 w i (sndT (sndT (fstT z))))
        (fstT (inst2 dH i (sndT (sndT z)))) (sndT (inst2 dH i (sndT (sndT z))))
        (diagBlock (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
          (compSum w i (sndT (sndT (fstT z))))
          (inst2 w i (sndT (sndT (fstT z))))
          (monus (sndT (fstT (fstT z))) (compSum w i (sndT (sndT (fstT z))) + inst2 w i (sndT (sndT (fstT z)))))
          (fstT (sndT z))) := by
    unfold stdDiagStepPrimaryZB
    rw [zb_val_mk_eq]
    have hs := subst_primaryValue ![i, z]
      (fstT (fstT (fstT (var 1))))
      (inst2 w (var 0) (sndT (sndT (fstT (var 1)))))
      (fstT (inst2 dH (var 0) (sndT (sndT (var 1)))))
      (sndT (inst2 dH (var 0) (sndT (sndT (var 1)))))
      (diagBlock (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (compSum w (var 0) (sndT (sndT (fstT (var 1)))))
        (inst2 w (var 0) (sndT (sndT (fstT (var 1)))))
        (monus (sndT (fstT (fstT (var 1)))) (compSum w (var 0) (sndT (sndT (fstT (var 1)))) + inst2 w (var 0) (sndT (sndT (fstT (var 1))))))
        (fstT (sndT (var 1))))
    simp only [subst_fstT, subst_sndT, subst_inst2, subst_compSum_local, PTm.subst_monus, PTm.subst_add,
      subst_diagBlock, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    exact hs
  rw [hev]
  have hp' : Γ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p := by ipra_eval [z, stdDiagProdData]
  have hN' : Γ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N := by ipra_eval [z, stdDiagProdData]
  have hx' : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ x := by ipra_eval [z, stdDiagProdData]
  have hB' : Γ ⊢[PRAAx] fstT (sndT z) ≐ B := by ipra_eval [z, stdDiagProdData]
  have hzD' : Γ ⊢[PRAAx] sndT (sndT z) ≐ zD := by ipra_eval [z, stdDiagProdData]
  have hwi' : Γ ⊢[PRAAx] inst2 w i (sndT (sndT (fstT z))) ≐ inst2 w i x := by ipra_rw [hx'] using [subst_inst2]
  have ha' : Γ ⊢[PRAAx] compSum w i (sndT (sndT (fstT z))) ≐ compSum w i x := by ipra_rw [hx'] using [subst_compSum_local]
  have hdHi' : Γ ⊢[PRAAx] inst2 dH i (sndT (sndT z)) ≐ inst2 dH i zD := by ipra_rw [hzD'] using [subst_inst2]
  have hM' : Γ ⊢[PRAAx]
      diagBlock (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
        (compSum w i (sndT (sndT (fstT z)))) (inst2 w i (sndT (sndT (fstT z))))
        (monus (sndT (fstT (fstT z))) (compSum w i (sndT (sndT (fstT z))) + inst2 w i (sndT (sndT (fstT z)))))
        (fstT (sndT z)) ≐
      diagBlock p N (compSum w i x) (inst2 w i x) (monus N (compSum w i x + inst2 w i x)) B := by
    have hb' : Γ ⊢[PRAAx]
        monus (sndT (fstT (fstT z))) (compSum w i (sndT (sndT (fstT z))) + inst2 w i (sndT (sndT (fstT z)))) ≐
        monus N (compSum w i x + inst2 w i x) :=
      congrMonus hN' (congrAdd ha' hwi')
    ipra_rw [hb', hp', hN', ha', hwi', hB'] using [subst_diagBlock]
  exact primaryValue_congr hp' hwi' (congrFst hdHi') (congrSnd hdHi') hM'

/-- 7. Flag transport: for any flag `F` of length `r` whose step widths match `w`,
letting `P` be its adapted basis matrix, `F` equals the translate `P · stdFlag w`. -/
theorem flag_mem_iff_transFlag_stdFlag {F w : PTm 2} {p N r zF x j v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hj : Γ ⊢[PRAAx] le j r) (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    let P := sndT (flagBasisIter F p N zF r)
    (Γ ⊢[PRAAx] neg (inst2 F v (pairT j zF) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 (transFlag (stdFlag w)) v (pairT j (transFlagData p N P (stdFlagData p N x))) ≐ zero)) := by
  intro P
  have h2 := hp.andE₁
  have h1 := le_trans one_le_two h2
  have hspec := flagBasis_spec hp hF
  have hbc : Γ ⊢[PRAAx] basisChange p N P (frameInverse p N N P) := hspec.andE₂.andE₁
  have hjs := Prf.allE j hspec.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
    subst_fstT, subst_sndT, subst_subspaceDim, subst_size, subst_frameTest, subst_colsInSubspace,
    subst_spansSubspace, subst_pairT, subst_rem_local, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hjs
  have hj_sp := hjs.impE hj
  let d := fstT (flagBasisIter F p N zF j)
  let B := sndT (flagBasisIter F p N zF j)
  have hd_eq : Γ ⊢[PRAAx] d ≐ compSum w j x :=
    (compSum_flagStepWidth_eq_iter hp hF hj).eqSymm.eqTrans (compSum_flagStepWidth_eq_compSum hmatch_w hj)
  have hd_leN : Γ ⊢[PRAAx] le d N :=
    le_congr hd_eq.eqSymm hsum (compSum_mono_le w hj)
  have hsp : Γ ⊢[PRAAx] N ≐ d + monus N d := eq_add_of_le hd_leN
  have hparts := horizontal_parts h1 hsp hbc.andE₁
  have hP_eq : Γ ⊢[PRAAx] P ≐ horizontal p N d B (quo P (size p N d)) :=
    hparts.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p N d hj_sp.andE₂.andE₂.andE₂.andE₂.andE₂ (.eqRefl _))
  have hc_iff := coord_lower_zero_iff h2 hsp hj_sp.andE₂.andE₁ hj_sp.andE₂.andE₂.andE₁
    hj_sp.andE₂.andE₂.andE₂.andE₂.andE₁ hP_eq hbc hv
  have hl_iff := lowerPart_eq_zero_iff_entries h1 hd_leN (mul_lt N N one (frameInverse p N N P) v h1)
  have hstd_iff :
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
        le (Syn.shift d) (var 0) ⟶
        entry (Syn.shift p) (Syn.shift N) (Syn.shift (mul p N N one (frameInverse p N N P) v)) (var 0) zero ≐ zero)) ↔
      (Γ ⊢[PRAAx] neg (inst2 (stdFlag w) (mul p N N one (frameInverse p N N P) v) (pairT j (stdFlagData p N x)) ≐ zero)) := by
    refine Iff.trans ?_ (stdFlag_mem_iff w p N x j (mul p N N one (frameInverse p N N P) v)).symm
    constructor
    · intro h
      ipra_enter [hr, hle] with [h, hd_eq] using [subst_lt, subst_le, subst_entry, PTm.subst_zero, subst_compSum_local]
      have hq := Prf.allE (var 0) h
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, subst_mul, subst_frameInverse, subst_one_local, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact (hq.impE hr).impE (le_congr (by simpa only [Syn.shift, subst_compSum_local] using hd_eq.eqSymm) (.eqRefl _) hle)
    · intro h
      ipra_enter [hr, hle] with [h, hd_eq] using [subst_lt, subst_le, subst_entry, PTm.subst_zero, subst_compSum_local]
      have hq := Prf.allE (var 0) h
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, subst_mul, subst_frameInverse, subst_one_local, PTm.subst_zero,
        subst_compSum_local, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact (hq.impE hr).impE (le_congr (by simpa only [Syn.shift, subst_compSum_local] using hd_eq) (.eqRefl _) hle)
  exact hc_iff.trans (hl_iff.trans (hstd_iff.trans transFlag_mem_iff.symm))

private theorem diagBlock_congr {p₁ p₂ N₁ N₂ a₁ a₂ w₁ w₂ b₁ b₂ M₁ M₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (ha : Γ ⊢[PRAAx] a₁ ≐ a₂)
    (hw : Γ ⊢[PRAAx] w₁ ≐ w₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] diagBlock p₁ N₁ a₁ w₁ b₁ M₁ ≐ diagBlock p₂ N₂ a₂ w₂ b₂ M₂ := by
  ipra_rw [hp, hN, ha, hw, hb, hM] using [subst_diagBlock]

private theorem diagBlock_conj_primary_eq {w : PTm 2} {p N r x Q Qinv B d H i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hi : Γ ⊢[PRAAx] lt i r) (hv : Γ ⊢[PRAAx] valid p d H)
    (hQ_bc : Γ ⊢[PRAAx] basisChange p N Q Qinv)
    (hB_lt : Γ ⊢[PRAAx] lt B (size p N N))
    (hQ_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Q)
    (hQi_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Qinv)
    (hB_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero B) :
    let a := compSum w i x
    let wi := inst2 w i x
    let b := monus N (a + wi)
    Γ ⊢[PRAAx] ZT.eq
      (primaryValue p wi d H (diagBlock p N a wi b (conjugate p N Qinv Q B)))
      (primaryValue p wi d H (diagBlock p N a wi b B)) := by
  intro a wi b
  have h2 := hp.andE₁
  have h1 := le_trans one_le_two h2
  have hQB_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero (mul p N N N Qinv B) :=
    mbu_mul_mbu h1 hsum hQ_bc.andE₂.andE₁ hB_lt hQi_mbu hB_mbu
  have hS_leN : Γ ⊢[PRAAx] le (a + wi) N :=
    le_congr (compSum_succ w i x) hsum (compSum_mono_le w hi)
  have hn : Γ ⊢[PRAAx] N ≐ a + (wi + b) :=
    (eq_add_of_le hS_leN).eqTrans (add_assoc a wi b)
  have hmul1 := diagBlock_mul_of_blockUpper h1 hn (mul_lt N N N Qinv B h1) hQ_bc.andE₁
    (mbu_low_left_zero hsum hi hQB_mbu) (mbu_low_right_zero hsum hi hQ_mbu)
  have hmul2 := diagBlock_mul_of_blockUpper h1 hn hQ_bc.andE₂.andE₁ hB_lt
    (mbu_low_left_zero hsum hi hQi_mbu) (mbu_low_right_zero hsum hi hB_mbu)
  have hconj_eq : Γ ⊢[PRAAx] diagBlock p N a wi b (conjugate p N Qinv Q B) ≐
      conjugate p wi (diagBlock p N a wi b Qinv) (diagBlock p N a wi b Q) (diagBlock p N a wi b B) := by
    unfold conjugate
    exact hmul1.eqTrans (mul_eq p wi wi wi hmul2 (.eqRefl _))
  have hbc_d : Γ ⊢[PRAAx] basisChange p wi (diagBlock p N a wi b Q) (diagBlock p N a wi b Qinv) := by
    have hmul_rev := diagBlock_mul_of_blockUpper h1 hn hQ_bc.andE₂.andE₁ hQ_bc.andE₁
      (mbu_low_left_zero hsum hi hQi_mbu) (mbu_low_right_zero hsum hi hQ_mbu)
    have hmul_unit : Γ ⊢[PRAAx] mul p wi wi wi (diagBlock p N a wi b Qinv) (diagBlock p N a wi b Q) ≐ unit p wi :=
      hmul_rev.eqSymm.eqTrans
        ((diagBlock_congr (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl wi) (.eqRefl b) hQ_bc.andE₂.andE₂).eqTrans
          (diagBlock_unit h2 hn))
    exact .andI (diagBlock_lt p N a wi b Q h1) (.andI (diagBlock_lt p N a wi b Qinv h1) hmul_unit)
  exact zt_eq_trans (primaryValue_congr (.eqRefl p) (.eqRefl wi) (.eqRefl d) (.eqRefl H) hconj_eq)
    (primary_conjugate_eq hv hbc_d).andE₁

private theorem stdFlag_step_eq_stdDiag {w dH : PTm 2} {p N r x Q Qinv B zD i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hi : Γ ⊢[PRAAx] lt i r)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dH i zD)) (sndT (inst2 dH i zD)))
    (hQ_eq : Γ ⊢[PRAAx] sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r) ≐ Q)
    (hQi_eq : Γ ⊢[PRAAx] frameInverse p N N (sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r)) ≐ Qinv)
    (hQ_bc : Γ ⊢[PRAAx] basisChange p N Q Qinv)
    (hB_lt : Γ ⊢[PRAAx] lt B (size p N N))
    (hQ_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Q)
    (hQi_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Qinv)
    (hB_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero B) :
    Γ ⊢[PRAAx] ZT.eq
      ((flagStepPrimaryZB (stdFlag w) dH).val i (flagPrimaryProdData p N r (stdFlagData p N x) B zD))
      ((stdDiagStepPrimaryZB w dH).val i (stdDiagProdData p N r x B zD)) := by
  let a := compSum w i x; let wi := inst2 w i x; let b := monus N (a + wi)
  have ha_eq : Γ ⊢[PRAAx] compSum (flagStepWidth (stdFlag w)) i (flagData p N (stdFlagData p N x)) ≐ a :=
    compSum_flagStepWidth_eq_compSum (by
      ipra_enter [ht] with [hp, hsum] using [subst_lt, subst_flagStepWidthVal, subst_inst2, subst_stdFlagData, subst_compSum_local]
      exact stdFlag_stepWidth_eq hp hsum ht) (le_of_lt hi)
  have hwi_eq : Γ ⊢[PRAAx] flagStepWidthVal (stdFlag w) p N (stdFlagData p N x) i ≐ wi :=
    stdFlag_stepWidth_eq hp hsum hi
  have hconj_eq : Γ ⊢[PRAAx]
      conjugate p N (frameInverse p N N (sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r)))
        (sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r)) B ≐
      conjugate p N Qinv Q B := by
    unfold conjugate
    exact mul_eq p N N N (mul_eq p N N N hQi_eq (.eqRefl B)) hQ_eq
  have hfd_eq : Γ ⊢[PRAAx] flagDiagBlock (stdFlag w) p N r (stdFlagData p N x) i B ≐
      diagBlock p N a wi b (conjugate p N Qinv Q B) :=
    diagBlock_congr (.eqRefl p) (.eqRefl N) ha_eq hwi_eq
      (congrMonus (.eqRefl N) (congrAdd ha_eq hwi_eq)) hconj_eq
  have hcanc := diagBlock_conj_primary_eq hp hsum hi hv hQ_bc hB_lt hQ_mbu hQi_mbu hB_mbu
  have hL := flagStepPrimaryZB_val (Γ := Γ) (stdFlag w) dH p N r (stdFlagData p N x) B zD i
  have hM := primaryValue_congr (Γ := Γ) (.eqRefl p) hwi_eq
    (.eqRefl (fstT (inst2 dH i zD))) (.eqRefl (sndT (inst2 dH i zD))) hfd_eq
  have hR := stdDiagStepPrimaryZB_val (Γ := Γ) w dH p N r x B zD i
  apply ZT.derive
  rw [ZT.toZ_eq hL, ZT.toZ_eq hM, ZT.toZ_eq hcanc, ← ZT.toZ_eq hR]

theorem stdFlag_flagPrimaryProd_eq_diagBlock {w dH : PTm 2} {p N r x B zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hB_lt : Γ ⊢[PRAAx] lt B (size p N N))
    (hB_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero B)
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))))) :
    Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) B zD)
      (zprod (stdDiagStepPrimaryZB w dH) r (stdDiagProdData p N r x B zD)) := by
  have hF := stdFlag_isFlag (w := w) hp hsum
  let Q := sndT (flagBasisIter (stdFlag w) p N (stdFlagData p N x) r)
  let Qinv := frameInverse p N N Q
  have hQ_bc : Γ ⊢[PRAAx] basisChange p N Q Qinv := (flagBasis_spec hp hF).andE₂.andE₁
  have hQ_gl : Γ ⊢[PRAAx] isGL p N Q :=
    .andI hQ_bc.andE₁ (frameTest_of hQ_bc.andE₂.andE₁ hQ_bc.andE₂.andE₂)
  have hQ_gl' : Γ ⊢[PRAAx] isGL p (compSum w r x) Q := by
    unfold isGL at hQ_gl ⊢
    ipra_rw [hsum] using [subst_lt, subst_size, subst_frameTest]
    exact hQ_gl
  have hQ_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Q :=
    flagBasis_stdFlag_isMBU hp hsum
  have hQi_mbu_C := maskedBlockUpper_inv w (one : PTm 2) hp (isTransitiveMask_one r) hQ_gl' hQ_mbu
  have hQi_mbu : Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero Qinv := by
    unfold Qinv
    ipra_rw [hsum] at hQi_mbu_C using [subst_frameInverse]
    exact hQi_mbu_C
  unfold flagPrimaryProd
  refine zprod_congr_upto (flagStepPrimaryZB (stdFlag w) dH) (stdDiagStepPrimaryZB w dH) r _ _ ?_
  ipra_enter [hi] with [hp, hsum, hQ_bc, hQ_mbu, hQi_mbu, hB_lt, hB_mbu, hv_all]
    using [ZT.subst_eq, ZB.subst_val, subst_lt, subst_size, subst_isMaskedBlockUpper, subst_basisChange,
           subst_flagPrimaryProdData, subst_stdDiagProdData, subst_stdFlagData, subst_compSum_local,
           subst_flagBasisIter, subst_sndT, subst_frameInverse, subst_valid, subst_inst2, subst_fstT, subst_up_shift_raw]
  have hvi := Prf.allE (var 0) hv_all
  simp only [Fm.subst_imp, subst_lt, subst_valid, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hvi
  exact stdFlag_step_eq_stdDiag hp hsum hi (hvi.impE hi)
    (by simp only [Q, subst_sndT, subst_flagBasisIter, subst_stdFlagData]; exact .eqRefl _)
    (by simp only [Q, Qinv, subst_sndT, subst_flagBasisIter, subst_stdFlagData, subst_frameInverse]; exact .eqRefl _)
    hQ_bc hB_lt hQ_mbu hQi_mbu hB_mbu

private theorem frameTest_mulRight_eq {p N H P : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hH : Γ ⊢[PRAAx] lt H (size p N N)) (hP : Γ ⊢[PRAAx] isGL p N P) :
    Γ ⊢[PRAAx] frameTest p N N (mul p N N N H P) ≐ frameTest p N N H := by
  have h1 := le_trans one_le_two hp
  have hbcP := isGL_basisChange hp hP
  let L := frameInverse p N N P
  let HP := mul p N N N H P
  refine .orE (frameTest_cases p N N H) ?_ ?_
  · refine (Prf.eqTrans ?_ Prf.hyp0.eqSymm)
    refine .orE (frameTest_cases p N N HP) Prf.hyp0 ?_
    exact eq_one_zero_bot _
      ((frameTest_congr_mat
        ((mat_mul_assoc N N N N H P L h1.wk.wk).eqTrans
          ((mul_eq p N N N (.eqRefl H) (basisChange_reverse hp.wk.wk hbcP.wk.wk)).eqTrans
            (mul_unit hp.wk.wk hH.wk.wk)))).eqSymm.eqTrans
        (isGL_mul hp.wk.wk (.andI (mul_lt N N N H P h1.wk.wk) Prf.hyp0)
          (isGL_of_left_inv hbcP.wk.wk.andE₂.andE₁ hbcP.wk.wk.andE₁ (basisChange_reverse hp.wk.wk hbcP.wk.wk))).andE₂)
      Prf.hyp1
  · exact (isGL_mul hp.wk (.andI hH.wk Prf.hyp0) hP.wk).andE₂.eqTrans Prf.hyp0.eqSymm

private theorem preservesFlag_iff_transFlag_stdFlag {F w : PTm 2} {p N r zF x B_F : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (_hBF_lt : Γ ⊢[PRAAx] lt B_F (size p N N)) :
    let P := sndT (flagBasisIter F p N zF r)
    (Γ ⊢[PRAAx] preservesFlag F p N r B_F zF) ↔
    (Γ ⊢[PRAAx] preservesFlag (transFlag (stdFlag w)) p N r B_F (transFlagData p N P (stdFlagData p N x))) := by
  intro P
  have h1 := le_trans one_le_two hp.andE₁
  dsimp only [P]
  constructor <;> intro hpr
  · unfold preservesFlag
    ipra_enter [hj] with [hp, hF, hsum, hmatch_w, hpr, h1]
      using [subst_le, subst_preservesSubspace, subst_pairT, subst_transFlagData, subst_stdFlagData,
             subst_compSum_local, subst_flagStepWidthVal, subst_inst2, subst_up_shift_raw]
    unfold preservesSubspace
    ipra_enter [hv, hm] with [hp, hF, hsum, hmatch_w, hpr, h1, hj]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_pairT, subst_transFlagData,
             subst_stdFlagData, subst_compSum_local, subst_flagStepWidthVal, subst_up_shift_raw]
    have hmF := (flag_mem_iff_transFlag_stdFlag hp hF hsum hmatch_w hj hv).mpr hm
    exact (flag_mem_iff_transFlag_stdFlag hp hF hsum hmatch_w hj (mul_lt _ _ _ _ _ h1)).mp
      (preservesSubspace_at (preservesFlag_at hpr hj) hv hmF)
  · unfold preservesFlag
    ipra_enter [hj] with [hp, hF, hsum, hmatch_w, hpr, h1]
      using [subst_le, subst_preservesSubspace, subst_pairT, subst_transFlagData, subst_stdFlagData,
             subst_compSum_local, subst_flagStepWidthVal, subst_inst2, subst_up_shift_raw]
    unfold preservesSubspace
    ipra_enter [hv, hm] with [hp, hF, hsum, hmatch_w, hpr, h1, hj]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_pairT, subst_transFlagData,
             subst_stdFlagData, subst_compSum_local, subst_flagStepWidthVal, subst_up_shift_raw]
    have hmT := (flag_mem_iff_transFlag_stdFlag hp hF hsum hmatch_w hj hv).mp hm
    exact (flag_mem_iff_transFlag_stdFlag hp hF hsum hmatch_w hj (mul_lt _ _ _ _ _ h1)).mpr
      (preservesSubspace_at (preservesFlag_at hpr hj) hv hmT)

private theorem flagStab_eq_stdFlag_conj {F w : PTm 2} {p N r zF x A H : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hH : Γ ⊢[PRAAx] isGL p N H) :
    let P := sndT (flagBasisIter F p N zF r)
    let HP := mul p N N N H P
    let B_F := conjugate p N (frameInverse p N N H) H A
    let B_S := conjugate p N (frameInverse p N N HP) HP A
    Γ ⊢[PRAAx]
      inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐
      inst2 (flagStabInd (stdFlag w)) B_S (flagStabData p N r (stdFlagData p N x)) := by
  intro P HP B_F B_S
  have h2 := hp.andE₁
  have h1 := le_trans one_le_two h2
  have hS := stdFlag_isFlag (w := w) hp hsum
  let L := frameInverse p N N P
  have hbcP : Γ ⊢[PRAAx] basisChange p N P L := (flagBasis_spec hp hF).andE₂.andE₁
  have hP_gl : Γ ⊢[PRAAx] isGL p N P :=
    .andI hbcP.andE₁ (frameTest_of hbcP.andE₂.andE₁ hbcP.andE₂.andE₂)
  have hinv_HP := frameInverse_mul h2 hH hP_gl
  have hBS_eq : Γ ⊢[PRAAx] B_S ≐ conjugate p N L P B_F := by
    unfold B_S B_F conjugate
    have ha1 := mul_eq p N N N (mul_eq p N N N hinv_HP (.eqRefl A)) (.eqRefl HP)
    have ha2 := mat_mul_assoc N N N N L (frameInverse p N N H) A h1
    have ha3 := mat_mul_assoc N N N N L (mul p N N N (frameInverse p N N H) A) H h1
    have ha4 := mat_mul_assoc N N N N (mul p N N N L (mul p N N N (frameInverse p N N H) A)) H P h1
    exact ha1.eqTrans ((mul_eq p N N N ha2 (.eqRefl _)).eqTrans
      (ha4.eqSymm.eqTrans (mul_eq p N N N ha3 (.eqRefl P))))
  have hBF_lt : Γ ⊢[PRAAx] lt B_F (size p N N) := mul_lt N N N _ _ h1
  have hTF := transFlag_isFlag hp hS hP_gl
  have hF_tr : Γ ⊢[PRAAx]
      inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐
      inst2 (flagStabInd (transFlag (stdFlag w))) B_F (flagStabData p N r (transFlagData p N P (stdFlagData p N x))) := by
    refine .orE (flagStabInd_cases F p N r zF B_F) ?_ ?_
    · refine .orE (flagStabInd_cases (transFlag (stdFlag w)) p N r (transFlagData p N P (stdFlagData p N x)) B_F)
        (Prf.hyp1.eqTrans Prf.hyp0.eqSymm) ?_
      let Δ01 := (inst2 (flagStabInd (transFlag (stdFlag w))) B_F (flagStabData p N r (transFlagData p N P (stdFlagData p N x))) ≐ one) ::
        (inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐ zero) :: Γ
      have hgl_pres : Δ01 ⊢[PRAAx] isGL p N B_F ⋏ preservesFlag (transFlag (stdFlag w)) p N r B_F (transFlagData p N P (stdFlagData p N x)) :=
        (flagStabInd_eq_one_iff (Γ := Δ01) hp.wk.wk hTF.wk.wk hBF_lt.wk.wk).mp Prf.hyp0
      have hf1 : Δ01 ⊢[PRAAx] inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐ one :=
        (flagStabInd_eq_one_iff (Γ := Δ01) hp.wk.wk hF.wk.wk hBF_lt.wk.wk).mpr
          (.andI hgl_pres.andE₁ ((preservesFlag_iff_transFlag_stdFlag hp.wk.wk hF.wk.wk hsum.wk.wk hmatch_w.wk.wk hBF_lt.wk.wk).mpr hgl_pres.andE₂))
      exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hf1.eqSymm.eqTrans Prf.hyp1))
    · let Δ1 := (inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐ one) :: Γ
      have hgl_pres : Δ1 ⊢[PRAAx] isGL p N B_F ⋏ preservesFlag F p N r B_F zF :=
        (flagStabInd_eq_one_iff (Γ := Δ1) hp.wk hF.wk hBF_lt.wk).mp Prf.hyp0
      have ht1 : Δ1 ⊢[PRAAx] inst2 (flagStabInd (transFlag (stdFlag w))) B_F (flagStabData p N r (transFlagData p N P (stdFlagData p N x))) ≐ one :=
        (flagStabInd_eq_one_iff (Γ := Δ1) hp.wk hTF.wk hBF_lt.wk).mpr
          (.andI hgl_pres.andE₁ ((preservesFlag_iff_transFlag_stdFlag hp.wk hF.wk hsum.wk hmatch_w.wk hBF_lt.wk).mp hgl_pres.andE₂))
      exact Prf.hyp0.eqTrans ht1.eqSymm
  exact hF_tr.eqTrans ((transFlag_flagStab_eq hp hS hP_gl hBF_lt).eqTrans
    (congrInst2 (flagStabInd (stdFlag w)) hBS_eq.eqSymm (.eqRefl _)))

private theorem flagPrimaryProd_eq_stdDiag {F w dH : PTm 2} {p N r zF x B_F B_S zD : PTm n}
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hBS_eq : Γ ⊢[PRAAx] B_S ≐ conjugate p N (frameInverse p N N (sndT (flagBasisIter F p N zF r)))
      (sndT (flagBasisIter F p N zF r)) B_F) :
    Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd F dH p N r zF B_F zD)
      (zprod (stdDiagStepPrimaryZB w dH) r (stdDiagProdData p N r x B_S zD)) := by
  unfold flagPrimaryProd
  refine zprod_congr_upto (flagStepPrimaryZB F dH) (stdDiagStepPrimaryZB w dH) r _ _ ?_
  ipra_enter [hi] with [hmatch_w, hBS_eq]
    using [ZT.subst_eq, ZB.subst_val, subst_lt, subst_flagPrimaryProdData, subst_stdDiagProdData,
           subst_conjugate, subst_frameInverse, subst_flagBasisIter, subst_sndT,
           subst_flagStepWidthVal, subst_inst2, subst_compSum_local, subst_up_shift_raw]
  let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let zF1 := Syn.shift zF
  let x1 := Syn.shift x; let BF1 := Syn.shift B_F; let BS1 := Syn.shift B_S; let zD1 := Syn.shift zD
  let i : PTm (n + 1) := var 0
  let Δ1 := lt i r1 :: Γ.map Fm.shift
  have ha_eq := compSum_flagStepWidth_eq_compSum hmatch_w (le_of_lt hi)
  have hwi_eq : Δ1 ⊢[PRAAx] flagStepWidthVal F p1 N1 zF1 i ≐ inst2 w i x1 := by
    have hq := Prf.allE i hmatch_w
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_flagStepWidthVal, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq
    exact hq.impE hi
  have hfd_eq : Δ1 ⊢[PRAAx] flagDiagBlock F p1 N1 r1 zF1 i BF1 ≐
      diagBlock p1 N1 (compSum w i x1) (inst2 w i x1) (monus N1 (compSum w i x1 + inst2 w i x1)) BS1 :=
    diagBlock_congr (.eqRefl p1) (.eqRefl N1) ha_eq hwi_eq
      (congrMonus (.eqRefl N1) (congrAdd ha_eq hwi_eq)) hBS_eq.eqSymm
  exact zt_eq_trans (flagStepPrimaryZB_val F dH p1 N1 r1 zF1 BF1 zD1 i)
    (zt_eq_trans (primaryValue_congr (.eqRefl p1) hwi_eq (.eqRefl _) (.eqRefl _) hfd_eq)
      (zt_eq_symm (stdDiagStepPrimaryZB_val w dH p1 N1 r1 x1 BS1 zD1 i)))

private theorem inducedFlagTerm_mulRight_eq {F w dH : PTm 2} {p N r zF x zD A H : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))))
    (hH : Γ ⊢[PRAAx] lt H (size p N N)) :
    let P := sndT (flagBasisIter F p N zF r)
    let L := frameInverse p N N P
    Γ ⊢[PRAAx] ZT.eq
      ((inducedFlagTermZB F dH).val H (pairT A (inducedFlagData p N r zF zD)))
      ((inducedFlagTermZB (stdFlag w) dH).val (inst2 mulRightBody H (mulRightData p N P L))
        (pairT A (inducedFlagData p N r (stdFlagData p N x) zD))) := by
  intro P L
  have h2 := hp.andE₁
  have h1 := le_trans one_le_two h2
  have hS := stdFlag_isFlag (w := w) hp hsum
  have hbcP : Γ ⊢[PRAAx] basisChange p N P L := (flagBasis_spec hp hF).andE₂.andE₁
  have hP_gl : Γ ⊢[PRAAx] isGL p N P :=
    .andI hbcP.andE₁ (frameTest_of hbcP.andE₂.andE₁ hbcP.andE₂.andE₂)
  let HP := mul p N N N H P
  have hHP_eq : Γ ⊢[PRAAx] inst2 mulRightBody H (mulRightData p N P L) ≐ HP :=
    mulRightBody_at p N P L H
  have hft_eq : Γ ⊢[PRAAx] frameTest p N N HP ≐ frameTest p N N H :=
    frameTest_mulRight_eq h2 hH hP_gl
  have htvL := inducedFlagTermZB_val (Γ := Γ) F dH p N r zF zD A H
  have htvR := inducedFlagTermZB_val (Γ := Γ) (stdFlag w) dH p N r (stdFlagData p N x) zD A
    (inst2 mulRightBody H (mulRightData p N P L))
  refine .orE (frameTest_cases p N N H) ?_ ?_
  · let Δ0 := (frameTest p N N H ≐ zero) :: Γ
    have h0L := zt_eq_trans (htvL.wk (ψ := frameTest p N N H ≐ zero)) (zt_eq_trans
      (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left (Prf.hyp0 (Γ := Γ)))) zt_eq_refl)
      (zt_eq_zero_mul_left _))
    have hft_i0 : Δ0 ⊢[PRAAx] frameTest p N N (inst2 mulRightBody H (mulRightData p N P L)) ≐ zero :=
      (frameTest_congr_mat hHP_eq.wk).eqTrans (hft_eq.wk.eqTrans Prf.hyp0)
    have h0R := zt_eq_trans (htvR.wk (ψ := frameTest p N N H ≐ zero)) (zt_eq_trans
      (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left hft_i0)) zt_eq_refl)
      (zt_eq_zero_mul_left _))
    exact zt_eq_trans h0L (zt_eq_symm h0R)
  · let Δ1 := (frameTest p N N H ≐ one) :: Γ
    have hHgl : Δ1 ⊢[PRAAx] isGL p N H := .andI hH.wk Prf.hyp0
    let B_F := conjugate p N (frameInverse p N N H) H A
    let B_S := conjugate p N (frameInverse p N N HP) HP A
    have hinv_HP := frameInverse_mul h2.wk hHgl hP_gl.wk
    have hBS_eq : Δ1 ⊢[PRAAx] B_S ≐ conjugate p N L P B_F := by
      unfold B_S B_F conjugate
      have h1' : Δ1 ⊢[PRAAx] le one p := h1.wk
      have ha1 := mul_eq p N N N (mul_eq p N N N hinv_HP (.eqRefl A)) (.eqRefl HP)
      have ha2 := mat_mul_assoc N N N N L (frameInverse p N N H) A h1'
      have ha3 := mat_mul_assoc N N N N L (mul p N N N (frameInverse p N N H) A) H h1'
      have ha4 := mat_mul_assoc N N N N (mul p N N N L (mul p N N N (frameInverse p N N H) A)) H P h1'
      exact ha1.eqTrans ((mul_eq p N N N ha2 (.eqRefl _)).eqTrans
        (ha4.eqSymm.eqTrans (mul_eq p N N N ha3 (.eqRefl P))))
    have hstab_eq := flagStab_eq_stdFlag_conj hp.wk hF.wk hsum.wk hmatch_w.wk hHgl (A := A)
    have htvR' : Δ1 ⊢[PRAAx] ZT.eq
        ((inducedFlagTermZB (stdFlag w) dH).val (inst2 mulRightBody H (mulRightData p N P L))
          (pairT A (inducedFlagData p N r (stdFlagData p N x) zD)))
        (ZT.ofNat (frameTest p N N HP * inst2 (flagStabInd (stdFlag w)) B_S (flagStabData p N r (stdFlagData p N x))) *
          flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) B_S zD) := by
      apply ZT.derive
      rw [ZT.toZ_eq (htvR.wk (ψ := frameTest p N N H ≐ one)), ZT.toZ_mul, ZT.toZ_ofNat]
      have hHP_eq1 : Δ1 ⊢[PRAAx] inst2 mulRightBody H (mulRightData p N P L) ≐ HP := hHP_eq.wk
      have ep := frameTest_congr_mat (p := p) (N := N) hHP_eq1
      have ec := conjSelf_congr_mat (p := p) (N := N) (A := A) hHP_eq1
      rw [natEq (congrMul ep (congrInst2 (flagStabInd (stdFlag w)) ec (.eqRefl _))),
          ZT.toZ_eq (congr_flagPrimaryProd (F := stdFlag w) (dH := dH) (p := p) (N := N) (r := r)
            (zF := stdFlagData p N x) (zD := zD) ec), ZT.toZ_mul, ZT.toZ_ofNat]
    have hBS_lt : Δ1 ⊢[PRAAx] lt B_S (size p N N) := mul_lt N N N _ _ h1.wk
    refine .orE (flagStabInd_cases F p N r zF B_F) ?_ ?_
    · let ψ0 := inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐ zero
      let Δ10 := ψ0 :: Δ1
      have hsR0 : Δ10 ⊢[PRAAx] inst2 (flagStabInd (stdFlag w)) B_S (flagStabData p N r (stdFlagData p N x)) ≐ zero :=
        (hstab_eq.wk (ψ := ψ0)).eqSymm.eqTrans Prf.hyp0
      have h0L := zt_eq_trans ((htvL.wk (ψ := frameTest p N N H ≐ one)).wk (ψ := ψ0)) (zt_eq_trans
        (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_right (Prf.hyp0 (Γ := Δ1)))) zt_eq_refl) (zt_eq_zero_mul_left _))
      have h0R := zt_eq_trans (htvR'.wk (ψ := ψ0)) (zt_eq_trans
        (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_right hsR0)) zt_eq_refl) (zt_eq_zero_mul_left _))
      exact zt_eq_trans h0L (zt_eq_symm h0R)
    · let ψ1 := inst2 (flagStabInd F) B_F (flagStabData p N r zF) ≐ one
      let Δ11 := ψ1 :: Δ1
      have hsR1 : Δ11 ⊢[PRAAx] inst2 (flagStabInd (stdFlag w)) B_S (flagStabData p N r (stdFlagData p N x)) ≐ one :=
        (hstab_eq.wk (ψ := ψ1)).eqSymm.eqTrans Prf.hyp0
      have hBS_mbu := (stdFlag_preserves_iff_mbu (Γ := Δ11) hp.wk.wk hsum.wk.wk hBS_lt.wk).mp
        ((flagStabInd_eq_one_iff (Γ := Δ11) hp.wk.wk hS.wk.wk hBS_lt.wk).mp hsR1).andE₂
      have hfpS := stdFlag_flagPrimaryProd_eq_diagBlock (Γ := Δ11) hp.wk.wk hsum.wk.wk hBS_lt.wk hBS_mbu hv_all.wk.wk
      have hfpF := flagPrimaryProd_eq_stdDiag (Γ := Δ11) (dH := dH) (zD := zD) hmatch_w.wk.wk (hBS_eq.wk (ψ := ψ1))
      exact zt_eq_trans ((htvL.wk (ψ := frameTest p N N H ≐ one)).wk (ψ := ψ1))
        (zt_eq_trans (zt_mul_congr (zt_ofNat_congr (congrMul (hft_eq.wk (ψ := frameTest p N N H ≐ one)).wk.eqSymm (hstab_eq.wk (ψ := ψ1))))
          (zt_eq_trans hfpF (zt_eq_symm hfpS))) (zt_eq_symm (htvR'.wk (ψ := ψ1))))

/-- 9. Unconditional flag-choice independence: for any flag `F` of length `r` whose step widths
match `w`, `inducedFlagPrimary F dH` equals `inducedFlagPrimary (stdFlag w) dH` pointwise on
all matrices `A < size p N N`. -/
theorem inducedFlagPrimary_eq_stdFlag {F w dH : PTm 2} {p N r zF x zD A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        inst2 w (var 0) (Syn.shift x)))
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))))) :
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary F dH p N r zF zD A)
      (inducedFlagPrimary (stdFlag w) dH p N r (stdFlagData p N x) zD A) := by
  have hbcP : Γ ⊢[PRAAx] basisChange p N (sndT (flagBasisIter F p N zF r))
      (frameInverse p N N (sndT (flagBasisIter F p N zF r))) :=
    (flagBasis_spec hp hF).andE₂.andE₁
  have hL := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD A
  have hR := inducedFlagPrimary_eq_sum (Γ := Γ) (stdFlag w) dH p N r (stdFlagData p N x) zD A
  have hreidx : Γ ⊢[PRAAx] ZT.eq
      ((inducedFlagTermZB F dH).sum (size p N N) (pairT A (inducedFlagData p N r zF zD)))
      ((inducedFlagTermZB (stdFlag w) dH).sum (size p N N) (pairT A (inducedFlagData p N r (stdFlagData p N x) zD))) := by
    refine signed_sum (embeds_of_permutes (mulRight_permutes hp.andE₁ hbcP)) ?_
    ipra_enter [hH] with [hp, hF, hsum, hmatch_w, hv_all]
      using [subst_lt, subst_size, subst_inst2, subst_mulRightData, subst_pairT,
             subst_inducedFlagData, subst_stdFlagData, subst_compSum_local, subst_flagBasisIter,
             subst_sndT, subst_frameInverse, subst_flagStepWidthVal, subst_valid, subst_fstT,
             subst_up_shift_raw, ZT.subst_eq, ZB.subst_val]
    exact inducedFlagTerm_mulRight_eq hp hF hsum hmatch_w hv_all hH
  exact zt_eq_trans hL (zt_eq_trans hreidx (zt_eq_symm hR))

/-! ## Section 3 — Identity evaluation & parabolic factorization -/

private theorem primarySupport_congr {p₁ p₂ N₁ N₂ t₁ t₂ d₁ d₂ H₁ H₂ T₁ T₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (ht : Γ ⊢[PRAAx] t₁ ≐ t₂)
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hH : Γ ⊢[PRAAx] H₁ ≐ H₂) (hT : Γ ⊢[PRAAx] T₁ ≐ T₂) :
    Γ ⊢[PRAAx] primarySupport p₁ N₁ t₁ d₁ H₁ T₁ ≐ primarySupport p₂ N₂ t₂ d₂ H₂ T₂ := by
  ipra_congr (primarySupport (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp, hN, ht, hd, hH, hT] using [subst_primarySupport]

private theorem unit_isMBU {w : PTm 2} {p N r x : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w (one : PTm 2) p r x zero (unit p N) := by
  unfold isMaskedBlockUpper
  ipra_enter [hi] with [hp, hsum]
    using [subst_lt, subst_le, subst_entry, subst_unit, subst_compSum_local, subst_one_local, PTm.subst_zero]
  ipra_enter [hj, hlt] with [hp, hsum, hi]
    using [subst_lt, subst_le, subst_entry, subst_unit, subst_compSum_local, subst_one_local, PTm.subst_zero]
  have hjN := lt_congr (.eqRefl (var 0)) hsum hj
  have hiN := lt_congr (.eqRefl (var 1)) hsum hi
  ipra_rw [hsum] using [subst_entry]
  refine (unit_at hp hiN hjN).eqTrans (.orE (eqb_cases (var 0) (var 1)) Prf.hyp0 ?_)
  refine .orE hlt.wk ?_ ?_
  · refine .botE _ (lt_irrefl _ _ (lt_congr ?_ (.eqRefl _) Prf.hyp0))
    ipra_rw [eq_of_eqb Prf.hyp1] using [subst_blockOf]
  · exact .botE _ (one_ne_zero _ (by
      simpa only [inst2, PTm.subst_succ, PTm.subst_zero] using Prf.hyp0.andE₂))

/-- 10. Primary weight of the linear factor `X − 1` at the identity matrix `I_m`:
`primaryValue p m 1 (p − 1) I_m = alternatingProduct (pw p 1) (pred m)`. -/
theorem primaryValue_at_unit_linear_one {p m : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq
      (primaryValue p m one (monus p one) (unit p m))
      (alternatingProduct (pw p one) (pred m)) := by
  have hpt : Γ ⊢[PRAAx] le one (ap1 primeCode p) :=
    le_congr (.eqRefl one) (test_of_prime hp).eqSymm (le_refl one)
  have hlin : Γ ⊢[PRAAx] valid p one (monus p one) := linear_one hpt
  have hcomp : Γ ⊢[PRAAx] companionMatrix p one (monus p one) ≐ unit p one := companion_one hpt
  have h1m : Γ ⊢[PRAAx] one * m ≐ m := one_mul m
  have hcu : Γ ⊢[PRAAx] copies p one m (companionMatrix p one (monus p one)) ≐ unit p m := by
    have hc : Γ ⊢[PRAAx] copies p one m (companionMatrix p one (monus p one)) ≐ copies p one m (unit p one) := by
      ipra_rw [hcomp] using [subst_copies]
    have hu : Γ ⊢[PRAAx] copies p one m (unit p one) ≐ unit p (one * m) :=
      copies_unit m hp.andE₁ (le_refl one)
    have hmu : Γ ⊢[PRAAx] unit p (one * m) ≐ unit p m := by
      ipra_rw [h1m] using [subst_unit]
    exact hc.eqTrans (hu.eqTrans hmu)
  have hpc := primary_copies m hlin
  have hcg := primaryValue_congr (Γ := Γ) (.eqRefl p) h1m (.eqRefl one) (.eqRefl (monus p one)) hcu
  exact zt_eq_trans (zt_eq_symm hcg) hpc

/-- 11. Every irreducible primary label `(d, H) ≠ (1, p − 1)` vanishes at the identity matrix `I_m`
for any `m ≥ 1`. -/
theorem primaryValue_at_unit_other {p m d H : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] valid p d H) (hm : Γ ⊢[PRAAx] le one m)
    (hne : Γ ⊢[PRAAx] neg ((d ≐ one) ⋏ (H ≐ monus p one))) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p m d H (unit p m)) (ZT.ofNat zero) := by
  have hpt : Γ ⊢[PRAAx] le one (ap1 primeCode p) :=
    le_congr (.eqRefl one) (test_of_prime hp).eqSymm (le_refl one)
  have hlin : Γ ⊢[PRAAx] valid p one (monus p one) := linear_one hpt
  have hcomp : Γ ⊢[PRAAx] companionMatrix p one (monus p one) ≐ unit p one := companion_one hpt
  have h1m : Γ ⊢[PRAAx] one * m ≐ m := one_mul m
  have hcu : Γ ⊢[PRAAx] copies p one m (companionMatrix p one (monus p one)) ≐ unit p m := by
    have hc : Γ ⊢[PRAAx] copies p one m (companionMatrix p one (monus p one)) ≐ copies p one m (unit p one) := by
      ipra_rw [hcomp] using [subst_copies]
    have hu : Γ ⊢[PRAAx] copies p one m (unit p one) ≐ unit p (one * m) :=
      copies_unit m hp.andE₁ (le_refl one)
    have hmu : Γ ⊢[PRAAx] unit p (one * m) ≐ unit p m := by
      ipra_rw [h1m] using [subst_unit]
    exact hc.eqTrans (hu.eqTrans hmu)
  have hsup_lin : Γ ⊢[PRAAx] primarySupport p m m one (monus p one) (unit p m) ≐ one := by
    have hs0 := homSupport_copies m m (companionMatrix p one (monus p one)) hp.andE₁ (le_refl one)
    exact (primarySupport_congr (.eqRefl p) (.eqRefl m) h1m (.eqRefl one) (.eqRefl (monus p one)) hcu).eqSymm.eqTrans hs0
  refine .orE (primarySupport_cases p m m d H (unit p m)) ?_ ?_
  · exact primary_off Prf.hyp0
  · let Δ1 := (primarySupport p m m d H (unit p m) ≐ one) :: Γ
    have h1 : Δ1 ⊢[PRAAx] le one p := le_trans one_le_two (hp.wk.andE₁)
    have hov := primary_overlap (Γ := Δ1) hv.wk hlin.wk hm.wk (le_refl m) (le_refl m) (unit_lt m h1) Prf.hyp0 hsup_lin.wk
    exact .botE _ (hne.wk.impE hov)

/-- 12. Parabolic factorization of `inducedFlagPrimary (stdFlag w)` at the identity matrix `I_N`:
`Φ_{stdFlag w, dH}(I_N) = (|P_w| · [N]_w) · flagPrimaryProd (stdFlag w) dH I_N`. -/
theorem inducedFlagPrimary_stdFlag_at_unit_parabolic {w dH : PTm 2} {p N r x zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) :
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary (stdFlag w) dH p N r (stdFlagData p N x) zD (unit p N))
      (ZT.ofNat (parabolicStabOrder w p r x * qMultinomial w p r x) *
        flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) (unit p N) zD) := by
  have h1 : Γ ⊢[PRAAx] le one p := le_trans one_le_two hp.andE₁
  have hgl_eq : Γ ⊢[PRAAx] glOrder p N ≐ parabolicStabOrder w p r x * qMultinomial w p r x :=
    (glOrder_congr_dim hsum.eqSymm).eqTrans (glOrder_parabolic w r x h1)
  exact zt_eq_trans (inducedFlagPrimary_at_unit hp (stdFlag_isFlag hp hsum))
    (zt_mul_congr (zt_ofNat_congr hgl_eq) zt_eq_refl)

/-- 13. Vanishing of `flagPrimaryProd (stdFlag w)` at the identity matrix `I_N` whenever any
active step `i < r` with `w(i) ≥ 1` carries a primary label `(d, H) ≠ (1, p − 1)`. -/
theorem flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear {w dH : PTm 2} {p N r x zD i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))))
    (hi : Γ ⊢[PRAAx] lt i r) (hwi : Γ ⊢[PRAAx] le one (inst2 w i x))
    (hne : Γ ⊢[PRAAx] neg ((fstT (inst2 dH i zD) ≐ one) ⋏ (sndT (inst2 dH i zD) ≐ monus p one))) :
    Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) (unit p N) zD)
      (ZT.ofNat zero) := by
  have h2 := hp.andE₁
  have h1 := le_trans one_le_two h2
  have hprod := stdFlag_flagPrimaryProd_eq_diagBlock hp hsum (unit_lt N h1) (unit_isMBU h2 hsum) hv_all
  have hvi := Prf.allE i hv_all
  simp only [Fm.subst_imp, subst_lt, subst_valid, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hvi
  let a := compSum w i x; let wi := inst2 w i x; let b := monus N (a + wi)
  have hS_leN : Γ ⊢[PRAAx] le (a + wi) N :=
    le_congr (compSum_succ w i x) hsum (compSum_mono_le w hi)
  have hn : Γ ⊢[PRAAx] N ≐ a + (wi + b) :=
    (eq_add_of_le hS_leN).eqTrans (add_assoc a wi b)
  have hfac_zero : Γ ⊢[PRAAx] ZT.eq
      ((stdDiagStepPrimaryZB w dH).val i (stdDiagProdData p N r x (unit p N) zD))
      (ZT.ofNat zero) :=
    zt_eq_trans (stdDiagStepPrimaryZB_val w dH p N r x (unit p N) zD i)
      (zt_eq_trans (primaryValue_congr (.eqRefl p) (.eqRefl wi)
        (.eqRefl (fstT (inst2 dH i zD))) (.eqRefl (sndT (inst2 dH i zD))) (diagBlock_unit h2 hn))
        (primaryValue_at_unit_other hp (hvi.impE hi) hwi hne))
  exact zt_eq_trans hprod (zprod_zero_of_zero_factor (stdDiagStepPrimaryZB w dH) hi hfac_zero)

/-! ## Section 4 — Pigeonhole, missing-pair orthogonality & full Gram dichotomy -/

private theorem subst_exB_local {k m : ℕ} (τ : Fin k → PTm m) (f : PTm 2) (N x : PTm k) :
    Syn.subst τ (exB f N x) = exB f (Syn.subst τ N) (Syn.subst τ x) := by
  simp only [exB, allB, PTm.subst_monus, subst_one_local, subst_ap2]

private theorem subst_wit_local {k m : ℕ} (τ : Fin k → PTm m) (f : PTm 2) (N x : PTm k) :
    Syn.subst τ (wit f N x) = wit f (Syn.subst τ N) (Syn.subst τ x) := by
  simp only [wit, Search.mu, subst_ap2]

private theorem subst_canonPair_local {k m : ℕ} (τ : Fin k → PTm m) (f : PTm 2) (a b : PTm k) :
    Syn.subst τ (inst2 (canonPair f) a b) = inst2 (canonPair f) (Syn.subst τ a) (Syn.subst τ b) := by
  simp only [canonPair, inst2, subst_pairT, subst_fstT, subst_sndT]
  change pairT (fstT (Syn.subst τ (inst2 f a b))) (sndT (Syn.subst τ (inst2 f a b))) =
    pairT (fstT (inst2 f (Syn.subst τ a) (Syn.subst τ b))) (sndT (inst2 f (Syn.subst τ a) (Syn.subst τ b)))
  rw [subst_inst2]

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem congrPair {a b c d : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ c) (h2 : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] pairT a b ≐ pairT c d := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [h1, h2] using [subst_pairT]

private theorem congrEqb {a b c d : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ c) (h2 : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] eqb a b ≐ eqb c d := by
  ipra_congr (eqb (var 0) (var 1) : PTm 2) with [h1, h2] using [subst_eqb]

private theorem inst2_canonPair_eq (f : PTm 2) (a b : PTm n) :
    inst2 (canonPair f) a b = pairT (fstT (inst2 f a b)) (sndT (inst2 f a b)) := by
  simp only [canonPair, inst2, subst_pairT, subst_fstT, subst_sndT]

private theorem fst_eq_of_pair_eq {a b c d : PTm n} (h : Γ ⊢[PRAAx] pairT a b ≐ pairT c d) :
    Γ ⊢[PRAAx] a ≐ c :=
  (fst_pair a b).eqSymm.eqTrans ((fst_congr h).eqTrans (fst_pair c d))

private theorem snd_eq_of_pair_eq {a b c d : PTm n} (h : Γ ⊢[PRAAx] pairT a b ≐ pairT c d) :
    Γ ⊢[PRAAx] b ≐ d :=
  (snd_pair a b).eqSymm.eqTrans ((snd_congr h).eqTrans (snd_pair c d))

/-- Equality-test bit matching `f(i, x) = g(j, y)` with `j = var 0` and `pairT i (pairT x y) = var 1`. -/
def eqMatchBit (f g : PTm 2) : PTm 2 :=
  eqb (inst2 f (fstT (var 1)) (fstT (sndT (var 1)))) (inst2 g (var 0) (sndT (sndT (var 1))))

/-- Negated existence bit: `1` iff no `j < s` satisfies `f(i, x) = g(j, y)`,
with `i = var 0` and `pairT s (pairT x y) = var 1`. -/
def noMatchBody (f g : PTm 2) : PTm 2 :=
  monus one (exB (eqMatchBit f g) (fstT (var 1)) (pairT (var 0) (sndT (var 1))))

/-- Witness map sending `i = var 0` to the least `j < s` with `f(i, x) = g(j, y)`,
with `pairT s (pairT x y) = var 1`. -/
def matchMapBody (f g : PTm 2) : PTm 2 :=
  wit (eqMatchBit f g) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem eqMatchBit_at (f g : PTm 2) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (eqMatchBit f g) j (pairT i (pairT x y)) ≐
      eqb (inst2 f i x) (inst2 g j y) := by
  let z := pairT i (pairT x y)
  have e1 : Γ ⊢[PRAAx] fstT z ≐ i := fst_pair i (pairT x y)
  have e2 : Γ ⊢[PRAAx] fstT (sndT z) ≐ x := (fst_congr (snd_pair i (pairT x y))).eqTrans (fst_pair x y)
  have e3 : Γ ⊢[PRAAx] sndT (sndT z) ≐ y := (snd_congr (snd_pair i (pairT x y))).eqTrans (snd_pair x y)
  rw [eqMatchBit, inst2_unfold]
  simp only [subst_eqb, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrEqb (congrInst2 f e1 e2) (congrInst2 g (.eqRefl j) e3)

private theorem noMatchBody_at (f g : PTm 2) (i s x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (noMatchBody f g) i (pairT s (pairT x y)) ≐
      monus one (exB (eqMatchBit f g) s (pairT i (pairT x y))) := by
  let z := pairT s (pairT x y)
  have es : Γ ⊢[PRAAx] fstT z ≐ s := fst_pair s (pairT x y)
  have exy : Γ ⊢[PRAAx] sndT z ≐ pairT x y := snd_pair s (pairT x y)
  simp only [noMatchBody, inst2, PTm.subst_monus, subst_one_local]
  ipra_congr (monus one (exB (eqMatchBit f g) (var 0) (pairT (var 1) (var 2))) : PTm 3)
    with [es, .eqRefl i, exy] using [PTm.subst_monus, subst_one_local, subst_exB_local, subst_pairT]

private theorem matchMapBody_at (f g : PTm 2) (i s x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchMapBody f g) i (pairT s (pairT x y)) ≐
      wit (eqMatchBit f g) s (pairT i (pairT x y)) := by
  let z := pairT s (pairT x y)
  have es : Γ ⊢[PRAAx] fstT z ≐ s := fst_pair s (pairT x y)
  have exy : Γ ⊢[PRAAx] sndT z ≐ pairT x y := snd_pair s (pairT x y)
  simp only [matchMapBody, inst2, subst_wit_local,
    subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (wit (eqMatchBit f g) (var 0) (pairT (var 1) (var 2)) : PTm 3)
    with [es, .eqRefl i, exy] using [subst_wit_local, subst_pairT]

private theorem noMatch_of_zero {f g : PTm 2} {s i x y : PTm n}
    (h : Γ ⊢[PRAAx] exB (eqMatchBit f g) s (pairT i (pairT x y)) ≐ zero) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      neg (inst2 f (Syn.shift i) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) := by
  ipra_enter [hj] with [h] using [subst_lt, subst_inst2, subst_exB_local, subst_pairT, PTm.subst_zero]
  refine .impI ?_
  have hz := ex_none (eqMatchBit f g) (h.wk (ψ := inst2 f (Syn.shift i) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))
    (hj.wk (ψ := inst2 f (Syn.shift i) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))
  have hbit := (eqMatchBit_at f g (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift y)).eqSymm.eqTrans hz
  exact one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans hbit)

private theorem matchMap_spec_of_noMatch_zero {f g : PTm 2} {r s i x y : PTm n}
    (h0 : Γ ⊢[PRAAx] exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx]
      lt (inst2 (matchMapBody f g) i (pairT s (pairT x y))) s ⋏
      (inst2 f i x ≐ inst2 g (inst2 (matchMapBody f g) i (pairT s (pairT x y))) y) := by
  have hnm0 := (noMatchBody_at f g i s x y).eqSymm.eqTrans (ex_none (noMatchBody f g) h0 hi)
  have hex1 : Γ ⊢[PRAAx] exB (eqMatchBit f g) s (pairT i (pairT x y)) ≐ one := by
    refine .orE (ex_cases (eqMatchBit f g) s (pairT i (pairT x y))) ?_ Prf.hyp0
    exact .botE _ (one_ne_zero _ (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans hnm0.wk))
  have hw := ex_elim (eqMatchBit f g) hex1
  have hmap := matchMapBody_at (Γ := Γ) f g i s x y
  have hlt_j : Γ ⊢[PRAAx] lt (inst2 (matchMapBody f g) i (pairT s (pairT x y))) s :=
    lt_congr hmap.eqSymm (.eqRefl s) hw.andE₁
  have hbit_ne : Γ ⊢[PRAAx] neg (eqb (inst2 f i x) (inst2 g (wit (eqMatchBit f g) s (pairT i (pairT x y))) y) ≐ zero) := by
    refine .impI ?_
    exact hw.andE₂.wk.impE ((eqMatchBit_at f g i _ x y).eqTrans Prf.hyp0)
  have heq_w : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g (wit (eqMatchBit f g) s (pairT i (pairT x y))) y := by
    refine .orE (eqb_cases (inst2 f i x) (inst2 g (wit (eqMatchBit f g) s (pairT i (pairT x y))) y)) ?_ ?_
    · exact .botE _ (hbit_ne.wk.impE Prf.hyp0)
    · exact eq_of_eqb Prf.hyp0
  exact .andI hlt_j (heq_w.eqTrans (congrInst2 g hmap.eqSymm (.eqRefl y)))

private theorem matchMap_into_and_inj {f g : PTm 2} {r s x y : PTm n}
    (hinjF : Γ ⊢[PRAAx] boundedInjective f r x)
    (h0 : Γ ⊢[PRAAx] exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ zero) :
    Γ ⊢[PRAAx]
      boundedInto (matchMapBody f g) r s (pairT s (pairT x y)) ⋏
      boundedInjective (matchMapBody f g) r (pairT s (pairT x y)) := by
  refine .andI ?_ ?_
  · unfold boundedInto
    ipra_enter [hi] with [h0] using [subst_lt, subst_inst2, subst_exB_local, subst_pairT, PTm.subst_zero]
    exact (matchMap_spec_of_noMatch_zero h0 hi).andE₁
  · unfold boundedInjective
    ipra_enter [hi] with [hinjF, h0]
      using [subst_lt, subst_boundedInjective, subst_exB_local, subst_pairT, PTm.subst_zero]
    ipra_enter [hj, heq] with [hinjF, h0, hi]
      using [subst_lt, subst_inst2, subst_boundedInjective, subst_exB_local, subst_pairT, PTm.subst_zero]
    have hsi := (matchMap_spec_of_noMatch_zero h0 hi).andE₂
    have hsj := (matchMap_spec_of_noMatch_zero h0 hj).andE₂
    have hfg := hsi.eqTrans ((congrInst2 g heq (.eqRefl _)).eqTrans hsj.eqSymm)
    exact bounded_injective_at f _ _ _ _ hinjF hi hj hfg

/-- 14. **Bounded pigeonhole (missing-value form)**: if `f` is injective on `[0, r)` and `s < r`,
then `exB (noMatchBody f g) r (pairT s (pairT x y)) = 1`, so `wit (noMatchBody f g)` produces
an index `i₀ < r` whose value `f(i₀, x)` does not appear among `g(0, y), …, g(s − 1, y)`. -/
theorem boundedInjective_missing_of_lt {f g : PTm 2} {r s x y : PTm n}
    (hinjF : Γ ⊢[PRAAx] boundedInjective f r x) (hlt : Γ ⊢[PRAAx] lt s r) :
    Γ ⊢[PRAAx] exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ one := by
  refine .orE (ex_cases (noMatchBody f g) r (pairT s (pairT x y))) ?_ Prf.hyp0
  let Δ0 := (exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ zero) :: Γ
  have hmi := matchMap_into_and_inj (Γ := Δ0) (f := f) (g := g) (r := r) (s := s) (x := x) (y := y)
    (hinjF.wk (ψ := exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ zero)) Prf.hyp0
  have hle := bounded_injection_le (matchMapBody f g) r s (pairT s (pairT x y)) hmi.andE₁ hmi.andE₂
  exact .botE _ (lt_irrefl s _ (lt_of_lt_of_le (hlt.wk (ψ := exB (noMatchBody f g) r (pairT s (pairT x y)) ≐ zero)) hle))

private theorem flagPrimaryProd_canonPair (F dH : PTm 2) (p N r zF B zD : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd F dH p N r zF B zD)
      (flagPrimaryProd F (canonPair dH) p N r zF B zD) := by
  unfold flagPrimaryProd
  refine zprod_congr_upto (flagStepPrimaryZB F dH) (flagStepPrimaryZB F (canonPair dH)) r _ _ ?_
  ipra_enter [hi] using [subst_lt, subst_flagPrimaryProdData, ZT.subst_eq, ZB.subst_val]
  let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  have h1 := flagStepPrimaryZB_val (Γ := Δ) F dH (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift B) (Syn.shift zD) (var 0)
  have h2 := flagStepPrimaryZB_val (Γ := Δ) F (canonPair dH) (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift B) (Syn.shift zD) (var 0)
  have ef : Δ ⊢[PRAAx] fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) := by
    rw [inst2_canonPair_eq]; exact (fst_pair _ _).eqSymm
  have es : Δ ⊢[PRAAx] sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) := by
    rw [inst2_canonPair_eq]; exact (snd_pair _ _).eqSymm
  exact zt_eq_trans h1 (zt_eq_trans (primaryValue_congr (.eqRefl _) (.eqRefl _) ef es (.eqRefl _)) (zt_eq_symm h2))

private theorem inducedFlagPrimary_canonPair (F dH : PTm 2) (p N r zF zD A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary F dH p N r zF zD A)
      (inducedFlagPrimary F (canonPair dH) p N r zF zD A) := by
  have hL := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD A
  have hR := inducedFlagPrimary_eq_sum (Γ := Γ) F (canonPair dH) p N r zF zD A
  have hsum_eq : ZT.toZ Γ ((inducedFlagTermZB F dH).sum (size p N N) (pairT A (inducedFlagData p N r zF zD))) =
      ZT.toZ Γ ((inducedFlagTermZB F (canonPair dH)).sum (size p N N) (pairT A (inducedFlagData p N r zF zD))) := by
    refine ZB.toZ_sum_congr _ _ _ _ _ ?_
    ipra_enter [hH] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zD1 := Syn.shift zD; let A1 := Syn.shift A; let H : PTm (n + 1) := var 0
    let ΔH := lt H (size p1 N1 N1) :: Γ.map Fm.shift
    let B := conjugate p1 N1 (frameInverse p1 N1 N1 H) H A1
    have htvL := inducedFlagTermZB_val (Γ := ΔH) F dH p1 N1 r1 zF1 zD1 A1 H
    have htvR := inducedFlagTermZB_val (Γ := ΔH) F (canonPair dH) p1 N1 r1 zF1 zD1 A1 H
    have hfp := flagPrimaryProd_canonPair (Γ := ΔH) F dH p1 N1 r1 zF1 B zD1
    exact zt_eq_trans htvL (zt_eq_trans (zt_mul_congr zt_eq_refl hfp) (zt_eq_symm htvR))
  apply ZT.derive
  rw [ZT.toZ_eq hL, hsum_eq, ← ZT.toZ_eq hR]

private theorem inducedPairZB_comm (F G dHF dHG : PTm 2) (p N r zF s zG zDF zDG : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      ((inducedPairZB G F dHG dHF).sum (size p N N)
        (pairT (inducedFlagData p N s zG zDG) (inducedFlagData p N r zF zDF))) := by
  apply ZT.derive
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [hA] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (inducedPairZB_val F G dHF dHG _ _ _ _ _ _ _ _ (var 0)),
      ZT.toZ_eq (inducedPairZB_val G F dHG dHF _ _ _ _ _ _ _ _ (var 0)),
      ZT.toZ_mul, ZT.toZ_mul, _root_.mul_comm]

private theorem inducedPairZB_congr_canonPair (F G dHF dHG : PTm 2) (p N r zF s zG zDF zDG : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      ((inducedPairZB F G (canonPair dHF) (canonPair dHG)).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG))) := by
  apply ZT.derive
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [hA] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
  exact zt_eq_trans (inducedPairZB_val F G dHF dHG _ _ _ _ _ _ _ _ (var 0))
    (zt_eq_trans (zt_mul_congr
      (inducedFlagPrimary_canonPair F dHF _ _ _ _ _ (var 0))
      (inducedFlagPrimary_canonPair G dHG _ _ _ _ _ (var 0)))
      (zt_eq_symm (inducedPairZB_val F G (canonPair dHF) (canonPair dHG) _ _ _ _ _ _ _ _ (var 0))))

/-- 15. **Missing-(label, width)-pair orthogonality on `GL_N(𝔽_p)`**: if step `i < r` of `F` has
a `(canonPair, stepWidth)` pair that does not occur in any step `j < s` of `G`, then the full
`GL_N(𝔽_p)` inner product of `inducedFlagPrimary F dHF` and `inducedFlagPrimary G dHG` vanishes. -/
theorem inducedFlagPrimary_orthogonal_of_missing_pair {F G dHF dHG multF : PTm 2}
    {p N r s zF zG zDF zDG zMF i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hposG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))))
    (hvG_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG)))))
    (hi : Γ ⊢[PRAAx] lt i r)
    (hmiss : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      neg ((inst2 (canonPair dHF) (Syn.shift i) (Syn.shift zDF) ≐
            inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
           (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift i) ≐
            flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))))) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      (ZT.ofNat zero) := by
  have hinner := inducedFlagPrimary_inner_eq_twoFlag_sum (F := F) (G := G) (dHF := dHF) (dHG := dHG)
    (zDF := zDF) (zDG := zDG) hp hF hG hvG_all
  apply ZT.derive
  rw [ZT.toZ_eq hinner, ZT.toZ_mul]
  have hz : ZT.toZ Γ ((transTwoFlagPairZB F G dHF dHG).sum (size p N N)
      (twoFlagPrimaryPairData p N r zF s zG zDF zDG)) = 0 := by
    refine ZB.toZ_sum_zero_of_all _ _ _ ?_
    ipra_enter [hK] with [hp, hF, hG, hspecF, hposG, hvG_all, hi, hmiss]
      using [subst_lt, subst_le, subst_size, subst_twoFlagPrimaryPairData, subst_flagStepWidthVal,
             subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_canonPair_local,
             PTm.subst_mul, PTm.subst_zero, subst_one_local, subst_up_shift_raw, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let s1 := Syn.shift s
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let i1 := Syn.shift i; let K : PTm (n + 1) := var 0
    let ΔK := lt K (size p1 N1 N1) :: Γ.map Fm.shift
    have htv := transTwoFlagPairZB_val (Γ := ΔK) F G dHF dHG p1 N1 r1 zF1 s1 zG1 zDF1 zDG1 K
    refine .orE (frameTest_cases p1 N1 N1 K) ?_ ?_
    · exact zt_eq_trans htv.wk (zt_eq_trans
        (zt_mul_congr (zt_ofNat_congr Prf.hyp0) zt_eq_refl) (zt_eq_zero_mul_left _))
    · let Δ1 := (frameTest p1 N1 N1 K ≐ one) :: ΔK
      have hKgl : Δ1 ⊢[PRAAx] isGL p1 N1 K := .andI hK.wk Prf.hyp0
      have hKG := transFlag_isFlag (Γ := Δ1) hp.wk hG.wk hKgl
      have hpK : Δ1 ⊢[PRAAx] prime p1 := hp.wk
      have hFK : Δ1 ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := hF.wk
      have hGK : Δ1 ⊢[PRAAx] isFlag G p1 N1 s1 zG1 := hG.wk
      have hspecFK := hspecF.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hposGK := hposG.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hvGK := hvG_all.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hposKG : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s1) ⟶
          le one (flagStepWidthVal (transFlag G) (Syn.shift p1) (Syn.shift N1) (Syn.shift (transFlagData p1 N1 K zG1)) (var 0))) := by
        ipra_enter [hj] with [hpK, hGK, hKgl, hposGK]
          using [subst_lt, subst_le, subst_flagStepWidthVal, subst_transFlagData, subst_isGL,
                 subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_one_local, subst_up_shift_raw]
        have hq := Prf.allE (var 0) hposGK
        simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq
        exact le_congr (.eqRefl one) (transFlag_stepWidth_eq hpK hGK hKgl hj).eqSymm (hq.impE hj)
      have hdich := twoFlag_primary_pairing_dichotomy hpK hFK hKG hspecFK hposKG hvGK
      refine .orE hdich ?_ ?_
      · exact zt_eq_trans htv.wk.wk (zt_eq_trans (zt_mul_congr zt_eq_refl Prf.hyp0) (zt_eq_mul_zero_right _))
      · let At := cellDimBody (twoFlagDimTable F (transFlag G))
        let zKG := transFlagData p1 N1 K zG1
        let zA := twoFlagData p1 N1 zF1 zKG
        let j₀ := rowMatch At s1 i1 zA
        let ψ := unsplitRows At r1 s1 zA ⋏ unsplitCols At r1 s1 zA ⋏
          labelCompat (rowMatchBody At) (canonPair dHF) (canonPair dHG) r1 (pairT s1 zA) zDF1 zDG1 ⋏
          ZT.eq
            (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r1 (pairT p1 (flagData p1 N1 zF1))) *
              (indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p1 N1 N1)
                (pairT (twoFlagJointStabData p1 N1 r1 s1 zF1 zKG)
                  (twoFlagPrimaryPairData p1 N1 r1 zF1 s1 zKG zDF1 zDG1)))
            (ZT.ofNat (ap2 (prodF multF) r1 (Syn.shift zMF) *
              rank (twoFlagJointStabInd F (transFlag G)) (size p1 N1 N1)
                (twoFlagJointStabData p1 N1 r1 s1 zF1 zKG)))
        let Δ2 := ψ :: Δ1
        have hhyp : Δ2 ⊢[PRAAx] ψ := Prf.hyp0
        have hrt := unsplit_row_col_roundtrip At hhyp.andE₁ hhyp.andE₂.andE₁ hi.wk.wk
        have hlc := labelCompat_at (rowMatchBody At) (canonPair dHF) (canonPair dHG) hhyp.andE₂.andE₂.andE₁ hi.wk.wk
        have hjm := inst2_rowMatchBody (Γ := Δ2) At i1 s1 zA
        have heq_lab := hlc.eqTrans (congrInst2 (canonPair dHG) hjm (.eqRefl _))
        have hrow_w := twoFlag_rowSum_eq_flagStepWidth (Γ := Δ2) hpK.wk hFK.wk hKG.wk hi.wk.wk
        have hcol_w := twoFlag_colSum_eq_flagStepWidth (Γ := Δ2) hpK.wk hFK.wk hKG.wk hrt.andE₁
        have htr_w := transFlag_stepWidth_eq (Γ := Δ2) hpK.wk hGK.wk hKgl.wk hrt.andE₁
        have heq_w : Δ2 ⊢[PRAAx] flagStepWidthVal F p1 N1 zF1 i1 ≐ flagStepWidthVal G p1 N1 zG1 j₀ :=
          hrow_w.eqSymm.eqTrans (hrt.andE₂.andE₂.andE₂.andE₁.eqTrans (hcol_w.eqTrans htr_w))
        have hmq := Prf.allE (Γ := Δ2) j₀ hmiss.wk.wk
        simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_canonPair_local, subst_flagStepWidthVal,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hmq
        exact .botE _ ((hmq.impE hrt.andE₁).impE (.andI heq_lab heq_w))
  rw [hz]; simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring

/-- 16. Symmetric missing-(label, width)-pair orthogonality when step `j < s` of `G` has a pair
absent from `F`. -/
theorem inducedFlagPrimary_orthogonal_of_missing_pair_right {F G dHF dHG multG : PTm 2}
    {p N r s zF zG zDF zDG zMG j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0) ≐
        fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)))
    (hposF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))))
    (hvF_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF)))))
    (hj : Γ ⊢[PRAAx] lt j s)
    (hmiss : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      neg ((inst2 (canonPair dHG) (Syn.shift j) (Syn.shift zDG) ≐
            inst2 (canonPair dHF) (var 0) (Syn.shift zDF)) ⋏
           (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (Syn.shift j) ≐
            flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))))) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      (ZT.ofNat zero) :=
  zt_eq_trans (inducedPairZB_comm F G dHF dHG p N r zF s zG zDF zDG)
    (inducedFlagPrimary_orthogonal_of_missing_pair hp hG hF hspecG hposF hvF_all hj hmiss)

private theorem valid_and_pos_of_spec {F dH multF : PTm 2} {p N r zF zD zM : PTm n}
    (hspec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zM)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zM))) :
    Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))) ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))) := by
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hspec] using [subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2]
    have hsp := Prf.allE (var 0) hspec
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hsp
    exact (hsp.impE hi).andE₁
  · ipra_enter [hi] with [hspec] using [subst_lt, subst_le, subst_flagStepWidthVal]
    have hsp := Prf.allE (var 0) hspec
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hsp
    have hsi := hsp.impE hi
    exact le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm
      (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)

/-- 17. **Distinct-length orthogonality on `GL_N(𝔽_p)`**: any two positive-step squarefree flags
with different lengths `r ≠ s` have orthogonal induced primary class functions. -/
theorem inducedFlagPrimary_orthogonal_of_ne_len {F G dHF dHG multF multG : PTm 2}
    {p N r s zF zG zDF zDG zMF zMG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hsqfG : Γ ⊢[PRAAx] boundedInjective (canonPair dHG) s zDG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0) ≐
        fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)))
    (hne : Γ ⊢[PRAAx] neg (r ≐ s)) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      (ZT.ofNat zero) := by
  have hvpF := valid_and_pos_of_spec hspecF
  have hvpG := valid_and_pos_of_spec hspecG
  refine .orE (lt_or_le r s) ?_ ?_
  · let ΔL := lt r s :: Γ
    have hmiss_ex : ΔL ⊢[PRAAx] exB (noMatchBody (canonPair dHG) (canonPair dHF)) s (pairT r (pairT zDG zDF)) ≐ one :=
      boundedInjective_missing_of_lt (Γ := ΔL) (g := canonPair dHF) hsqfG.wk Prf.hyp0
    have hw := ex_elim (noMatchBody (canonPair dHG) (canonPair dHF)) hmiss_ex
    let j₀ := wit (noMatchBody (canonPair dHG) (canonPair dHF)) s (pairT r (pairT zDG zDF))
    have hnm0 : ΔL ⊢[PRAAx] exB (eqMatchBit (canonPair dHG) (canonPair dHF)) r (pairT j₀ (pairT zDG zDF)) ≐ zero := by
      have hne0 : ΔL ⊢[PRAAx] neg (monus one (exB (eqMatchBit (canonPair dHG) (canonPair dHF)) r (pairT j₀ (pairT zDG zDF))) ≐ zero) := by
        refine .impI ?_
        exact hw.andE₂.wk.impE ((noMatchBody_at (canonPair dHG) (canonPair dHF) j₀ r zDG zDF).eqTrans Prf.hyp0)
      refine .orE (ex_cases (eqMatchBit (canonPair dHG) (canonPair dHF)) r (pairT j₀ (pairT zDG zDF))) Prf.hyp0 ?_
      exact .botE _ (hne0.wk.impE ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (le_refl one)))
    have hmiss_lab := noMatch_of_zero hnm0
    have hmiss_pair : ΔL ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        neg ((inst2 (canonPair dHG) (Syn.shift j₀) (Syn.shift zDG) ≐ inst2 (canonPair dHF) (var 0) (Syn.shift zDF)) ⋏
             (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (Syn.shift j₀) ≐
              flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0)))) := by
      ipra_enter [hi] with [hmiss_lab] using [subst_lt, subst_canonPair_local, subst_flagStepWidthVal]
      have hq := Prf.allE (var 0) hmiss_lab
      simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_canonPair_local,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact .impI ((hq.impE hi).wk.impE Prf.hyp0.andE₁)
    exact inducedFlagPrimary_orthogonal_of_missing_pair_right hp.wk hF.wk hG.wk hspecG.wk hvpF.wk.andE₂ hvpF.wk.andE₁ hw.andE₁ hmiss_pair
  · let ΔR := le s r :: Γ
    have hsr : ΔR ⊢[PRAAx] lt s r :=
      .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 (.botE _ (hne.wk.wk.impE Prf.hyp0.eqSymm))
    have hmiss_ex : ΔR ⊢[PRAAx] exB (noMatchBody (canonPair dHF) (canonPair dHG)) r (pairT s (pairT zDF zDG)) ≐ one :=
      boundedInjective_missing_of_lt (Γ := ΔR) (g := canonPair dHG) hsqfF.wk hsr
    have hw := ex_elim (noMatchBody (canonPair dHF) (canonPair dHG)) hmiss_ex
    let i₀ := wit (noMatchBody (canonPair dHF) (canonPair dHG)) r (pairT s (pairT zDF zDG))
    have hnm0 : ΔR ⊢[PRAAx] exB (eqMatchBit (canonPair dHF) (canonPair dHG)) s (pairT i₀ (pairT zDF zDG)) ≐ zero := by
      have hne0 : ΔR ⊢[PRAAx] neg (monus one (exB (eqMatchBit (canonPair dHF) (canonPair dHG)) s (pairT i₀ (pairT zDF zDG))) ≐ zero) := by
        refine .impI ?_
        exact hw.andE₂.wk.impE ((noMatchBody_at (canonPair dHF) (canonPair dHG) i₀ s zDF zDG).eqTrans Prf.hyp0)
      refine .orE (ex_cases (eqMatchBit (canonPair dHF) (canonPair dHG)) s (pairT i₀ (pairT zDF zDG))) Prf.hyp0 ?_
      exact .botE _ (hne0.wk.impE ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (le_refl one)))
    have hmiss_lab := noMatch_of_zero hnm0
    have hmiss_pair : ΔR ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
        neg ((inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF) ≐ inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
             (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift i₀) ≐
              flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0)))) := by
      ipra_enter [hj] with [hmiss_lab] using [subst_lt, subst_canonPair_local, subst_flagStepWidthVal]
      have hq := Prf.allE (var 0) hmiss_lab
      simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_canonPair_local,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact .impI ((hq.impE hj).wk.impE Prf.hyp0.andE₁)
    exact inducedFlagPrimary_orthogonal_of_missing_pair hp.wk hF.wk hG.wk hspecF.wk hvpG.wk.andE₂ hvpG.wk.andE₁ hw.andE₁ hmiss_pair

/-- Combined `(canonPair dH, w)` profile body with `i = var 0` and `pairT x zD = var 1`. -/
def labelWidthBody (w dH : PTm 2) : PTm 2 :=
  pairT (inst2 (canonPair dH) (var 0) (sndT (var 1))) (inst2 w (var 0) (fstT (var 1)))

private theorem labelWidthBody_at (w dH : PTm 2) (i x zD : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelWidthBody w dH) i (pairT x zD) ≐
      pairT (inst2 (canonPair dH) i zD) (inst2 w i x) := by
  rw [labelWidthBody, inst2_unfold]
  simp only [subst_pairT, subst_fstT, subst_sndT, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrPair (congrInst2 (canonPair dH) (.eqRefl i) (snd_pair x zD))
    (congrInst2 w (.eqRefl i) (fst_pair x zD))

private theorem labelWidth_injective {w dH : PTm 2} {r x zD : PTm n}
    (hsqf : Γ ⊢[PRAAx] boundedInjective (canonPair dH) r zD) :
    Γ ⊢[PRAAx] boundedInjective (labelWidthBody w dH) r (pairT x zD) := by
  unfold boundedInjective
  ipra_enter [hi] with [hsqf] using [subst_lt, subst_boundedInjective, subst_pairT]
  ipra_enter [hj, heq] with [hsqf, hi] using [subst_lt, subst_inst2, subst_boundedInjective, subst_pairT]
  let Δ := (inst2 (labelWidthBody w dH) (var 1) (pairT (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift zD))) ≐
      inst2 (labelWidthBody w dH) (var 0) (pairT (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift zD)))) ::
    lt (var 0) (Syn.shift (Syn.shift r)) ::
    lt (var 1) (Syn.shift (Syn.shift r)) ::
    List.map (Fm.shift ∘ Fm.shift) Γ
  have h1 := labelWidthBody_at (Γ := Δ) w dH (var 1) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift zD))
  have h2 := labelWidthBody_at (Γ := Δ) w dH (var 0) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift zD))
  exact bounded_injective_at (canonPair dH) _ _ _ _ hsqf hi hj
    (fst_eq_of_pair_eq (h1.eqSymm.eqTrans (heq.eqTrans h2)))

private theorem spec_stdFlag_to_flag {w dH multF : PTm 2} {p N r x zD zM : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hspec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zM)) ⋏
      inst2 w (var 0) (Syn.shift x) ≐ fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zM))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zM)) ⋏
      flagStepWidthVal (stdFlag w) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N x)) (var 0) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zM)) := by
  ipra_enter [hi] with [hp, hsum, hspec]
    using [subst_lt, subst_le, subst_valid, subst_fstT, subst_sndT, subst_inst2,
           subst_flagStepWidthVal, subst_stdFlagData, subst_compSum_local,
           PTm.subst_mul, PTm.subst_zero, subst_one_local]
  have hq := Prf.allE (var 0) hspec
  simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
    subst_valid, subst_fstT, subst_sndT, subst_inst2, PTm.subst_mul, PTm.subst_zero,
    subst_one_local, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
  have hsi := hq.impE hi
  exact .andI hsi.andE₁ (.andI hsi.andE₂.andE₁ (.andI hsi.andE₂.andE₂.andE₁
    ((stdFlag_stepWidth_eq hp hsum hi).eqTrans hsi.andE₂.andE₂.andE₂)))

private theorem spec_canonPair {F dH multF : PTm 2} {p N r zF zD zM : PTm n}
    (hspec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zM)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zM))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD))) (sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zM)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zM)) := by
  ipra_enter [hi] with [hspec]
    using [subst_lt, subst_le, subst_valid, subst_fstT, subst_sndT, subst_inst2,
           subst_canonPair_local, subst_flagStepWidthVal, PTm.subst_mul, PTm.subst_zero, subst_one_local]
  have hq := Prf.allE (var 0) hspec
  simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
    subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
    PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw] at hq
  have hsi := hq.impE hi
  let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  have ef : Δ ⊢[PRAAx] fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ fstT (inst2 dH (var 0) (Syn.shift zD)) := by
    rw [inst2_canonPair_eq]; exact fst_pair _ _
  have es : Δ ⊢[PRAAx] sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ sndT (inst2 dH (var 0) (Syn.shift zD)) := by
    rw [inst2_canonPair_eq]; exact snd_pair _ _
  have hv : Δ ⊢[PRAAx] valid (Syn.shift p)
      (fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)))
      (sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD))) := by
    ipra_rw [ef, es] using [subst_valid]; exact hsi.andE₁
  have hne : Δ ⊢[PRAAx] neg (fstT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ one ⋏
      sndT (inst2 (canonPair dH) (var 0) (Syn.shift zD)) ≐ zero) :=
    .impI (hsi.andE₂.andE₁.wk.impE (.andI (ef.wk.eqSymm.eqTrans Prf.hyp0.andE₁) (es.wk.eqSymm.eqTrans Prf.hyp0.andE₂)))
  exact .andI hv (.andI hne (.andI hsi.andE₂.andE₂.andE₁
    (hsi.andE₂.andE₂.andE₂.eqTrans (congrMul ef.eqSymm (.eqRefl _)))))

private def invMapBody (σ : PTm 2) : PTm 2 :=
  boundedPreimage σ (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem invMapBody_at (σ : PTm 2) (r zS j : PTm n) :
    Γ ⊢[PRAAx] inst2 (invMapBody σ) j (pairT r zS) ≐ boundedPreimage σ r zS j := by
  simp only [invMapBody, inst2, subst_boundedPreimage, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (boundedPreimage σ (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair r zS, snd_pair r zS, .eqRefl j] using [subst_boundedPreimage]

private theorem isPermPair_of_range_inj {σ : PTm 2} {r zS : PTm n}
    (hrange : Γ ⊢[PRAAx] boundedRange σ r zS)
    (hinj : Γ ⊢[PRAAx] boundedInjective σ r zS) :
    Γ ⊢[PRAAx] isPermPair σ (invMapBody σ) r zS (pairT r zS) := by
  unfold isPermPair
  ipra_enter [hi] with [hrange, hinj]
    using [subst_lt, subst_inst2, subst_boundedInto, subst_boundedInjective, subst_pairT]
  let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  have hsi := bounded_into_at σ _ _ _ _ hrange hi
  have hpre_j := bounded_preimage_spec σ _ _ (var 0) hrange hinj hi
  have hpre_si := bounded_preimage_spec σ _ _ (inst2 σ (var 0) (Syn.shift zS)) hrange hinj hsi
  have hinv_j := invMapBody_at (Γ := Δ) σ (Syn.shift r) (Syn.shift zS) (var 0)
  have hinv_si := invMapBody_at (Γ := Δ) σ (Syn.shift r) (Syn.shift zS) (inst2 σ (var 0) (Syn.shift zS))
  have hleft : Δ ⊢[PRAAx] inst2 (invMapBody σ) (inst2 σ (var 0) (Syn.shift zS)) (pairT (Syn.shift r) (Syn.shift zS)) ≐ var 0 :=
    hinv_si.eqTrans (bounded_injective_at σ _ _ _ _ hinj hpre_si.andE₁ hi hpre_si.andE₂)
  have hright : Δ ⊢[PRAAx] inst2 σ (inst2 (invMapBody σ) (var 0) (pairT (Syn.shift r) (Syn.shift zS))) (Syn.shift zS) ≐ var 0 :=
    (congrInst2 σ hinv_j (.eqRefl _)).eqTrans hpre_j.andE₂
  exact .andI hsi (.andI (lt_congr hinv_j.eqSymm (.eqRefl _) hpre_j.andE₁) (.andI hleft hright))

private theorem stdFlag_gram_matched_branch {wF wG dHF dHG multF : PTm 2}
    {p N r xF xG zDF zDG zMF : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hsumF : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hsumG : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      inst2 wF (var 0) (Syn.shift xF) ≐ fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (h0 : Γ ⊢[PRAAx] exB (noMatchBody (labelWidthBody wF dHF) (labelWidthBody wG dHG)) r
      (pairT r (pairT (pairT xF zDF) (pairT xG zDG))) ≐ zero) :
    let C := ap2 (prodF (clearFactor (flagStepWidth (stdFlag wF)))) r (pairT p (flagData p N (stdFlagData p N xF)))
    let M := ap2 (prodF multF) r zMF
    let stab := parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))
    Γ ⊢[PRAAx]
      ZT.eq
        (ZT.ofNat C * (inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
          (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                 (inducedFlagData p N r (stdFlagData p N xG) zDG)))
        (ZT.ofNat (M * glOrder p N * (stab * stab))) ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        ZT.eq
          (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift (stdFlagData p N xF)) (Syn.shift zDF) (var 0))
          (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift (stdFlagData p N xG)) (Syn.shift zDG) (var 0))) := by
  intro C M stab
  let lwF := labelWidthBody wF dHF
  let lwG := labelWidthBody wG dHG
  let σ := matchMapBody lwF lwG
  let zS := pairT r (pairT (pairT xF zDF) (pairT xG zDG))
  let σInv := invMapBody σ
  let zSI := pairT r zS
  have hFF := stdFlag_isFlag (w := wF) hp hsumF
  have hFG := stdFlag_isFlag (w := wG) hp hsumG
  have hmi := matchMap_into_and_inj (labelWidth_injective hsqfF) h0
  have hperm := isPermPair_of_range_inj hmi.andE₁ hmi.andE₂
  have hsqfF_c : Γ ⊢[PRAAx] boundedInjective (canonPair (canonPair dHF)) r zDF := by
    unfold boundedInjective
    ipra_enter [hi] with [hsqfF] using [subst_lt, subst_boundedInjective]
    ipra_enter [hj, heq] with [hsqfF, hi] using [subst_lt, subst_inst2, subst_boundedInjective, subst_canonPair_local]
    let Δ := (inst2 (canonPair (canonPair dHF)) (var 1) (Syn.shift (Syn.shift zDF)) ≐
        inst2 (canonPair (canonPair dHF)) (var 0) (Syn.shift (Syn.shift zDF))) ::
      lt (var 0) (Syn.shift (Syn.shift r)) ::
      lt (var 1) (Syn.shift (Syn.shift r)) ::
      List.map (Fm.shift ∘ Fm.shift) Γ
    have e1 : Δ ⊢[PRAAx] inst2 (canonPair (canonPair dHF)) (var 1) (Syn.shift (Syn.shift zDF)) ≐
        inst2 (canonPair dHF) (var 1) (Syn.shift (Syn.shift zDF)) := by
      rw [inst2_canonPair_eq, inst2_canonPair_eq]; exact congrPair (fst_pair _ _) (snd_pair _ _)
    have e2 : Δ ⊢[PRAAx] inst2 (canonPair (canonPair dHF)) (var 0) (Syn.shift (Syn.shift zDF)) ≐
        inst2 (canonPair dHF) (var 0) (Syn.shift (Syn.shift zDF)) := by
      rw [inst2_canonPair_eq, inst2_canonPair_eq]; exact congrPair (fst_pair _ _) (snd_pair _ _)
    exact bounded_injective_at (canonPair dHF) _ _ _ _ hsqfF hi hj (e1.eqSymm.eqTrans (heq.eqTrans e2))
  have hspecF_c := spec_canonPair (spec_stdFlag_to_flag hp hsumF hspecF)
  have hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal (stdFlag wF) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xF)) (var 0) ≐
      flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xG)) (inst2 σ (var 0) (Syn.shift zS))) := by
    ipra_enter [hi] with [hp, hsumF, hsumG, h0]
      using [subst_lt, subst_flagStepWidthVal, subst_stdFlagData, subst_compSum_local,
             subst_inst2, subst_exB_local, subst_pairT, PTm.subst_zero]
    have hsp := matchMap_spec_of_noMatch_zero h0 hi
    have heq_p := (labelWidthBody_at wF dHF (var 0) _ _).eqSymm.eqTrans (hsp.andE₂.eqTrans (labelWidthBody_at wG dHG _ _ _))
    dsimp only [σ, zS, lwF, lwG] at hsp heq_p ⊢
    simp only [subst_pairT] at heq_p ⊢
    exact (stdFlag_stepWidth_eq hp hsumF hi).eqTrans
      ((snd_eq_of_pair_eq heq_p).eqTrans (stdFlag_stepWidth_eq hp hsumG hsp.andE₁).eqSymm)
  have hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 (canonPair dHF) (var 0) (Syn.shift zDF) ≐
      inst2 (canonPair dHG) (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG)) := by
    ipra_enter [hi] with [h0]
      using [subst_lt, subst_canonPair_local, subst_inst2, subst_exB_local, subst_pairT, PTm.subst_zero]
    have hsp := (matchMap_spec_of_noMatch_zero h0 hi).andE₂
    dsimp only [σ, zS, lwF, lwG] at hsp ⊢
    simp only [subst_pairT] at hsp ⊢
    exact fst_eq_of_pair_eq ((labelWidthBody_at wF dHF (var 0) _ _).eqSymm.eqTrans (hsp.eqTrans (labelWidthBody_at wG dHG _ _ _)))
  have hpair_c := inducedFlagPrimary_permuted_pairing_cleared (dHF := canonPair dHF) (dHG := canonPair dHG)
    hp hFF hFG hperm hsqfF_c hspecF_c hmatch_w hmatch_dH
  have hpair : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat C * (inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
               (inducedFlagData p N r (stdFlagData p N xG) zDG)))
      (ZT.ofNat (M * glOrder p N * (stab * stab))) :=
    zt_eq_trans (zt_mul_congr zt_eq_refl
      (inducedPairZB_congr_canonPair (stdFlag wF) (stdFlag wG) dHF dHG p N r (stdFlagData p N xF) r (stdFlagData p N xG) zDF zDG))
      hpair_c
  have hord_c := inducedFlagPrimary_order_independent (dHF := canonPair dHF) (dHG := canonPair dHG)
    hp hFF hFG hperm hsqfF_c hspecF_c hmatch_w hmatch_dH
  have hord : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      ZT.eq
        (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
          (Syn.shift (stdFlagData p N xF)) (Syn.shift zDF) (var 0))
        (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift r)
          (Syn.shift (stdFlagData p N xG)) (Syn.shift zDG) (var 0))) := by
    ipra_enter [hA] with [hord_c]
      using [subst_lt, subst_size, subst_stdFlagData, subst_inducedFlagPrimary, ZT.subst_eq]
    have hq := Prf.allE (var 0) hord_c
    simp only [Fm.subst_imp, ZT.subst_eq, subst_lt, subst_size, subst_inducedFlagPrimary,
      subst_stdFlagData, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    exact zt_eq_trans (inducedFlagPrimary_canonPair (stdFlag wF) dHF _ _ _ _ _ (var 0))
      (zt_eq_trans (hq.impE hA) (zt_eq_symm (inducedFlagPrimary_canonPair (stdFlag wG) dHG _ _ _ _ _ (var 0))))
  exact .andI hpair hord

/-- 18. **Full Gram dichotomy for standard-flag induced primary class functions on `GL_N(𝔽_p)`**:
for any two positive-step squarefree standard flags `(stdFlag wF, dHF, multF)` of length `r` and
`(stdFlag wG, dHG, multG)` of length `s` summing to `N`, either their full `GL_N(𝔽_p)` inner
product vanishes, or `r = s`, their cleared inner product equals
`(∏ multF) · |GL_N(𝔽_p)| · |Stab(stdFlag wF)|²`, and the two class functions agree pointwise on
all matrices `A < size p N N`. -/
theorem stdFlag_inducedFlagPrimary_gram_dichotomy {wF wG dHF dHG multF multG : PTm 2}
    {p N r s xF xG zDF zDG zMF zMG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hsumF : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hsumG : Γ ⊢[PRAAx] compSum wG s xG ≐ N)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hsqfG : Γ ⊢[PRAAx] boundedInjective (canonPair dHG) s zDG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      inst2 wF (var 0) (Syn.shift xF) ≐ fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      inst2 wG (var 0) (Syn.shift xG) ≐ fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG))) :
    let C := ap2 (prodF (clearFactor (flagStepWidth (stdFlag wF)))) r (pairT p (flagData p N (stdFlagData p N xF)))
    let M := ap2 (prodF multF) r zMF
    let stab := parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))
    Γ ⊢[PRAAx]
      ZT.eq
        ((inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
          (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                 (inducedFlagData p N s (stdFlagData p N xG) zDG)))
        (ZT.ofNat zero) ⋎
      ((r ≐ s) ⋏
        ZT.eq
          (ZT.ofNat C * (inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
            (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                   (inducedFlagData p N s (stdFlagData p N xG) zDG)))
          (ZT.ofNat (M * glOrder p N * (stab * stab))) ⋏
        Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
          ZT.eq
            (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
              (Syn.shift (stdFlagData p N xF)) (Syn.shift zDF) (var 0))
            (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
              (Syn.shift (stdFlagData p N xG)) (Syn.shift zDG) (var 0)))) := by
  intro C M stab
  have hFF := stdFlag_isFlag (w := wF) hp hsumF
  have hFG := stdFlag_isFlag (w := wG) hp hsumG
  have hspF := spec_stdFlag_to_flag hp hsumF hspecF
  have hspG := spec_stdFlag_to_flag hp hsumG hspecG
  refine .orE (eq_or_ne r s) ?_ ?_
  · let Δeq := (r ≐ s) :: Γ
    have hrs : Δeq ⊢[PRAAx] r ≐ s := Prf.hyp0
    let lwF := labelWidthBody wF dHF
    let lwG := labelWidthBody wG dHG
    let zP := pairT r (pairT (pairT xF zDF) (pairT xG zDG))
    have hsumG_r : Δeq ⊢[PRAAx] compSum wG r xG ≐ N := by
      ipra_rw [hrs] using [subst_compSum_local]; exact hsumG.wk
    have hFG_r : Δeq ⊢[PRAAx] isFlag (stdFlag wG) p N r (stdFlagData p N xG) := by
      ipra_rw [hrs] using [subst_isFlag]; exact hFG.wk
    have hspG_r : Δeq ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
        neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
        le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
        flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xG)) (var 0) ≐
          fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)) := by
      have hspG' : Δeq ⊢[PRAAx] _ := hspG.wk
      ipra_enter [hi] with [hrs, hspG']
        using [subst_lt, subst_le, subst_valid, subst_fstT, subst_sndT, subst_inst2,
               subst_flagStepWidthVal, subst_stdFlagData, subst_compSum_local,
               PTm.subst_mul, PTm.subst_zero, subst_one_local]
      have hq := Prf.allE (var 0) hspG'
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        subst_stdFlagData, PTm.subst_mul, PTm.subst_zero, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact hq.impE (lt_congr (.eqRefl (var 0)) hrs hi)
    refine .orE (ex_cases (noMatchBody lwF lwG) r zP) ?_ ?_
    · let ψ0 := exB (noMatchBody lwF lwG) r zP ≐ zero
      let Δ0 := ψ0 :: Δeq
      have hmatch := stdFlag_gram_matched_branch (Γ := Δ0) (dHG := dHG) (zDG := zDG)
        ((hp.wk (ψ := r ≐ s)).wk (ψ := ψ0))
        ((hsumF.wk (ψ := r ≐ s)).wk (ψ := ψ0))
        (hsumG_r.wk (ψ := ψ0))
        ((hsqfF.wk (ψ := r ≐ s)).wk (ψ := ψ0))
        ((hspecF.wk (ψ := r ≐ s)).wk (ψ := ψ0))
        Prf.hyp0
      refine .orI₂ (.andI (hrs.wk (ψ := ψ0)) (.andI ?_ ?_))
      · ipra_rw [(hrs.wk (ψ := ψ0)).eqSymm] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_sum, subst_pairT, subst_inducedFlagData]
        exact hmatch.andE₁
      · have hord_m := hmatch.andE₂
        have hrs0 : Δ0 ⊢[PRAAx] r ≐ s := hrs.wk (ψ := ψ0)
        ipra_enter [hA] with [hrs0, hord_m]
          using [subst_lt, subst_size, subst_stdFlagData, subst_inducedFlagPrimary, ZT.subst_eq]
        have hq := Prf.allE (var 0) hord_m
        simp only [Fm.subst_imp, ZT.subst_eq, subst_lt, subst_size, subst_inducedFlagPrimary,
          subst_stdFlagData, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
        ipra_rw [hrs0.eqSymm] using [ZT.subst_eq, subst_inducedFlagPrimary]
        exact hq.impE hA
    · let ψ1 := exB (noMatchBody lwF lwG) r zP ≐ one
      let Δ1 := ψ1 :: Δeq
      have hw : Δ1 ⊢[PRAAx] lt (wit (noMatchBody lwF lwG) r zP) r ⋏
          neg (inst2 (noMatchBody lwF lwG) (wit (noMatchBody lwF lwG) r zP) zP ≐ zero) :=
        ex_elim (noMatchBody lwF lwG) Prf.hyp0
      let i₀ := wit (noMatchBody lwF lwG) r zP
      have hnm0 : Δ1 ⊢[PRAAx] exB (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG))) ≐ zero := by
        have hne0 : Δ1 ⊢[PRAAx] neg (monus one (exB (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG)))) ≐ zero) := by
          refine .impI ?_
          exact hw.andE₂.wk.impE ((noMatchBody_at lwF lwG i₀ r (pairT xF zDF) (pairT xG zDG)).eqTrans Prf.hyp0)
        refine .orE (ex_cases (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG)))) Prf.hyp0 ?_
        exact .botE _ (hne0.wk.impE ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (le_refl one)))
      have hmiss_lw := noMatch_of_zero hnm0
      have hvpG := valid_and_pos_of_spec (hspG_r.wk (ψ := ψ1))
      have hp1 : Δ1 ⊢[PRAAx] prime p := (hp.wk (ψ := r ≐ s)).wk (ψ := ψ1)
      have hsumF1 : Δ1 ⊢[PRAAx] compSum wF r xF ≐ N := (hsumF.wk (ψ := r ≐ s)).wk (ψ := ψ1)
      have hsumG1 : Δ1 ⊢[PRAAx] compSum wG r xG ≐ N := hsumG_r.wk (ψ := ψ1)
      have hmiss_pair : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
          neg ((inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF) ≐ inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
               (flagStepWidthVal (stdFlag wF) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xF)) (Syn.shift i₀) ≐
                flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xG)) (var 0)))) := by
        ipra_enter [hj] with [hp1, hsumF1, hsumG1, hmiss_lw, hw]
          using [subst_lt, subst_canonPair_local, subst_flagStepWidthVal, subst_stdFlagData, subst_compSum_local]
        have hq := Prf.allE (var 0) hmiss_lw
        simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
          subst_pairT, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
        have hwf0 := stdFlag_stepWidth_eq hp1 hsumF1 hw.andE₁
        have hwg0 := stdFlag_stepWidth_eq hp1 hsumG1 hj
        let φ := (inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF) ≐
            inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
          (flagStepWidthVal (stdFlag wF) (Syn.shift p) (Syn.shift N)
              (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF)) (Syn.shift i₀) ≐
            flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N)
              (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG)) (var 0))
        refine .impI ?_
        have hhyp : (φ :: lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) ⊢[PRAAx] φ := Prf.hyp0
        have hi0_eq : (φ :: lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) ⊢[PRAAx]
            ap2 (Search.muF (Foundations.BoundedReflection.nB (noMatchBody lwF lwG)))
              (subst (fun i => var i.succ) r) (subst (fun i => var i.succ) zP) ≐ Syn.shift i₀ := by
          simp only [i₀, wit, Search.mu, Syn.shift, subst_ap2]; exact .eqRefl _
        have hwf1 := (hwf0.wk (ψ := φ))
        ipra_rw [hi0_eq] at hwf1 using [subst_flagStepWidthVal, subst_inst2]
        have hw_eq := hwf1.eqSymm.eqTrans (hhyp.andE₂.eqTrans (hwg0.wk (ψ := φ)))
        have hlw_eq := (labelWidthBody_at wF dHF (Syn.shift i₀) (Syn.shift xF) (Syn.shift zDF)).eqTrans
          ((congrPair hhyp.andE₁ hw_eq).eqTrans
            (labelWidthBody_at wG dHG (var 0) (Syn.shift xG) (Syn.shift zDG)).eqSymm)
        exact ((hq.impE hj).wk (ψ := φ)).impE hlw_eq
      have hz := inducedFlagPrimary_orthogonal_of_missing_pair hp1
        ((hFF.wk (ψ := r ≐ s)).wk (ψ := ψ1)) (hFG_r.wk (ψ := ψ1))
        ((hspF.wk (ψ := r ≐ s)).wk (ψ := ψ1)) hvpG.andE₂ hvpG.andE₁ hw.andE₁ hmiss_pair
      refine .orI₁ ?_
      ipra_rw [(hrs.wk (ψ := ψ1)).eqSymm] using [ZT.subst_eq, ZB.subst_sum, subst_pairT, subst_inducedFlagData]
      exact hz
  · exact .orI₁ (inducedFlagPrimary_orthogonal_of_ne_len hp.wk hFF.wk hFG.wk hsqfF.wk hsqfG.wk hspF.wk hspG.wk Prf.hyp0)


end LeanProofs.IPRA.Algebra.FiniteFields.StandardFlag
