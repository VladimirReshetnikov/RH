import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPairingEvaluation
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! # Left-translated flags, parabolically induced flag class functions & `GL_N(𝔽_p)` pairing

General finite-field linear-algebra module (`0` direct or transitive `GRH/` file imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) bridging the fixed-flag pairing dichotomy of
`FiniteFieldTwoFlagPairingEvaluation` (Wave 90) to parabolically induced class functions
summed over `GL_N(𝔽_p)`:

1. **Section 1 — Left-translated flags `transFlag F` under `GL_N(𝔽_p)`** (8 theorems):
   - `transFlag_isFlag`
   - `transFlag_dim_eq`
   - `transFlag_stepWidth_eq`
   - `transFlag_preserves_iff`
   - `transFlag_flagStab_eq`
   - `transFlag_eq_base_iff`
   - `transFlag_flagDiagBlock_conjugate`
   - `transFlag_flagPrimaryProd_eq`
2. **Section 2 — Matrix-group permutations & `inducedFlagPrimary`** (5 theorems):
   - `mulLeft_permutes`
   - `conj_permutes`
   - `inducedFlagPrimary_at_unit`
   - `inducedFlagPrimary_conjugate_eq`
   - `inducedFlagPrimary_zero_of_not_isGL`
3. **Section 3 — Exact `GL_N(𝔽_p)` inner product, missing-label orthogonality & squarefree self-norm** (3 theorems):
   - `inducedFlagPrimary_inner_eq_twoFlag_sum`
   - `inducedFlagPrimary_orthogonal_of_missing_label`
   - `inducedFlagPrimary_squarefree_self_norm_cleared` -/

set_option autoImplicit false

open private flagStabInd_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit
open private frameIndBody frameIndData frameIndBody_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockTriangular
open private conjEncBody_at conjDecBody_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
open private diagBlock_congr_all primaryValue_congr_all twoFlagPrimaryPairZB_val
  flagStepPrimaryZB_val flagStep_bounds flagBasis_spec_at
  flagBasis_prefix_col_in_subspace flagBasis_coord_lower_zero
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPrimaryPairing
open private twoFlagJointStabInd_cases indScaleZB_val
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation
open private maskedBlockUpperInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular

namespace LeanProofs.IPRA.Algebra.FiniteFields.InducedFlagFunctions

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry unit subst_unit unit_lt
   add subst_add add_lt
   mul subst_mul mul_unit unit_mul mul_eq mul_lt mul_at
   conjugate subst_conjugate conjugate_lt conjugate_inverse
   basisChange subst_basisChange basisChange_reverse
   frameTest subst_frameTest frameTest_of frameTest_cases
   frameInverse subst_frameInverse frameInverse_spec
   agree sameColumn ext dot)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (isSubspace subst_isSubspace isSubspace_zero isSubspace_add
   subOf subst_subOf subOf_at
   spansSubspace subst_spansSubspace spansSubspace_iff
   inFrameSpan subst_inFrameSpan inFrameSpan_iff_coord
   subspaceDim subst_subspaceDim subspaceBasis subst_subspaceBasis subspaceBasis_spec
   frame_dim_eq_of_spansSubspace colVec colVec_lt subspace_dim_le_of_subset)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag isFlag_subspace isFlag_step isFlag_zero isFlag_top isFlag_le
   preservesSubspace subst_preservesSubspace preservesSubspace_at preservesSubspace_unit
   preservesFlag subst_preservesFlag preservesFlag_at
   isFlag_dim_top entry_colVec_eq colVec_mul_eq flagBasisIter subst_flagBasisIter flagBasis_spec
   flag_stabilizer_entry_zero)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_of_left_inv isGL_unit isGL_mul isGL_conjugate_iff
   glCount_eq_glOrder)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (mbuData subst_mbuData)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (conjIndData subst_conjIndData conjEncBody conjDecBody
   conjugate_mul_compat
   twoFlagJointStabData subst_twoFlagJointStabData twoFlagJointStabInd
   twoFlagJointStabInd_eq_one_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagData subst_flagData flagStepWidth
   flagStabData subst_flagStabData flagStabInd
   flagStabInd_eq_one_iff flag_stabilizer_card flag_stabilizer_inv)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (diagBlock subst_diagBlock diagBlock_mul_of_blockUpper primary_conjugate_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
  (indScaleZB)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
  (flagStepWidthVal subst_flagStepWidthVal flagDiagBlock subst_flagDiagBlock
   flagStepPrimaryZB flagPrimaryProdData subst_flagPrimaryProdData flagPrimaryProd subst_flagPrimaryProd
   twoFlagPrimaryPairData subst_twoFlagPrimaryPairData twoFlagPrimaryPairZB)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization
  (clearFactor)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation
  (canonPair twoFlag_primary_pairing_dichotomy twoFlag_squarefree_self_pairing_dichotomy)
open LeanProofs.IPRA.Algebra.FiniteFields (primaryValue subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (compSum glOrder parabolicStabOrder)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis (twoFlagDimTable)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (unsplitRows unsplitCols labelCompat labelCompat_at rowMatchBody inst2_rowMatchBody
   unsplit_row_col_roundtrip)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius (zprod zprodF zprod_ext)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds signed_sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes subst_permutes)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInjective)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, matrix, and signed-sum helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem subst_frameIndData {k r : ℕ} (σ : Fin k → PTm r) (p N l : PTm k) :
    Syn.subst σ (frameIndData p N l) = frameIndData (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ l) := by
  simp [frameIndData, subst_pairT]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i : Fin k => var i.succ) t := rfl

private theorem subst_shift_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up (Syn.up σ))
      (Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) t)) =
      Syn.subst (fun i : Fin (r + 1) => var i.succ)
        (Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t)) := by
  change Syn.subst (Syn.up (Syn.up σ)) (Syn.shift (Syn.shift t)) =
    Syn.shift (Syn.shift (Syn.subst σ t))
  rw [Syn.subst_up_shift, Syn.subst_up_shift]

private theorem subst_inst_up_shift {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.up (Syn.inst t))
      (Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) u)) =
      Syn.subst (fun i : Fin k => var i.succ) u := by
  change Syn.subst (Syn.up (Syn.inst t)) (Syn.shift (Syn.shift u)) = Syn.shift u
  rw [Syn.subst_up_shift, Syn.subst_inst_shift]

private theorem subst_inst_up_shift_fun {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t)
      (Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))
        (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u)) =
      Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u := by
  change Syn.subst (Syn.inst t) (Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.shift u)) = Syn.shift u
  rw [Syn.subst_up_shift]
  exact Syn.subst_inst_shift t (Syn.shift u)

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem mat_mul_assoc {p : PTm n} (m l k t A B C : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m k t (mul p m l k A B) C ≐ mul p m l t A (mul p l k t B C) :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m l k t A B C h1

private theorem mat_mul_zero {p : PTm n} (m l k A : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k A zero ≐ zero :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero m l k A h1

private theorem mat_mul_add {p : PTm n} (m l k A B C : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k A (add p l k B C) ≐ add p m k (mul p m l k A B) (mul p m l k A C) :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add m l k A B C h1

private theorem add_monus_left_local (a w : PTm n) : Γ ⊢[PRAAx] monus (a + w) a ≐ w := by
  ipra_induct a using [PTm.subst_monus, PTm.subst_add]
  · exact (by ipra_rw [zero_add w] using [PTm.subst_monus]; exact monus_zero w)
  · ipra_step [ih] using [PTm.subst_monus, PTm.subst_add]
    exact (by ipra_rw [succ_add (var 0) (Syn.shift w)] using [PTm.subst_monus]; exact (succ_monus_succ _ _).eqTrans ih)

private theorem monus_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_monus]

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [h] using [subst_entry]

private theorem frameTest_congr_mat {p N M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p N N M₁ ≐ frameTest p N N M₂ := by
  ipra_rw [h] using [subst_frameTest]

private theorem conjSelf_congr_mat {p N M₁ M₂ A : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] conjugate p N (frameInverse p N N M₁) M₁ A ≐
      conjugate p N (frameInverse p N N M₂) M₂ A := by
  ipra_rw [h] using [subst_conjugate, subst_frameInverse]

private theorem mul_left_inv_vec {p N d H L B c v : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hHL : Γ ⊢[PRAAx] mul p N N N H L ≐ unit p N)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hBc : Γ ⊢[PRAAx] mul p N d one B c ≐ mul p N N one L v) :
    Γ ⊢[PRAAx] mul p N d one (mul p N N d H B) c ≐ v := by
  have ha := mat_mul_assoc N N d one H B c h1
  have hb := mul_eq p N N one (.eqRefl H) hBc
  have hc := (mat_mul_assoc N N N one H L v h1).eqSymm
  have hd := (mul_eq p N N one hHL (.eqRefl v)).eqTrans (unit_mul h2 hv)
  exact ha.eqTrans (hb.eqTrans (hc.eqTrans hd))

private theorem eq_one_zero_bot {t : PTm n} (φ : Fm PTm n)
    (h1 : Γ ⊢[PRAAx] t ≐ one) (h0 : Γ ⊢[PRAAx] t ≐ zero) : Γ ⊢[PRAAx] φ :=
  one_ne_zero φ (h1.eqSymm.eqTrans h0)

private theorem zt_mk_val_eq (v : ZT 2) (i x : PTm n) :
    (⟨v.pos, v.neg⟩ : ZB).val i x = v.subst ![i, x] := rfl

private theorem zb_val_congr_params (f : ZB) {i₁ i₂ x₁ x₂ : PTm n}
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] ZT.eq (f.val i₁ x₁) (f.val i₂ x₂) := by
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] inst2 f.pos i₁ x₁ ≐ inst2 f.pos i₂ x₂ := congrInst2 f.pos hi hx
  have h2 : Γ ⊢[PRAAx] inst2 f.neg i₁ x₁ ≐ inst2 f.neg i₂ x₂ := congrInst2 f.neg hi hx
  simp only [ZB.val, ZT.toZ, natEq h1, natEq h2]

private theorem zb_sum_congr_params (f : ZB) {N₁ N₂ x₁ x₂ : PTm n}
    (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N₁ x₁) (f.sum N₂ x₂) := by
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] (f.sum N₁ x₁).pos ≐ (f.sum N₂ x₂).pos := congrAp2 (sumF f.pos) hN hx
  have h2 : Γ ⊢[PRAAx] (f.sum N₁ x₁).neg ≐ (f.sum N₂ x₂).neg := congrAp2 (sumF f.neg) hN hx
  simp only [ZT.toZ, natEq h1, natEq h2]

private theorem flagPrimaryProd_congr_params (F dH : PTm 2)
    {p₁ p₂ N₁ N₂ r₁ r₂ zF₁ zF₂ A₁ A₂ zD₁ zD₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hzF : Γ ⊢[PRAAx] zF₁ ≐ zF₂)
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) (hzD : Γ ⊢[PRAAx] zD₁ ≐ zD₂) :
    Γ ⊢[PRAAx] ZT.eq (flagPrimaryProd F dH p₁ N₁ r₁ zF₁ A₁ zD₁)
      (flagPrimaryProd F dH p₂ N₂ r₂ zF₂ A₂ zD₂) := by
  unfold flagPrimaryProd
  apply ZT.derive
  have hdata : Γ ⊢[PRAAx] flagPrimaryProdData p₁ N₁ r₁ zF₁ A₁ zD₁ ≐
      flagPrimaryProdData p₂ N₂ r₂ zF₂ A₂ zD₂ :=
    congrPairT (congrPairT (congrPairT hp hN) (congrPairT hr hzF)) (congrPairT hA hzD)
  have h1 : Γ ⊢[PRAAx] (zprod (flagStepPrimaryZB F dH) r₁ (flagPrimaryProdData p₁ N₁ r₁ zF₁ A₁ zD₁)).pos ≐
      (zprod (flagStepPrimaryZB F dH) r₂ (flagPrimaryProdData p₂ N₂ r₂ zF₂ A₂ zD₂)).pos := by
    unfold zprod
    have hzp := congrAp2 (zprodF (flagStepPrimaryZB F dH)) hr hdata
    ipra_rw [hzp] using [subst_fstT]
  have h2 : Γ ⊢[PRAAx] (zprod (flagStepPrimaryZB F dH) r₁ (flagPrimaryProdData p₁ N₁ r₁ zF₁ A₁ zD₁)).neg ≐
      (zprod (flagStepPrimaryZB F dH) r₂ (flagPrimaryProdData p₂ N₂ r₂ zF₂ A₂ zD₂)).neg := by
    unfold zprod
    have hzp := congrAp2 (zprodF (flagStepPrimaryZB F dH)) hr hdata
    ipra_rw [hzp] using [subst_sndT]
  simp only [ZT.toZ, natEq h1, natEq h2]

private theorem congrPairT {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem congr_flagDiagBlock {F : PTm 2} {p N r zF i A₁ A₂ : PTm n}
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] flagDiagBlock F p N r zF i A₁ ≐ flagDiagBlock F p N r zF i A₂ := by
  ipra_rw [hA] using [subst_flagDiagBlock]

private theorem zt_subst_pos {k r : ℕ} (σ : Fin k → PTm r) (a : ZT k) :
    (a.subst σ).pos = Syn.subst σ a.pos := rfl

private theorem zt_subst_neg {k r : ℕ} (σ : Fin k → PTm r) (a : ZT k) :
    (a.subst σ).neg = Syn.subst σ a.neg := rfl

private theorem congr_flagPrimaryProd {F dH : PTm 2} {p N r zF A₁ A₂ zD : PTm n}
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] ZT.eq (flagPrimaryProd F dH p N r zF A₁ zD) (flagPrimaryProd F dH p N r zF A₂ zD) := by
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] (flagPrimaryProd F dH p N r zF A₁ zD).pos ≐
      (flagPrimaryProd F dH p N r zF A₂ zD).pos := by
    ipra_rw [hA] using [zt_subst_pos, subst_flagPrimaryProd]
  have h2 : Γ ⊢[PRAAx] (flagPrimaryProd F dH p N r zF A₁ zD).neg ≐
      (flagPrimaryProd F dH p N r zF A₂ zD).neg := by
    ipra_rw [hA] using [zt_subst_neg, subst_flagPrimaryProd]
  simp only [ZT.toZ, natEq h1, natEq h2]

private theorem zt_eq_refl {a : ZT n} : Γ ⊢[PRAAx] ZT.eq a a := by
  apply ZT.derive; rfl

private theorem zt_eq_symm {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) : Γ ⊢[PRAAx] ZT.eq b a := by
  apply ZT.derive; exact (ZT.toZ_eq h).symm

private theorem zt_eq_trans {a b c : ZT n}
    (h₁ : Γ ⊢[PRAAx] ZT.eq a b) (h₂ : Γ ⊢[PRAAx] ZT.eq b c) : Γ ⊢[PRAAx] ZT.eq a c := by
  apply ZT.derive; exact (ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂)

private theorem zt_ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) := by
  apply ZT.derive; simp only [ZT.ofNat, ZT.toZ, natEq h]

private theorem zt_mul_congr {a₁ a₂ b₁ b₂ : ZT n}
    (ha : Γ ⊢[PRAAx] ZT.eq a₁ a₂) (hb : Γ ⊢[PRAAx] ZT.eq b₁ b₂) :
    Γ ⊢[PRAAx] ZT.eq (a₁ * b₁) (a₂ * b₂) := by
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_eq ha, ZT.toZ_eq hb]

private theorem zt_eq_wk {ψ : Fm PTm n} {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    ψ :: Γ ⊢[PRAAx] ZT.eq a b := by
  exact h.wk

private theorem zt_eq_zero_mul_left (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero * a) (ZT.ofNat zero) := by
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring

private theorem zt_eq_mul_zero_right (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (a * ZT.ofNat zero) (ZT.ofNat zero) := by
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring

private theorem zt_eq_one_mul_left (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * a) a := by
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one]; ring

private theorem zb_val_mk_eq (pbody nbody : PTm 2) (k x : PTm n) :
    (⟨pbody, nbody⟩ : ZB).val k x = ⟨inst2 pbody k x, inst2 nbody k x⟩ := rfl

private theorem embeds_of_permutes {p q : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] embeds p q N N z := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_permutes]
  ipra_scope i sh Δ shifting [N, z]
  have h1 := Prf.allE i h.andE₁
  simp only [Fm.subst_imp, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
    shift_eq_subst, subst_inst_shift_raw] at h1
  have h2 := Prf.allE i h.andE₂.andE₂.andE₁
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
    shift_eq_subst, subst_inst_shift_raw] at h2
  exact .andI (h1.impE (by dsimp only [i, sh, Syn.shift] at hi ⊢; exact hi))
    (h2.impE (by dsimp only [i, sh, Syn.shift] at hi ⊢; exact hi))

private theorem isGL_basisChange {p N A : PTm n} (_hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] basisChange p N A (frameInverse p N N A) :=
  let h := frameInverse_spec hA.andE₂
  .andI hA.andE₁ (.andI h.andE₁ h.andE₂)

private theorem mul_inv_unique {p N A B C : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hC : Γ ⊢[PRAAx] lt C (size p N N))
    (hAB : Γ ⊢[PRAAx] mul p N N N A B ≐ unit p N)
    (hBC : Γ ⊢[PRAAx] mul p N N N B C ≐ unit p N) :
    Γ ⊢[PRAAx] A ≐ C := by
  have h1 := le_trans Common.one_le_two hp
  exact (mul_unit hp hA).eqSymm.eqTrans
    ((mul_eq p N N N (.eqRefl A) hBC.eqSymm).eqTrans
      ((mat_mul_assoc N N N N A B C h1).eqSymm.eqTrans
        ((mul_eq p N N N hAB (.eqRefl C)).eqTrans (unit_mul hp hC))))

/-- Inverse of a product in `GL_N(𝔽_p)`: `(g H)⁻¹ = H⁻¹ g⁻¹`. -/
private theorem frameInverse_mul {p N g H : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] isGL p N g) (hH : Γ ⊢[PRAAx] isGL p N H) :
    Γ ⊢[PRAAx] frameInverse p N N (mul p N N N g H) ≐
      mul p N N N (frameInverse p N N H) (frameInverse p N N g) := by
  have h1 := le_trans Common.one_le_two hp
  have hbcg := isGL_basisChange hp hg
  have hbcH := isGL_basisChange hp hH
  have hgH := isGL_mul hp hg hH
  have hinv_gH := frameInverse_spec hgH.andE₂
  have hL_lt : Γ ⊢[PRAAx] lt (mul p N N N (frameInverse p N N H) (frameInverse p N N g)) (size p N N) :=
    mul_lt N N N _ _ h1
  have hprod_R : Γ ⊢[PRAAx]
      mul p N N N (mul p N N N (frameInverse p N N H) (frameInverse p N N g)) (mul p N N N g H) ≐ unit p N := by
    have ha := mat_mul_assoc N N N N (frameInverse p N N H) (frameInverse p N N g) (mul p N N N g H) h1
    have hb := (mat_mul_assoc N N N N (frameInverse p N N g) g H h1).eqSymm
    have hc := (mul_eq p N N N hbcg.andE₂.andE₂ (.eqRefl H)).eqTrans (unit_mul hp hH.andE₁)
    exact ha.eqTrans ((mul_eq p N N N (.eqRefl _) (hb.eqTrans hc)).eqTrans hbcH.andE₂.andE₂)
  have hL_eq : Γ ⊢[PRAAx]
      mul p N N N (mul p N N N g H) (mul p N N N (frameInverse p N N H) (frameInverse p N N g)) ≐ unit p N := by
    have ha := mat_mul_assoc N N N N g H (mul p N N N (frameInverse p N N H) (frameInverse p N N g)) h1
    have hb := (mat_mul_assoc N N N N H (frameInverse p N N H) (frameInverse p N N g) h1).eqSymm
    have hc := (mul_eq p N N N (basisChange_reverse hp hbcH) (.eqRefl _)).eqTrans (unit_mul hp hbcg.andE₂.andE₁)
    exact ha.eqTrans ((mul_eq p N N N (.eqRefl _) (hb.eqTrans hc)).eqTrans (basisChange_reverse hp hbcg))
  exact mul_inv_unique hp hinv_gH.andE₁ hL_lt hinv_gH.andE₂ hL_eq

private theorem flagStabInd_cases (F : PTm 2) (p N s z A : PTm n) :
    Γ ⊢[PRAAx] (inst2 (flagStabInd F) A (flagStabData p N s z) ≐ zero) ⋎
      (inst2 (flagStabInd F) A (flagStabData p N s z) ≐ one) := by
  have hat := flagStabInd_at (Γ := Γ) F p N s z A
  refine .orE (frameTest_cases p N N A) ?_ ?_
  · exact .orI₁ (hat.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · have hm := maskedBlockUpperInd_cases (Γ := (frameTest p N N A ≐ one) :: Γ) (flagStepWidth F) (one : PTm 2)
      p s (flagData p N z) zero
      (conjugate p N (frameInverse p N N (sndT (flagBasisIter F p N z s)))
        (sndT (flagBasisIter F p N z s)) A)
    have hat1 := hat.wk (ψ := frameTest p N N A ≐ one)
    refine .orE hm ?_ ?_
    · exact .orI₁ (hat1.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one)))
    · exact .orI₂ (hat1.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)))

private theorem frameTest_zb_sum_eq_glOrder (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq ((⟨frameIndBody, (zero : PTm 2)⟩ : ZB).sum (size p N N) (frameIndData p N N))
      (ZT.ofNat (glOrder p N)) := by
  apply ZT.derive
  have hz : Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) (size p N N) (frameIndData p N N) ≐ zero := by
    refine (sum_const_of (zero : PTm 2) (size p N N) zero (frameIndData p N N) ?_).eqTrans (mul_zero _)
    ipra_enter [_hi]; simp only [inst2_unfold, PTm.subst_zero]; exact .eqRefl zero
  have hgl : Γ ⊢[PRAAx] ap2 (sumF frameIndBody) (size p N N) (frameIndData p N N) ≐ glOrder p N :=
    glCount_eq_glOrder p N hp
  rw [ZB.toZ_sum]
  simp only [natEq hgl, natEq hz, ZT.toZ_ofNat, Q.mk_zero, map_zero, sub_zero]

private theorem zb_sum_flagStabInd_eq_rank (F : PTm 2) (p N r zF : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((⟨flagStabInd F, (zero : PTm 2)⟩ : ZB).sum (size p N N) (flagStabData p N r zF))
      (ZT.ofNat (rank (flagStabInd F) (size p N N) (flagStabData p N r zF))) := by
  apply ZT.derive
  have hz : Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) (size p N N) (flagStabData p N r zF) ≐ zero := by
    refine (sum_const_of (zero : PTm 2) (size p N N) zero (flagStabData p N r zF) ?_).eqTrans (mul_zero _)
    ipra_enter [_hi]; simp only [inst2_unfold, PTm.subst_zero]; exact .eqRefl zero
  have hpos : Γ ⊢[PRAAx] ap2 (sumF (flagStabInd F)) (size p N N) (flagStabData p N r zF) ≐
      rank (flagStabInd F) (size p N N) (flagStabData p N r zF) := by
    refine sum_congr_bounded (flagStabInd F) (sgB (flagStabInd F)) _ _ (size p N N) ?_
    ipra_enter [_hA] using [subst_lt, subst_inst2]
    rw [inst2_sgB]
    refine .orE (flagStabInd_cases F (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (var 0)) ?_ ?_
    · exact Prf.hyp0.eqTrans ((Common.congrSg Prf.hyp0).eqTrans sg_zero).eqSymm
    · exact Prf.hyp0.eqTrans ((Common.congrSg Prf.hyp0).eqTrans (sg_succ zero)).eqSymm
  rw [ZB.toZ_sum]
  simp only [natEq hpos, natEq hz, ZT.toZ_ofNat, Q.mk_zero, map_zero, sub_zero]

/-! ## Section 1 — Left-translated flags `transFlag F` under `GL_N(𝔽_p)` (8 theorems) -/

/-- Packed parameter `⟨⟨p, N⟩, ⟨H, z⟩⟩` for a left-translated flag `H · F`. -/
def transFlagData (p N H z : PTm n) : PTm n :=
  pairT (pairT p N) (pairT H z)

ipra_subst transFlagData

/-- Left-translated flag predicate `(H · F)_k = {v ∈ 𝔽_p^N : H⁻¹ v ∈ F_k}` under parameter
`pairT k (transFlagData p N H z)`. -/
def transFlag (F : PTm 2) : PTm 2 :=
  let v := var 0
  let k := fstT (var 1)
  let td := sndT (var 1)
  let p := fstT (fstT td)
  let N := sndT (fstT td)
  let H := fstT (sndT td)
  let z := sndT (sndT td)
  let L := frameInverse p N N H
  inst2 F (mul p N N one L v) (pairT k z)

private theorem transFlag_at (F : PTm 2) (p N H z k v : PTm n) :
    Γ ⊢[PRAAx] inst2 (transFlag F) v (pairT k (transFlagData p N H z)) ≐
      inst2 F (mul p N N one (frameInverse p N N H) v) (pairT k z) := by
  have heq : inst2 (transFlag F) v (pairT k (transFlagData p N H z)) =
      inst2 F (mul (fstT (fstT (sndT (pairT k (transFlagData p N H z)))))
          (sndT (fstT (sndT (pairT k (transFlagData p N H z)))))
          (sndT (fstT (sndT (pairT k (transFlagData p N H z)))))
          one
          (frameInverse (fstT (fstT (sndT (pairT k (transFlagData p N H z)))))
            (sndT (fstT (sndT (pairT k (transFlagData p N H z)))))
            (sndT (fstT (sndT (pairT k (transFlagData p N H z)))))
            (fstT (sndT (sndT (pairT k (transFlagData p N H z))))))
          v)
        (pairT (fstT (pairT k (transFlagData p N H z)))
          (sndT (sndT (sndT (pairT k (transFlagData p N H z)))))) := by
    rw [inst2_unfold]
    simp only [transFlag, subst_inst2, subst_mul, subst_frameInverse, subst_pairT,
      subst_fstT, subst_sndT, subst_one_local, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hp : Γ ⊢[PRAAx] fstT (fstT (sndT (pairT k (transFlagData p N H z)))) ≐ p := by
    ipra_eval [transFlagData]
  have hN : Γ ⊢[PRAAx] sndT (fstT (sndT (pairT k (transFlagData p N H z)))) ≐ N := by
    ipra_eval [transFlagData]
  have hH : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT k (transFlagData p N H z)))) ≐ H := by
    ipra_eval [transFlagData]
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT k (transFlagData p N H z)))) ≐ z := by
    ipra_eval [transFlagData]
  have hk : Γ ⊢[PRAAx] fstT (pairT k (transFlagData p N H z)) ≐ k := fst_pair _ _
  ipra_rw [hp, hN, hH, hz, hk] using [subst_inst2, subst_mul, subst_frameInverse, subst_pairT]

private theorem transFlag_mem_iff {F : PTm 2} {p N H z k v : PTm n} :
    (Γ ⊢[PRAAx] neg (inst2 (transFlag F) v (pairT k (transFlagData p N H z)) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 F (mul p N N one (frameInverse p N N H) v) (pairT k z) ≐ zero)) :=
  ⟨fun h => .impI (h.wk.impE ((transFlag_at (Γ := _) F p N H z k v).wk.eqTrans Prf.hyp0)),
   fun h => .impI (h.wk.impE ((transFlag_at (Γ := _) F p N H z k v).wk.eqSymm.eqTrans Prf.hyp0))⟩

/-- 1. Translating a flag `F` by `H ∈ GL_N(𝔽_p)` produces a valid flag `H · F`. -/
theorem transFlag_isFlag {F : PTm 2} {p N r H z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) :
    Γ ⊢[PRAAx] isFlag (transFlag F) p N r (transFlagData p N H z) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcH := isGL_basisChange h2 hH
  have hsub : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift r) ⟶
      isSubspace (transFlag F) (Syn.shift p) (Syn.shift N)
        (pairT (var 0) (Syn.shift (transFlagData p N H z)))) := by
    ipra_enter [hk] with [h1, hF] using [subst_le, subst_isSubspace, subst_pairT, subst_transFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let L1 := frameInverse p1 N1 N1 H1; let k : PTm (n + 1) := var 0
    have hFk := isFlag_subspace hF hk
    refine .andI ?_ ?_
    · have hat := transFlag_at (Γ := le k (Syn.shift r) :: Γ.map Fm.shift) F p1 N1 H1 z1 k zero
      have hL0 : _ ⊢[PRAAx] mul p1 N1 N1 one L1 zero ≐ zero := mat_mul_zero N1 N1 one L1 h1
      have hcongr : _ ⊢[PRAAx] inst2 (transFlag F) zero (pairT k (transFlagData p1 N1 H1 z1)) ≐
          inst2 F zero (pairT k z1) :=
        hat.eqTrans (by ipra_rw [hL0] using [subst_inst2])
      exact .impI ((isSubspace_zero hFk).wk.impE (hcongr.wk.eqSymm.eqTrans Prf.hyp0))
    · ipra_enter [hu, hmu, hv, hmv] with [h1, hFk]
        using [subst_lt, subst_size, subst_inst2, subst_add, subst_pairT, subst_transFlagData]
      let p3 := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p1)
      let N3 := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N1)
      let H3 := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) H1)
      let z3 := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z1)
      let k3 := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) k)
      let L3 := frameInverse p3 N3 N3 H3
      let u : PTm (n + 3) := var 1; let v : PTm (n + 3) := var 0
      have hu_mem := transFlag_mem_iff.mp hmu
      have hv_mem := transFlag_mem_iff.mp hmv
      have hadd_mem := isSubspace_add hFk
        (mul_lt N3 N3 one L3 u h1) hu_mem (mul_lt N3 N3 one L3 v h1) hv_mem
      have hlin := mat_mul_add N3 N3 one L3 u v h1
      have hcongr : _ ⊢[PRAAx]
          inst2 (transFlag F) (add p3 N3 one u v) (pairT k3 (transFlagData p3 N3 H3 z3)) ≐
          inst2 F (add p3 N3 one (mul p3 N3 N3 one L3 u) (mul p3 N3 N3 one L3 v)) (pairT k3 z3) :=
        (transFlag_at F p3 N3 H3 z3 k3 (add p3 N3 one u v)).eqTrans
          (by ipra_rw [hlin] using [subst_inst2])
      exact .impI (hadd_mem.wk.impE (hcongr.wk.eqSymm.eqTrans Prf.hyp0))
  have hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      subOf (transFlag F) (transFlag F) (Syn.shift p) (Syn.shift N)
        (pairT (var 0) (Syn.shift (transFlagData p N H z)))
        (pairT (succ (var 0)) (Syn.shift (transFlagData p N H z)))) := by
    ipra_enter [hk] with [h1, hF] using [subst_lt, subst_subOf, subst_pairT, subst_transFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let L1 := frameInverse p1 N1 N1 H1; let k : PTm (n + 1) := var 0
    have hst := isFlag_step hF hk
    unfold subOf
    ipra_enter [hv, hm] with [h1, hst]
      using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_transFlagData]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let H2 := Syn.shift H1; let z2 := Syn.shift z1
    let k2 := Syn.shift k; let L2 := frameInverse p2 N2 N2 H2; let v : PTm (n + 2) := var 0
    have hm1 := transFlag_mem_iff.mp hm
    have hm2 := subOf_at hst (mul_lt N2 N2 one L2 v h1) hm1
    exact .impI (hm2.wk.impE ((transFlag_at F p2 N2 H2 z2 (succ k2) v).wk.eqSymm.eqTrans Prf.hyp0))
  have hzero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (transFlag F) (var 0) (pairT zero (Syn.shift (transFlagData p N H z))) ≐ zero) ⟶
      var 0 ≐ zero) := by
    ipra_enter [hv, hm] with [h2, h1, hF, hbcH]
      using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_transFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let L1 := frameInverse p1 N1 N1 H1; let v : PTm (n + 1) := var 0
    have hm1 := transFlag_mem_iff.mp hm
    have hLv0 := isFlag_zero hF (mul_lt N1 N1 one L1 v h1) hm1
    have hHL := basisChange_reverse h2 hbcH
    have hv_eq : _ ⊢[PRAAx] v ≐ mul p1 N1 N1 one H1 (mul p1 N1 N1 one L1 v) :=
      (unit_mul h2 hv).eqSymm.eqTrans
        ((mul_eq p1 N1 N1 one hHL.eqSymm (.eqRefl v)).eqTrans
          (mat_mul_assoc N1 N1 N1 one H1 L1 v h1))
    exact hv_eq.eqTrans ((mul_eq p1 N1 N1 one (.eqRefl H1) hLv0).eqTrans (mat_mul_zero N1 N1 one H1 h1))
  have htop : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (transFlag F) (var 0) (pairT (Syn.shift r) (Syn.shift (transFlagData p N H z))) ≐ zero)) := by
    ipra_enter [hv] with [h1, hF]
      using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_transFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let r1 := Syn.shift r; let L1 := frameInverse p1 N1 N1 H1; let v : PTm (n + 1) := var 0
    have hm := isFlag_top hF (mul_lt N1 N1 one L1 v h1)
    exact .impI (hm.wk.impE ((transFlag_at F p1 N1 H1 z1 r1 v).wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI hsub (.andI hstep (.andI hzero htop))

/-- 2. Left translation by `H ∈ GL_N(𝔽_p)` preserves every subspace dimension of a flag. -/
theorem transFlag_dim_eq {F : PTm 2} {p N r H z k : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (hk : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] subspaceDim (transFlag F) p N (pairT k (transFlagData p N H z)) ≐
      subspaceDim F p N (pairT k z) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcH := isGL_basisChange h2 hH
  have hHL := basisChange_reverse h2 hbcH
  have hTF := transFlag_isFlag hp hF hH
  have hFk := isFlag_subspace hF hk
  have hTFk := isFlag_subspace hTF hk
  have hbF := subspaceBasis_spec hp hFk
  have hbTF := subspaceBasis_spec hp hTFk
  let d := subspaceDim F p N (pairT k z)
  let B := subspaceBasis F p N (pairT k z)
  let L := frameInverse p N N H
  let B' := mul p N N d H B
  let Linv' := mul p d N N (frameInverse p N d B) L
  have hB_inv := frameInverse_spec hbF.andE₂.andE₂.andE₁
  have hB'_lt : Γ ⊢[PRAAx] lt B' (size p N d) := mul_lt N N d H B h1
  have hLinv'_lt : Γ ⊢[PRAAx] lt Linv' (size p d N) := mul_lt d N N _ L h1
  have hft' : Γ ⊢[PRAAx] frameTest p N d B' ≐ one := by
    refine frameTest_of hLinv'_lt ?_
    have ha := mat_mul_assoc d N N d (frameInverse p N d B) L (mul p N N d H B) h1
    have hb := (mat_mul_assoc N N N d L H B h1).eqSymm
    have hc := (mul_eq p N N d hbcH.andE₂.andE₂ (.eqRefl B)).eqTrans (unit_mul h2 hbF.andE₂.andE₁)
    exact ha.eqTrans ((mul_eq p d N d (.eqRefl _) (hb.eqTrans hc)).eqTrans hB_inv.andE₂)
  have hsp' : Γ ⊢[PRAAx] spansSubspace (transFlag F) p N d B' (pairT k (transFlagData p N H z)) := by
    unfold spansSubspace
    dsimp only [d, B, B', L] at hB'_lt hft' hbcH hHL hbF ⊢
    ipra_enter [hv] with [h2, h1, hbcH, hHL, hbF, hB'_lt, hft']
      using [subst_lt, subst_le, subst_size, subst_inst2, subst_inFrameSpan, subst_pairT,
             subst_transFlagData, subst_mul, subst_frameTest, subst_spansSubspace,
             subst_basisChange, subst_frameInverse, subst_unit, subst_subspaceDim, subst_subspaceBasis]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let k1 := Syn.shift k; let d1 := subspaceDim F p1 N1 (pairT k1 z1); let B1 := subspaceBasis F p1 N1 (pairT k1 z1)
    let L1 := frameInverse p1 N1 N1 H1; let B1' := mul p1 N1 N1 d1 H1 B1
    let v : PTm (n + 1) := var 0
    have hLv_lt := mul_lt N1 N1 one L1 v h1
    have hspF := spansSubspace_iff hbF.andE₂.andE₂.andE₂.andE₂ hLv_lt
    have hinF := inFrameSpan_iff_coord h2 hbF.andE₂.andE₁ hbF.andE₂.andE₂.andE₁ hLv_lt
    have hinTF := inFrameSpan_iff_coord h2 hB'_lt hft' hv
    refine .andI ?_ ?_
    · refine .impI ?_
      let Δv := lt v (size p1 N1 one) :: Γ.map Fm.shift
      have hmem0 : neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero) :: Δv ⊢[PRAAx]
          neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero) := Prf.hyp0
      have hmF := transFlag_mem_iff.mp hmem0
      have hbF1 := hbF.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have hLv1 := hLv_lt.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have h2_1 := h2.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have ⟨c, hc_lt, hBc⟩ := (inFrameSpan_iff_coord h2_1 hbF1.andE₂.andE₁ hbF1.andE₂.andE₂.andE₁ hLv1).mp
        ((spansSubspace_iff hbF1.andE₂.andE₂.andE₂.andE₂ hLv1).mp hmF)
      let Δv1 := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero) :: Δv
      have h1_1 := h1.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have hHL1 := hHL.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have hv1 := hv.wk (ψ := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero))
      have hv_eq : Δv1 ⊢[PRAAx] mul p1 N1 d1 one B1' c ≐ v :=
        mul_left_inv_vec h2_1 h1_1 hHL1 hv1 hBc
      exact (inFrameSpan_iff_coord h2.wk hB'_lt.wk hft'.wk hv.wk).mpr ⟨c, hc_lt, hv_eq⟩
    · refine .impI ?_
      let Δv := lt v (size p1 N1 one) :: Γ.map Fm.shift
      let Δv1 := inFrameSpan p1 N1 d1 B1' v :: Δv
      have ⟨c, hc_lt, hB'c⟩ := (inFrameSpan_iff_coord h2.wk hB'_lt.wk hft'.wk hv.wk).mp Prf.hyp0
      have hBc : Δv1 ⊢[PRAAx] mul p1 N1 d1 one B1 c ≐ mul p1 N1 N1 one L1 v := by
        have ha : Δv1 ⊢[PRAAx] mul p1 N1 N1 one L1 (mul p1 N1 d1 one B1' c) ≐ mul p1 N1 N1 one L1 v :=
          mul_eq p1 N1 N1 one (.eqRefl L1) hB'c
        have hb := (mat_mul_assoc (Γ := Δv1) N1 N1 d1 one L1 (mul p1 N1 N1 d1 H1 B1) c h1.wk).eqSymm
        have hc := (mat_mul_assoc (Γ := Δv1) N1 N1 N1 d1 L1 H1 B1 h1.wk).eqSymm
        have hLH : Δv1 ⊢[PRAAx] mul p1 N1 N1 N1 L1 H1 ≐ unit p1 N1 := hbcH.wk.andE₂.andE₂
        have hBlt : Δv1 ⊢[PRAAx] lt B1 (size p1 N1 d1) := hbF.wk.andE₂.andE₁
        have hd : Δv1 ⊢[PRAAx] mul p1 N1 N1 d1 (mul p1 N1 N1 N1 L1 H1) B1 ≐ B1 :=
          (mul_eq p1 N1 N1 d1 hLH (.eqRefl B1)).eqTrans (unit_mul h2.wk hBlt)
        exact ((mul_eq p1 N1 d1 one hd (.eqRefl c)).eqSymm.eqTrans
          ((mul_eq p1 N1 d1 one hc.eqSymm (.eqRefl c)).eqTrans (hb.eqSymm.eqTrans ha)))
      have hmF := (spansSubspace_iff hbF.wk.andE₂.andE₂.andE₂.andE₂ hLv_lt.wk).mpr
        ((inFrameSpan_iff_coord h2.wk hbF.wk.andE₂.andE₁ hbF.wk.andE₂.andE₂.andE₁ hLv_lt.wk).mpr ⟨c, hc_lt, hBc⟩)
      exact transFlag_mem_iff.mpr hmF
  exact frame_dim_eq_of_spansSubspace h2
    hbTF.andE₂.andE₁ hbTF.andE₂.andE₂.andE₁ hbTF.andE₂.andE₂.andE₂.andE₂
    hB'_lt hft' hsp'

/-- 3. Left translation by `H ∈ GL_N(𝔽_p)` preserves every flag step width. -/
theorem transFlag_stepWidth_eq {F : PTm 2} {p N r H z i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] flagStepWidthVal (transFlag F) p N (transFlagData p N H z) i ≐
      flagStepWidthVal F p N z i := by
  have hd0 := transFlag_dim_eq hp hF hH (le_of_lt hi)
  have hd1 := transFlag_dim_eq hp hF hH hi
  have hat1 := ParabolicOrbit.flagStepWidth_at (Γ := Γ) (transFlag F) p N (transFlagData p N H z) i
  have hat2 := ParabolicOrbit.flagStepWidth_at (Γ := Γ) F p N z i
  exact hat1.eqTrans ((monus_congr hd1 hd0).eqTrans hat2.eqSymm)

private theorem transFlag_compSum_eq {F : PTm 2} {p N r H z t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (ht : Γ ⊢[PRAAx] le t r) :
    Γ ⊢[PRAAx] compSum (flagStepWidth (transFlag F)) t (flagData p N (transFlagData p N H z)) ≐
      compSum (flagStepWidth F) t (flagData p N z) := by
  refine sum_congr_bounded (flagStepWidth (transFlag F)) (flagStepWidth F) _ _ t ?_
  ipra_enter [hi] with [hp, hF, hH, ht] using [subst_lt, subst_inst2, subst_flagData, subst_transFlagData]
  exact transFlag_stepWidth_eq hp hF hH (lt_of_lt_of_le hi ht)

private theorem mul_L_A_H_eq {p N L A H u : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p N N one L (mul p N N one A (mul p N N one H u)) ≐
      mul p N N one (conjugate p N L H A) u := by
  unfold conjugate
  exact (mat_mul_assoc N N N one L A (mul p N N one H u) h1).eqSymm.eqTrans
    (mat_mul_assoc N N N one (mul p N N N L A) H u h1).eqSymm

/-- 4. `A` preserves `H · F` iff `H⁻¹ A H` preserves `F`. -/
theorem transFlag_preserves_iff {F : PTm 2} {p N r H z A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (_hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (_hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] preservesFlag (transFlag F) p N r A (transFlagData p N H z)) ↔
    (Γ ⊢[PRAAx] preservesFlag F p N r (conjugate p N (frameInverse p N N H) H A) z) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcH := isGL_basisChange h2 hH
  have hHL := basisChange_reverse h2 hbcH
  let L := frameInverse p N N H
  constructor
  · intro hpres
    unfold preservesFlag
    ipra_enter [hk] with [h2, h1, hbcH, hpres]
      using [subst_le, subst_preservesSubspace, subst_conjugate, subst_frameInverse, subst_pairT]
    unfold preservesSubspace
    ipra_enter [hu, hmu] with [h2, h1, hbcH, hpres, hk]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_conjugate, subst_frameInverse, subst_pairT]
    let p1 := Syn.subst (fun i => var i.succ) (Syn.shift p)
    let N1 := Syn.subst (fun i => var i.succ) (Syn.shift N)
    let H1 := Syn.subst (fun i => var i.succ) (Syn.shift H)
    let z1 := Syn.subst (fun i => var i.succ) (Syn.shift z)
    let A1 := Syn.subst (fun i => var i.succ) (Syn.shift A)
    let k1 : PTm (n + 2) := var 1
    let L1 := frameInverse p1 N1 N1 H1; let u : PTm (n + 2) := var 0
    have hHu_lt := mul_lt N1 N1 one H1 u h1
    have hLHu : _ ⊢[PRAAx] mul p1 N1 N1 one L1 (mul p1 N1 N1 one H1 u) ≐ u :=
      (mat_mul_assoc N1 N1 N1 one L1 H1 u h1).eqSymm.eqTrans
        ((mul_eq p1 N1 N1 one hbcH.andE₂.andE₂ (.eqRefl u)).eqTrans (unit_mul h2 hu))
    have hHu_mem : _ ⊢[PRAAx] neg (inst2 (transFlag F) (mul p1 N1 N1 one H1 u) (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero) :=
      transFlag_mem_iff.mpr (.impI (hmu.wk.impE ((congrInst2 F hLHu.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0)))
    have hAHu_mem := TwoFlagBruhat.preservesSubspace_at (preservesFlag_at hpres hk) hHu_lt hHu_mem
    have hconj_eq := mul_L_A_H_eq (p := p1) (N := N1) (L := L1) (A := A1) (H := H1) (u := u) h1
    exact .impI ((transFlag_mem_iff.mp hAHu_mem).wk.impE ((congrInst2 F hconj_eq.wk (.eqRefl (pairT k1 z1))).eqTrans Prf.hyp0))
  · intro hpres
    unfold preservesFlag
    ipra_enter [hk] with [h2, h1, hbcH, hHL, hpres]
      using [subst_le, subst_preservesSubspace, subst_pairT, subst_transFlagData]
    unfold preservesSubspace
    ipra_enter [hv, hmv] with [h2, h1, hbcH, hHL, hpres, hk]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_pairT, subst_transFlagData]
    let p1 := Syn.subst (fun i => var i.succ) (Syn.shift p)
    let N1 := Syn.subst (fun i => var i.succ) (Syn.shift N)
    let H1 := Syn.subst (fun i => var i.succ) (Syn.shift H)
    let z1 := Syn.subst (fun i => var i.succ) (Syn.shift z)
    let A1 := Syn.subst (fun i => var i.succ) (Syn.shift A)
    let k1 : PTm (n + 2) := var 1
    let L1 := frameInverse p1 N1 N1 H1; let v : PTm (n + 2) := var 0
    have hLv_lt := mul_lt N1 N1 one L1 v h1
    have hLv_mem := transFlag_mem_iff.mp hmv
    have hcm := TwoFlagBruhat.preservesSubspace_at (preservesFlag_at hpres hk) hLv_lt hLv_mem
    let Δv := neg (inst2 (transFlag F) v (pairT k1 (transFlagData p1 N1 H1 z1)) ≐ zero) :: lt v (size p1 N1 one) :: le k1 (Syn.subst (fun i => var i.succ) (Syn.shift r)) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hconj_eq : Δv ⊢[PRAAx] mul p1 N1 N1 one (conjugate p1 N1 L1 H1 A1) (mul p1 N1 N1 one L1 v) ≐
        mul p1 N1 N1 one L1 (mul p1 N1 N1 one A1 v) := by
      unfold conjugate
      have ha := mat_mul_assoc N1 N1 N1 one (mul p1 N1 N1 N1 L1 A1) H1 (mul p1 N1 N1 one L1 v) h1
      have hb := (mat_mul_assoc N1 N1 N1 one H1 L1 v h1).eqSymm
      have hc := (mul_eq p1 N1 N1 one hHL (.eqRefl v)).eqTrans (unit_mul h2 hv)
      exact ha.eqTrans ((mul_eq p1 N1 N1 one (.eqRefl _) (hb.eqTrans hc)).eqTrans
        (mat_mul_assoc N1 N1 N1 one L1 A1 v h1))
    exact transFlag_mem_iff.mpr (.impI (hcm.wk.impE ((congrInst2 F hconj_eq.wk (.eqRefl (pairT k1 z1))).eqTrans Prf.hyp0)))

/-- 5. Indicator equivalence `flagStabInd (H · F) A = flagStabInd F (H⁻¹ A H)`. -/
theorem transFlag_flagStab_eq {F : PTm 2} {p N r H z A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx]
      inst2 (flagStabInd (transFlag F)) A (flagStabData p N r (transFlagData p N H z)) ≐
      inst2 (flagStabInd F) (conjugate p N (frameInverse p N N H) H A) (flagStabData p N r z) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcH := isGL_basisChange h2 hH
  have hTF := transFlag_isFlag hp hF hH
  have hB_lt : Γ ⊢[PRAAx] lt (conjugate p N (frameInverse p N N H) H A) (size p N N) :=
    conjugate_lt N _ _ _ h1
  have hiff : ∀ {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] prime p) → (Δ ⊢[PRAAx] isFlag F p N r z) →
      (Δ ⊢[PRAAx] isFlag (transFlag F) p N r (transFlagData p N H z)) →
      (Δ ⊢[PRAAx] isGL p N H) → (Δ ⊢[PRAAx] lt A (size p N N)) →
      ((Δ ⊢[PRAAx] inst2 (flagStabInd (transFlag F)) A (flagStabData p N r (transFlagData p N H z)) ≐ one) ↔
       (Δ ⊢[PRAAx] inst2 (flagStabInd F) (conjugate p N (frameInverse p N N H) H A) (flagStabData p N r z) ≐ one)) := by
    intro Δ hp' hF' hTF' hH' hA'
    have hbc' := isGL_basisChange hp'.andE₁ hH'
    have hB' := conjugate_lt (Γ := Δ) N (frameInverse p N N H) H A (le_trans Common.one_le_two hp'.andE₁)
    rw [flagStabInd_eq_one_iff hp' hTF' hA', flagStabInd_eq_one_iff hp' hF' hB']
    constructor
    · intro h
      exact .andI ((isGL_conjugate_iff hp'.andE₁ hbc' hA').mpr h.andE₁)
        ((transFlag_preserves_iff hp' hF' hH' hA').mp h.andE₂)
    · intro h
      exact .andI ((isGL_conjugate_iff hp'.andE₁ hbc' hA').mp h.andE₁)
        ((transFlag_preserves_iff hp' hF' hH' hA').mpr h.andE₂)
  let fTF := inst2 (flagStabInd (transFlag F)) A (flagStabData p N r (transFlagData p N H z))
  let fF := inst2 (flagStabInd F) (conjugate p N (frameInverse p N N H) H A) (flagStabData p N r z)
  refine .orE (flagStabInd_cases (transFlag F) p N r (transFlagData p N H z) A) ?_ ?_
  · refine .orE (flagStabInd_cases (Γ := (fTF ≐ zero) :: Γ) F p N r z (conjugate p N (frameInverse p N N H) H A)) ?_ ?_
    · exact Prf.hyp1.eqTrans Prf.hyp0.eqSymm
    · let Δ01 := (fF ≐ one) :: (fTF ≐ zero) :: Γ
      have h1' := (hiff (Δ := Δ01) hp.wk.wk hF.wk.wk hTF.wk.wk hH.wk.wk hA.wk.wk).mpr Prf.hyp0
      exact .botE _ (one_ne_zero _ (h1'.eqSymm.eqTrans Prf.hyp1))
  · refine .orE (flagStabInd_cases (Γ := (fTF ≐ one) :: Γ) F p N r z (conjugate p N (frameInverse p N N H) H A)) ?_ ?_
    · let Δ10 := (fF ≐ zero) :: (fTF ≐ one) :: Γ
      have h1' := (hiff (Δ := Δ10) hp.wk.wk hF.wk.wk hTF.wk.wk hH.wk.wk hA.wk.wk).mp Prf.hyp1
      exact .botE _ (one_ne_zero _ (h1'.eqSymm.eqTrans Prf.hyp0))
    · exact Prf.hyp1.eqTrans Prf.hyp0.eqSymm

/-- 6. For `H ∈ GL_N(𝔽_p)`, `H · F = F` step-by-step iff `H` preserves `F`. -/
theorem transFlag_eq_base_iff {F : PTm 2} {p N r H z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) :
    (Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift r) ⟶
      subOf F (transFlag F) (Syn.shift p) (Syn.shift N)
        (pairT (var 0) (Syn.shift z)) (pairT (var 0) (Syn.shift (transFlagData p N H z))) ⋏
      subOf (transFlag F) F (Syn.shift p) (Syn.shift N)
        (pairT (var 0) (Syn.shift (transFlagData p N H z))) (pairT (var 0) (Syn.shift z)))) ↔
    (Γ ⊢[PRAAx] preservesFlag F p N r H z) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcH := isGL_basisChange h2 hH
  have hHL := basisChange_reverse h2 hbcH
  constructor
  · intro heq
    unfold preservesFlag
    ipra_enter [hk] with [h2, h1, hbcH, heq] using [subst_le, subst_preservesSubspace, subst_pairT]
    have hq := Prf.allE (var 0) heq
    simp only [Fm.subst_imp, Fm.subst_and, subst_le, subst_subOf, subst_pairT,
      subst_transFlagData, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_fun] at hq
    have hsub := (hq.impE hk).andE₂
    unfold preservesSubspace
    ipra_enter [hv, hmv] with [h2, h1, hbcH, hsub]
      using [subst_lt, subst_size, subst_inst2, subst_mul, subst_pairT, subst_subOf]
    let p2 := Syn.subst (fun i => var i.succ) (Syn.shift p)
    let N2 := Syn.subst (fun i => var i.succ) (Syn.shift N)
    let H2 := Syn.subst (fun i => var i.succ) (Syn.shift H)
    let z2 := Syn.subst (fun i => var i.succ) (Syn.shift z)
    let k2 : PTm (n + 2) := var 1
    let L2 := frameInverse p2 N2 N2 H2; let v : PTm (n + 2) := var 0
    have hLHu : _ ⊢[PRAAx] mul p2 N2 N2 one L2 (mul p2 N2 N2 one H2 v) ≐ v :=
      (mat_mul_assoc N2 N2 N2 one L2 H2 v h1).eqSymm.eqTrans
        ((mul_eq p2 N2 N2 one hbcH.andE₂.andE₂ (.eqRefl v)).eqTrans (unit_mul h2 hv))
    have hHv_mem : _ ⊢[PRAAx] neg (inst2 (transFlag F) (mul p2 N2 N2 one H2 v)
        (pairT k2 (transFlagData p2 N2 H2 z2)) ≐ zero) :=
      transFlag_mem_iff.mpr (.impI (hmv.wk.impE ((congrInst2 F hLHu.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0)))
    exact subOf_at hsub (mul_lt N2 N2 one H2 v h1) hHv_mem
  · intro hpres
    have hLpres := flag_stabilizer_inv hp hF hH hpres
    ipra_enter [hk] with [h2, h1, hbcH, hHL, hpres, hLpres]
      using [subst_le, subst_subOf, subst_pairT, subst_transFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let H1 := Syn.shift H; let z1 := Syn.shift z
    let L1 := frameInverse p1 N1 N1 H1; let k : PTm (n + 1) := var 0
    refine .andI ?_ ?_
    · unfold subOf
      ipra_enter [hv, hmv] with [h1, hLpres, hk]
        using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_transFlagData]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let H2 := Syn.shift H1; let z2 := Syn.shift z1
      let k2 := Syn.shift k; let L2 := frameInverse p2 N2 N2 H2; let v : PTm (n + 2) := var 0
      have hLv := TwoFlagBruhat.preservesSubspace_at (preservesFlag_at hLpres hk) hv hmv
      exact transFlag_mem_iff.mpr hLv
    · unfold subOf
      ipra_enter [hv, hmv] with [h2, h1, hHL, hpres, hk]
        using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_transFlagData]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let H2 := Syn.shift H1; let z2 := Syn.shift z1
      let k2 := Syn.shift k; let L2 := frameInverse p2 N2 N2 H2; let v : PTm (n + 2) := var 0
      have hLv_mem := transFlag_mem_iff.mp hmv
      have hHLv := TwoFlagBruhat.preservesSubspace_at (preservesFlag_at hpres hk)
        (mul_lt N2 N2 one L2 v h1) hLv_mem
      have heq_v : _ ⊢[PRAAx] mul p2 N2 N2 one H2 (mul p2 N2 N2 one L2 v) ≐ v :=
        (mat_mul_assoc N2 N2 N2 one H2 L2 v h1).eqSymm.eqTrans
          ((mul_eq p2 N2 N2 one hHL (.eqRefl v)).eqTrans (unit_mul h2 hv))
      exact .impI (hHLv.wk.impE ((congrInst2 F heq_v.wk (.eqRefl (pairT k2 z2))).eqTrans Prf.hyp0))

/-- 7. Diagonal blocks of `A` in the adapted basis of `H · F` are conjugate to those of
`H⁻¹ A H` in the adapted basis of `F`. -/
theorem transFlag_flagDiagBlock_conjugate {F : PTm 2} {p N r H z i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (hi : Γ ⊢[PRAAx] lt i r)
    (_hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r (conjugate p N (frameInverse p N N H) H A) z) :
    let P_F := sndT (flagBasisIter F p N z r)
    let L_F := frameInverse p N N P_F
    let P_HF := sndT (flagBasisIter (transFlag F) p N (transFlagData p N H z) r)
    let L_HF := frameInverse p N N P_HF
    let L_H := frameInverse p N N H
    let C := mul p N N N L_F (mul p N N N L_H P_HF)
    let Cinv := mul p N N N L_HF (mul p N N N H P_F)
    let a := compSum (flagStepWidth F) i (flagData p N z)
    let w := flagStepWidthVal F p N z i
    let b := monus N (a + w)
    let DC := diagBlock p N a w b C
    let DCinv := diagBlock p N a w b Cinv
    Γ ⊢[PRAAx] basisChange p w DC DCinv ⋏
      flagDiagBlock (transFlag F) p N r (transFlagData p N H z) i A ≐
        conjugate p w DCinv DC (flagDiagBlock F p N r z i (conjugate p N L_H H A)) := by
  intro P_F L_F P_HF L_HF L_H C Cinv a w b DC DCinv
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hTF := transFlag_isFlag hp hF hH
  have hbcH := isGL_basisChange h2 hH
  have hHL := basisChange_reverse h2 hbcH
  have hbcF := (flagBasis_spec hp hF).andE₂.andE₁
  have hPFLF := basisChange_reverse h2 hbcF
  have hbcHF := (flagBasis_spec hp hTF).andE₂.andE₁
  have hPHFLHF := basisChange_reverse h2 hbcHF
  have hfb := flagStep_bounds hp hF hi
  let M_F := conjugate p N L_F P_F (conjugate p N L_H H A)
  have hC_lt : Γ ⊢[PRAAx] lt C (size p N N) := mul_lt N N N _ _ h1
  have hCinv_lt : Γ ⊢[PRAAx] lt Cinv (size p N N) := mul_lt N N N _ _ h1
  have hMF_lt : Γ ⊢[PRAAx] lt M_F (size p N N) := conjugate_lt N _ _ _ h1
  have hdim_iter : ∀ {j : PTm n}, (Γ ⊢[PRAAx] le j r) →
      (Γ ⊢[PRAAx] fstT (flagBasisIter (transFlag F) p N (transFlagData p N H z) j) ≐
        fstT (flagBasisIter F p N z j)) := by
    intro j hj
    exact (flagBasis_spec_at hp hTF hj).andE₁.eqTrans
      ((transFlag_dim_eq hp hF hH hj).eqTrans (flagBasis_spec_at hp hF hj).andE₁.eqSymm)
  have hC_low : ∀ {j : PTm n}, (Γ ⊢[PRAAx] le j r) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z j)))) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z j)))) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift C))
            (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z j))) + var 1) (var 0) ≐ zero))) := by
    intro j hj
    let dj := fstT (flagBasisIter F p N z j)
    have hdj_eq := hdim_iter hj
    dsimp only [C, L_F, L_H, P_F, P_HF]
    ipra_enter [hr, hc] with [hp, h2, h1, hF, hTF, hj, hdj_eq]
      using [subst_lt, subst_entry, subst_flagBasisIter, subst_mul, subst_frameInverse, subst_transFlagData, subst_sndT]
    let p2 := Syn.subst (fun k => var k.succ) (Syn.shift p)
    let N2 := Syn.subst (fun k => var k.succ) (Syn.shift N)
    let H2 := Syn.subst (fun k => var k.succ) (Syn.shift H)
    let z2 := Syn.subst (fun k => var k.succ) (Syn.shift z)
    let j2 := Syn.subst (fun k => var k.succ) (Syn.shift j)
    let r2 := Syn.subst (fun k => var k.succ) (Syn.shift r)
    let dj2 := fstT (flagBasisIter F p2 N2 z2 j2)
    let row : PTm (n + 2) := dj2 + var 1; let col : PTm (n + 2) := var 0
    let Δrc := lt col dj2 :: lt (var 1) (monus N2 dj2) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hd_le : Δrc ⊢[PRAAx] le dj2 N2 :=
      le_congr (flagBasis_spec_at hp hF hj).andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp
          (isFlag_subspace hF hj) (isFlag_subspace hF (le_refl r2))
          (isFlag_le hF hj (le_refl r2)))
    have hrow_lt : Δrc ⊢[PRAAx] lt row N2 :=
      lt_congr (.eqRefl _) ((eq_add_of_le hd_le).eqSymm) (Order.add_lt_add_left dj2 hr)
    have hcol_lt_HF : _ ⊢[PRAAx] lt col (fstT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) j2)) :=
      lt_congr (.eqRefl col) hdj_eq.eqSymm hc
    have hmem_HF := flagBasis_prefix_col_in_subspace hp hTF hj hcol_lt_HF
    have hcol_vec_lt := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.colVec_lt p2 N2
      (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2)) col h1
    have hmem_F := transFlag_mem_iff.mp hmem_HF
    have hcol_eq := colVec_mul_eq (p := p2) (N := N2) (k := N2)
      (A := mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 r2))) (frameInverse p2 N2 N2 H2))
      (P := sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2)) h1
      (lt_of_lt_of_le hc hd_le)
    have hassoc : _ ⊢[PRAAx] mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 r2)))
        (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 H2) (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) ≐
        mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 r2))) (frameInverse p2 N2 N2 H2))
          (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2)) :=
      (mat_mul_assoc N2 N2 N2 N2 _ _ _ h1).eqSymm
    have hlow := flagBasis_coord_lower_zero hp hF hj (mul_lt N2 N2 one _ _ h1) hmem_F (le_add_right dj2 (var 1)) hrow_lt
    have he1 := entry_congr_mat (p := p2) (N := N2) (r := row) (c := col) hassoc
    have he2 := (entry_colVec_eq (M := mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 r2))) (frameInverse p2 N2 N2 H2)) (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) (c := col) h1 hrow_lt).eqSymm
    have he3 := mat_mul_assoc N2 N2 N2 one (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 z2 r2))) (frameInverse p2 N2 N2 H2) (colVec p2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2)) col) h1
    have hce0 := entry_congr_mat (p := p2) (N := N2) (r := row) (c := zero) hcol_eq
    have hce := entry_congr_mat (p := p2) (N := N2) (r := row) (c := zero) he3
    exact he1.eqTrans (he2.eqTrans (hce0.eqTrans (hce.eqTrans hlow)))
  have hCinv_low : ∀ {j : PTm n}, (Γ ⊢[PRAAx] le j r) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z j)))) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z j)))) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Cinv))
            (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z j))) + var 1) (var 0) ≐ zero))) := by
    intro j hj
    have hdj_eq := hdim_iter hj
    dsimp only [Cinv, L_HF, P_F, P_HF]
    ipra_enter [hr, hc] with [hp, h2, h1, hF, hTF, hbcH, hj, hdj_eq]
      using [subst_lt, subst_entry, subst_flagBasisIter, subst_mul, subst_frameInverse, subst_transFlagData, subst_sndT]
    let p2 := Syn.subst (fun k => var k.succ) (Syn.shift p)
    let N2 := Syn.subst (fun k => var k.succ) (Syn.shift N)
    let H2 := Syn.subst (fun k => var k.succ) (Syn.shift H)
    let z2 := Syn.subst (fun k => var k.succ) (Syn.shift z)
    let j2 := Syn.subst (fun k => var k.succ) (Syn.shift j)
    let r2 := Syn.subst (fun k => var k.succ) (Syn.shift r)
    let dj2 := fstT (flagBasisIter F p2 N2 z2 j2)
    let row : PTm (n + 2) := dj2 + var 1; let col : PTm (n + 2) := var 0
    have hd_le : _ ⊢[PRAAx] le dj2 N2 :=
      le_congr (flagBasis_spec_at hp hF hj).andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp
          (isFlag_subspace hF hj) (isFlag_subspace hF (le_refl r2))
          (isFlag_le hF hj (le_refl r2)))
    have hrow_lt : _ ⊢[PRAAx] lt row N2 := lt_congr (.eqRefl _) ((eq_add_of_le hd_le).eqSymm) (Order.add_lt_add_left dj2 hr)
    have hmem_F := flagBasis_prefix_col_in_subspace hp hF hj hc
    have hLHu : _ ⊢[PRAAx] mul p2 N2 N2 one (frameInverse p2 N2 N2 H2)
        (mul p2 N2 N2 one H2 (LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.colVec p2 N2
          (sndT (flagBasisIter F p2 N2 z2 r2)) col)) ≐
        LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.colVec p2 N2 (sndT (flagBasisIter F p2 N2 z2 r2)) col :=
      (mat_mul_assoc N2 N2 N2 one _ _ _ h1).eqSymm.eqTrans
        ((mul_eq p2 N2 N2 one hbcH.andE₂.andE₂ (.eqRefl _)).eqTrans
          (unit_mul h2 (LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.colVec_lt p2 N2 _ col h1)))
    have hmem_HF : _ ⊢[PRAAx] neg (inst2 (transFlag F)
        (mul p2 N2 N2 one H2 (colVec p2 N2 (sndT (flagBasisIter F p2 N2 z2 r2)) col))
        (pairT j2 (transFlagData p2 N2 H2 z2)) ≐ zero) :=
      transFlag_mem_iff.mpr (.impI (hmem_F.wk.impE ((congrInst2 F hLHu.wk (.eqRefl (pairT j2 z2))).eqSymm.eqTrans Prf.hyp0)))
    have hrow_ge_HF : _ ⊢[PRAAx] le (fstT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) j2)) row :=
      le_congr hdj_eq.eqSymm (.eqRefl row) (le_add_right dj2 (var 1))
    have hlow := flagBasis_coord_lower_zero hp hTF hj (mul_lt N2 N2 one _ _ h1) hmem_HF hrow_ge_HF hrow_lt
    have hassoc : _ ⊢[PRAAx] mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2)))
        (mul p2 N2 N2 N2 H2 (sndT (flagBasisIter F p2 N2 z2 r2))) ≐
        mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) H2)
          (sndT (flagBasisIter F p2 N2 z2 r2)) :=
      (mat_mul_assoc N2 N2 N2 N2 _ _ _ h1).eqSymm
    have hcol_eq := colVec_mul_eq (p := p2) (N := N2) (k := N2)
      (A := mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) H2)
      (P := sndT (flagBasisIter F p2 N2 z2 r2)) h1 (lt_of_lt_of_le hc hd_le)
    have he1 := entry_congr_mat (p := p2) (N := N2) (r := row) (c := col) hassoc
    have he2 := (entry_colVec_eq (M := mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) H2) (sndT (flagBasisIter F p2 N2 z2 r2))) (c := col) h1 hrow_lt).eqSymm
    have he3 := mat_mul_assoc N2 N2 N2 one (frameInverse p2 N2 N2 (sndT (flagBasisIter (transFlag F) p2 N2 (transFlagData p2 N2 H2 z2) r2))) H2 (colVec p2 N2 (sndT (flagBasisIter F p2 N2 z2 r2)) col) h1
    exact he1.eqTrans (he2.eqTrans ((entry_congr_mat hcol_eq).eqTrans ((entry_congr_mat he3).eqTrans hlow)))
  have hC_i := hC_low (le_of_lt hi)
  have hC_si := hC_low hi
  have hCinv_i := hCinv_low (le_of_lt hi)
  have hCinv_si := hCinv_low hi
  have hlow_adapt : ∀ {M : PTm n} {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z i)))) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z i)))) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z i))) + var 1) (var 0) ≐ zero))) →
      (Δ ⊢[PRAAx] a ≐ fstT (flagBasisIter F p N z i)) →
      (Δ ⊢[PRAAx] le (a + w) N) →
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero))) := by
    intro M Δ hm ha haw
    ipra_enter [hr, hc] with [hm, ha, haw]
      using [subst_lt, subst_entry, PTm.subst_monus, subst_flagBasisIter, subst_fstT, subst_up_shift_raw]
    let p2 := Syn.subst (fun k => var k.succ) (Syn.shift p)
    let N2 := Syn.subst (fun k => var k.succ) (Syn.shift N)
    let z2 := Syn.subst (fun k => var k.succ) (Syn.shift z)
    let i2 := Syn.subst (fun k => var k.succ) (Syn.shift i)
    let a2 := Syn.subst (fun k => var k.succ) (Syn.shift a)
    let w2 := Syn.subst (fun k => var k.succ) (Syn.shift w)
    let Δrc := lt (var 0) a2 :: lt (var 1) w2 :: List.map (Fm.shift ∘ Fm.shift) Δ
    have hr_lt : Δrc ⊢[PRAAx] lt (var 1) (monus N2 (fstT (flagBasisIter F p2 N2 z2 i2))) := by
      have hm_le : Δrc ⊢[PRAAx] le w2 (monus N2 a2) := by
        have hN : Δrc ⊢[PRAAx] N2 ≐ a2 + (w2 + monus N2 (a2 + w2)) :=
          (eq_add_of_le haw).eqTrans (add_assoc a2 w2 (monus N2 (a2 + w2)))
        have hmon : Δrc ⊢[PRAAx] monus N2 a2 ≐ w2 + monus N2 (a2 + w2) := Common.monus_of_eq hN
        exact le_congr (.eqRefl w2) hmon.eqSymm (le_add_right w2 (monus N2 (a2 + w2)))
      exact lt_congr (.eqRefl (var 1)) (monus_congr (.eqRefl N2) ha) (lt_of_lt_of_le hr hm_le)
    have hq := Prf.allE (var 1) hm
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_monus, PTm.subst_add, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hq2 := Prf.allE (var 0) (hq.impE hr_lt)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_add, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.up, subst_inst_shift_raw] at hq2
    have hent : Δrc ⊢[PRAAx]
        entry p2 N2 (Syn.subst (fun k => var k.succ) (Syn.shift M)) (a2 + var 1) (var 0) ≐
        entry p2 N2 (Syn.subst (fun k => var k.succ) (Syn.shift M)) (fstT (flagBasisIter F p2 N2 z2 i2) + var 1) (var 0) := by
      ipra_rw [ha] using [subst_entry]
    exact hent.eqTrans (hq2.impE (lt_congr (.eqRefl (var 0)) ha hc))
  have hlow_adapt2 : ∀ {M : PTm n} {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z (succ i))))) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z (succ i))))) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z (succ i)))) + var 1) (var 0) ≐ zero))) →
      (Δ ⊢[PRAAx] a + w ≐ fstT (flagBasisIter F p N z (succ i))) →
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + var 1)
            (Syn.shift (Syn.shift a) + var 0) ≐ zero))) := by
    intro M Δ hm haw
    ipra_enter [hr] with [hm, haw] using [subst_lt, subst_entry, PTm.subst_monus, PTm.subst_add, subst_compSum_local, subst_flagStepWidthVal, subst_flagData]
    have hq0 := Prf.allE (var 0) hm
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_monus, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq0
    have hr' := lt_congr (.eqRefl _) (monus_congr (.eqRefl _) haw) (by simpa only [b, PTm.subst_monus, PTm.subst_add] using hr)
    have hq := hq0.impE hr'
    ipra_enter [hc] with [hq, haw] using [subst_lt, subst_entry, PTm.subst_add, subst_compSum_local, subst_flagStepWidthVal, subst_flagData]
    have hq2 := Prf.allE (Syn.shift (Syn.shift a) + var 0) hq
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_add, PTm.subst_succ, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.subst_var, Syn.inst_zero,
      shift_eq_subst, subst_up_shift_raw, subst_inst_shift_raw] at hq2
    refine Prf.eqTrans ?_ (hq2.impE (lt_congr (.eqRefl _) haw (Order.add_lt_add_left _ hc)))
    ipra_rw [haw] using [subst_entry]
  have hCinvC : Γ ⊢[PRAAx] mul p N N N Cinv C ≐ unit p N := by
    have ha1 := mat_mul_assoc N N N N L_HF (mul p N N N H P_F) (mul p N N N L_F (mul p N N N L_H P_HF)) h1
    have ha2 := mat_mul_assoc N N N N H P_F (mul p N N N L_F (mul p N N N L_H P_HF)) h1
    have ha3 := (mat_mul_assoc N N N N P_F L_F (mul p N N N L_H P_HF) h1).eqSymm
    have hs1 := (mul_eq p N N N hPFLF (.eqRefl (mul p N N N L_H P_HF))).eqTrans
      (unit_mul h2 (mul_lt N N N L_H P_HF h1))
    have ha4 := (mat_mul_assoc N N N N H L_H P_HF h1).eqSymm
    have hs2 := (mul_eq p N N N hHL (.eqRefl P_HF)).eqTrans (unit_mul h2 hbcHF.andE₁)
    exact ha1.eqTrans ((mul_eq p N N N (.eqRefl L_HF)
      (ha2.eqTrans ((mul_eq p N N N (.eqRefl H) (ha3.eqTrans hs1)).eqTrans
        (ha4.eqTrans hs2)))).eqTrans hbcHF.andE₂.andE₂)
  have hbc_diag : Γ ⊢[PRAAx] basisChange p w DC DCinv := by
    have hD_inv : Γ ⊢[PRAAx] mul p w w w DCinv DC ≐ unit p w := by
      have hd := diagBlock_mul_of_blockUpper h1 hfb.andE₂.andE₂.andE₂ hCinv_lt hC_lt
        (hlow_adapt hCinv_i hfb.andE₁ hfb.andE₂.andE₂.andE₁) (hlow_adapt2 hC_si hfb.andE₂.andE₁)
      exact hd.eqSymm.eqTrans ((diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hCinvC).eqTrans
        (StrictBlockCancellation.diagBlock_unit h2 hfb.andE₂.andE₂.andE₂))
    have hC_lt_d := StrictBlockCancellation.diagBlock_lt p N a w b C h1
    have hCinv_lt_d := StrictBlockCancellation.diagBlock_lt p N a w b Cinv h1
    have hft_d := frameTest_of hCinv_lt_d hD_inv
    have hCCinv : Γ ⊢[PRAAx] mul p N N N C Cinv ≐ unit p N := by
      have ha1 := mat_mul_assoc N N N N L_F (mul p N N N L_H P_HF) (mul p N N N L_HF (mul p N N N H P_F)) h1
      have ha2 := mat_mul_assoc N N N N L_H P_HF (mul p N N N L_HF (mul p N N N H P_F)) h1
      have ha3 := (mat_mul_assoc N N N N P_HF L_HF (mul p N N N H P_F) h1).eqSymm
      have hs1 := (mul_eq p N N N hPHFLHF (.eqRefl (mul p N N N H P_F))).eqTrans
        (unit_mul h2 (mul_lt N N N H P_F h1))
      have ha4 := (mat_mul_assoc N N N N L_H H P_F h1).eqSymm
      have hs2 := (mul_eq p N N N hbcH.andE₂.andE₂ (.eqRefl P_F)).eqTrans (unit_mul h2 hbcF.andE₁)
      exact ha1.eqTrans ((mul_eq p N N N (.eqRefl L_F)
        (ha2.eqTrans ((mul_eq p N N N (.eqRefl L_H) (ha3.eqTrans hs1)).eqTrans
          (ha4.eqTrans hs2)))).eqTrans hbcF.andE₂.andE₂)
    have hD_fwd : Γ ⊢[PRAAx] mul p w w w DC DCinv ≐ unit p w := by
      have hd := diagBlock_mul_of_blockUpper h1 hfb.andE₂.andE₂.andE₂ hC_lt hCinv_lt
        (hlow_adapt hC_i hfb.andE₁ hfb.andE₂.andE₂.andE₁) (hlow_adapt2 hCinv_si hfb.andE₂.andE₁)
      exact hd.eqSymm.eqTrans ((diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hCCinv).eqTrans
        (StrictBlockCancellation.diagBlock_unit h2 hfb.andE₂.andE₂.andE₂))
    exact .andI hC_lt_d (.andI hCinv_lt_d hD_inv)
  have hconj_eq : Γ ⊢[PRAAx] conjugate p N L_HF P_HF A ≐
      mul p N N N (mul p N N N Cinv M_F) C := by
    have hLHS : Γ ⊢[PRAAx] mul p N N N (mul p N N N Cinv M_F) C ≐
        mul p N N N Cinv (mul p N N N M_F C) := mat_mul_assoc N N N N Cinv M_F C h1
    have h1s : Γ ⊢[PRAAx] mul p N N N M_F C ≐
        mul p N N N L_F (mul p N N N L_H (mul p N N N A P_HF)) := by
      unfold M_F conjugate
      have ha1 := mat_mul_assoc N N N N (mul p N N N L_F (mul p N N N (mul p N N N L_H A) H)) P_F C h1
      have hPFC : Γ ⊢[PRAAx] mul p N N N P_F C ≐ mul p N N N L_H P_HF :=
        (mat_mul_assoc N N N N P_F L_F (mul p N N N L_H P_HF) h1).eqSymm.eqTrans
          ((mul_eq p N N N hPFLF (.eqRefl _)).eqTrans (unit_mul h2 (mul_lt N N N _ _ h1)))
      have ha2 := mat_mul_assoc N N N N L_F (mul p N N N (mul p N N N L_H A) H) (mul p N N N L_H P_HF) h1
      have ha3 := mat_mul_assoc N N N N (mul p N N N L_H A) H (mul p N N N L_H P_HF) h1
      have hHLH : Γ ⊢[PRAAx] mul p N N N H (mul p N N N L_H P_HF) ≐ P_HF :=
        (mat_mul_assoc N N N N H L_H P_HF h1).eqSymm.eqTrans
          ((mul_eq p N N N hHL (.eqRefl P_HF)).eqTrans (unit_mul h2 hbcHF.andE₁))
      have ha4 := mat_mul_assoc N N N N L_H A P_HF h1
      exact ha1.eqTrans ((mul_eq p N N N (.eqRefl _) hPFC).eqTrans
        (ha2.eqTrans (mul_eq p N N N (.eqRefl L_F)
          (ha3.eqTrans ((mul_eq p N N N (.eqRefl _) hHLH).eqTrans ha4)))))
    have h2s : Γ ⊢[PRAAx] mul p N N N Cinv (mul p N N N L_F (mul p N N N L_H (mul p N N N A P_HF))) ≐
        conjugate p N L_HF P_HF A := by
      unfold conjugate
      have ha1 := mat_mul_assoc N N N N L_HF (mul p N N N H P_F) (mul p N N N L_F (mul p N N N L_H (mul p N N N A P_HF))) h1
      have ha2 := mat_mul_assoc N N N N H P_F (mul p N N N L_F (mul p N N N L_H (mul p N N N A P_HF))) h1
      have ha3 := (mat_mul_assoc N N N N P_F L_F (mul p N N N L_H (mul p N N N A P_HF)) h1).eqSymm
      have hs1 := (mul_eq p N N N hPFLF (.eqRefl (mul p N N N L_H (mul p N N N A P_HF)))).eqTrans
        (unit_mul h2 (mul_lt N N N L_H (mul p N N N A P_HF) h1))
      have ha4 := (mat_mul_assoc N N N N H L_H (mul p N N N A P_HF) h1).eqSymm
      have hs2 := (mul_eq p N N N hHL (.eqRefl (mul p N N N A P_HF))).eqTrans
        (unit_mul h2 (mul_lt N N N A P_HF h1))
      have ha5 := (mat_mul_assoc N N N N L_HF A P_HF h1).eqSymm
      exact ha1.eqTrans ((mul_eq p N N N (.eqRefl L_HF)
        (ha2.eqTrans ((mul_eq p N N N (.eqRefl H) (ha3.eqTrans hs1)).eqTrans
          (ha4.eqTrans hs2)))).eqTrans ha5)
    exact (hLHS.eqTrans ((mul_eq p N N N (.eqRefl Cinv) h1s).eqTrans h2s)).eqSymm
  have hMF_low_si : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z (succ i))))) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z (succ i))))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M_F))
          (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z (succ i)))) + var 1) (var 0) ≐ zero)) := by
    dsimp only [M_F, L_F, P_F, L_H]
    ipra_enter [hr, hc] with [hp, hF, hA_pres, hi] using [subst_lt, subst_entry, subst_flagBasisIter, subst_conjugate, subst_frameInverse, subst_sndT]
    let p2 := Syn.subst (fun k => var k.succ) (Syn.shift p)
    let N2 := Syn.subst (fun k => var k.succ) (Syn.shift N)
    let r2 := Syn.subst (fun k => var k.succ) (Syn.shift r)
    let z2 := Syn.subst (fun k => var k.succ) (Syn.shift z)
    let i2 := Syn.subst (fun k => var k.succ) (Syn.shift i)
    let dsi := fstT (flagBasisIter F p2 N2 z2 (succ i2))
    have hd_le : _ ⊢[PRAAx] le dsi N2 :=
      le_congr (flagBasis_spec_at hp hF hi).andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp
          (isFlag_subspace hF hi) (isFlag_subspace hF (le_refl r2))
          (isFlag_le hF hi (le_refl r2)))
    have hrow_lt : _ ⊢[PRAAx] lt (dsi + var 1) N2 :=
      lt_congr (.eqRefl _) ((eq_add_of_le hd_le).eqSymm) (Order.add_lt_add_left dsi hr)
    exact flag_stabilizer_entry_zero hp hF hA_pres hi (le_add_right dsi (var 1)) hrow_lt hc
  have hCinvMF_low_i : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N (fstT (flagBasisIter F p N z i)))) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z i)))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift (mul p N N N Cinv M_F)))
          (Syn.shift (Syn.shift (fstT (flagBasisIter F p N z i))) + var 1) (var 0) ≐ zero)) := by
    dsimp only [M_F, L_F, P_F, L_H]
    ipra_enter [hr, hc] with [hp, h1, hF, hA_pres, hi, hCinv_i]
      using [subst_lt, subst_entry, subst_mul, subst_flagBasisIter, subst_conjugate, subst_frameInverse, subst_sndT, subst_fstT]
    let p2 := Syn.subst (fun k => var k.succ) (Syn.shift p)
    let N2 := Syn.subst (fun k => var k.succ) (Syn.shift N)
    let d_i := fstT (flagBasisIter F p2 N2 (Syn.subst (fun k => var k.succ) (Syn.shift z)) (Syn.subst (fun k => var k.succ) (Syn.shift i)))
    have hd_le : _ ⊢[PRAAx] le d_i N2 :=
      le_congr (flagBasis_spec_at hp hF (le_of_lt hi)).andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp
          (isFlag_subspace hF (le_of_lt hi)) (isFlag_subspace hF (le_refl _))
          (isFlag_le hF (le_of_lt hi) (le_refl _)))
    have hrow_lt : _ ⊢[PRAAx] lt (d_i + var 1) N2 :=
      lt_congr (.eqRefl _) ((eq_add_of_le hd_le).eqSymm) (Order.add_lt_add_left d_i hr)
    have hcol_lt : _ ⊢[PRAAx] lt (var 0) N2 := lt_of_lt_of_le hc hd_le
    refine (mul_at _ _ _ h1 hrow_lt hcol_lt).eqTrans ?_
    refine (congrAp2 remF ?_ (.eqRefl p2)).eqTrans (rem_zero p2)
    refine (sum_const_of _ N2 zero _ ?_).eqTrans (mul_zero _)
    ipra_enter [ht] with [hp, hF, hA_pres, hi, hCinv_i, hr, hc, hrow_lt, hcol_lt]
      using [subst_lt, subst_entry, subst_mul, subst_conjugate, subst_frameInverse, subst_sndT, subst_fstT]
    refine (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.factor_at _ _ _ _ _ _ _ _).eqTrans ?_
    have hq := Prf.allE (var 2) hCinv_i
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_monus, PTm.subst_add, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.subst_var, Syn.inst_zero, Syn.up, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hq2 := Prf.allE (var 0) (hq.impE hr)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      PTm.subst_add, PTm.subst_zero, subst_flagBasisIter, subst_fstT,
      Syn.subst_var, Syn.inst_zero, Fin.cases_zero, subst_inst_shift_raw] at hq2
    simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Syn.inst_zero, shift_eq_subst, subst_inst_shift_raw] at hq2
    refine .orE (lt_or_le (var 0) (fstT (flagBasisIter F
      (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.shift p)))
      (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.shift N)))
      (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.shift z)))
      (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.shift i)))))) ?_ ?_
    · simp only [d_i, N2, Syn.shift, subst_flagBasisIter, subst_fstT]
      exact (congrMul (hq2.wk.impE Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · have hMF0 := flag_stabilizer_entry_zero hp.wk hF.wk hA_pres.wk (le_of_lt hi.wk) Prf.hyp0 ht.wk hc.wk
      exact (congrMul (.eqRefl _) hMF0).eqTrans (mul_zero _)
  have hd_CinvMFC := diagBlock_mul_of_blockUpper h1 hfb.andE₂.andE₂.andE₂ (mul_lt N N N Cinv M_F h1) hC_lt
    (hlow_adapt hCinvMF_low_i hfb.andE₁ hfb.andE₂.andE₂.andE₁) (hlow_adapt2 hC_si hfb.andE₂.andE₁)
  have hd_CinvMF := diagBlock_mul_of_blockUpper h1 hfb.andE₂.andE₂.andE₂ hCinv_lt hMF_lt
    (hlow_adapt hCinv_i hfb.andE₁ hfb.andE₂.andE₂.andE₁) (hlow_adapt2 hMF_low_si hfb.andE₂.andE₁)
  have hwa_eq := transFlag_compSum_eq hp hF hH (le_of_lt hi)
  have hw_eq := transFlag_stepWidth_eq hp hF hH hi
  have hwb_eq : Γ ⊢[PRAAx] monus N (compSum (flagStepWidth (transFlag F)) i (flagData p N (transFlagData p N H z)) +
        flagStepWidthVal (transFlag F) p N (transFlagData p N H z) i) ≐ b :=
    monus_congr (.eqRefl N) (congrAdd hwa_eq hw_eq)
  have hLHS_eq : Γ ⊢[PRAAx] flagDiagBlock (transFlag F) p N r (transFlagData p N H z) i A ≐
      diagBlock p N a w b (conjugate p N L_HF P_HF A) :=
    diagBlock_congr_all (.eqRefl p) (.eqRefl N) hwa_eq hw_eq hwb_eq (.eqRefl _)
  exact .andI hbc_diag (hLHS_eq.eqTrans
    ((diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hconj_eq).eqTrans
      (hd_CinvMFC.eqTrans (mul_eq p w w w hd_CinvMF (.eqRefl DC)))))

/-- 8. Flag primary product invariance under left translation:
`flagPrimaryProd (H · F) dH A = flagPrimaryProd F dH (H⁻¹ A H)`. -/
theorem transFlag_flagPrimaryProd_eq {F dH : PTm 2} {p N r H z A zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r z)
    (hH : Γ ⊢[PRAAx] isGL p N H) (hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r (conjugate p N (frameInverse p N N H) H A) z)
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))))) :
    Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd (transFlag F) dH p N r (transFlagData p N H z) A zD)
      (flagPrimaryProd F dH p N r z (conjugate p N (frameInverse p N N H) H A) zD) := by
  unfold flagPrimaryProd
  refine zprod_ext (flagStepPrimaryZB (transFlag F) dH) (flagStepPrimaryZB F dH) ?_
  ipra_enter [hi] with [hp, hF, hH, hA_lt, hA_pres, hv_all]
    using [subst_lt, ZT.subst_eq, ZB.subst_val, subst_flagPrimaryProdData, subst_transFlagData,
           subst_conjugate, subst_frameInverse]
  let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
  let H1 := Syn.shift H; let z1 := Syn.shift z; let A1 := Syn.shift A; let zD1 := Syn.shift zD
  let i1 : PTm (n + 1) := var 0
  have hv_q := Prf.allE i1 hv_all
  simp only [Fm.subst_imp, subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2,
    Syn.subst_var, Syn.inst_zero, subst_inst_up_shift_fun] at hv_q
  have hv_i := hv_q.impE hi
  let Δi := lt i1 r1 :: Γ.map Fm.shift
  have hlhs := flagStepPrimaryZB_val (Γ := Δi) (transFlag F) dH p1 N1 r1 (transFlagData p1 N1 H1 z1) A1 zD1 i1
  have hrhs := flagStepPrimaryZB_val (Γ := Δi) F dH p1 N1 r1 z1 (conjugate p1 N1 (frameInverse p1 N1 N1 H1) H1 A1) zD1 i1
  have hw := transFlag_stepWidth_eq hp hF hH hi
  have hdiag := transFlag_flagDiagBlock_conjugate hp hF hH hi hA_lt hA_pres
  let di := fstT (inst2 dH i1 zD1); let Hi := sndT (inst2 dH i1 zD1)
  have hcongr := primaryValue_congr_all (d₁ := di) (d₂ := di) (H₁ := Hi) (H₂ := Hi) (.eqRefl p1) hw (.eqRefl di) (.eqRefl Hi) hdiag.andE₂
  have hconj := (primary_conjugate_eq (A := flagDiagBlock F p1 N1 r1 z1 i1 (conjugate p1 N1 (frameInverse p1 N1 N1 H1) H1 A1)) hv_i hdiag.andE₁).andE₁
  exact zt_eq_trans hlhs (zt_eq_trans hcongr (zt_eq_trans hconj (zt_eq_symm hrhs)))

/-! ## Section 2 — Matrix-group permutations & `inducedFlagPrimary` (5 theorems) -/

/-- Packed parameter `⟨⟨p, N⟩, ⟨U, Uinv⟩⟩` for left multiplication on `M_N(𝔽_p)`. -/
def mulLeftData (p N U Uinv : PTm n) : PTm n :=
  pairT (pairT p N) (pairT U Uinv)

ipra_subst mulLeftData

/-- Forward map `A ↦ U * A` with parameter `mulLeftData p N U Uinv`. -/
def mulLeftBody : PTm 2 :=
  let a := var 1
  mul (fstT (fstT a)) (sndT (fstT a)) (sndT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (var 0)

/-- Inverse map `A ↦ Uinv * A` with parameter `mulLeftData p N U Uinv`. -/
def mulLeftInvBody : PTm 2 :=
  let a := var 1
  mul (fstT (fstT a)) (sndT (fstT a)) (sndT (fstT a)) (sndT (fstT a)) (sndT (sndT a)) (var 0)

private theorem mulLeftBody_at (p N U Uinv A : PTm n) :
    Γ ⊢[PRAAx] inst2 mulLeftBody A (mulLeftData p N U Uinv) ≐ mul p N N N U A := by
  ipra_eval [mulLeftBody, mulLeftData, subst_mul]

private theorem mulLeftInvBody_at (p N U Uinv A : PTm n) :
    Γ ⊢[PRAAx] inst2 mulLeftInvBody A (mulLeftData p N U Uinv) ≐ mul p N N N Uinv A := by
  ipra_eval [mulLeftInvBody, mulLeftData, subst_mul]

/-- 9. Left multiplication by an invertible matrix `U ∈ GL_N(𝔽_p)` permutes `M_N(𝔽_p)`. -/
theorem mulLeft_permutes {p N U Uinv : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N U Uinv) :
    Γ ⊢[PRAAx] permutes mulLeftBody mulLeftInvBody (size p N N) (mulLeftData p N U Uinv) := by
  have h1 := le_trans Common.one_le_two hp
  have hrev := basisChange_reverse hp hbc
  have hr1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 mulLeftBody (var 0) (Syn.shift (mulLeftData p N U Uinv))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_mulLeftData]
    exact lt_congr (mulLeftBody_at _ _ _ _ (var 0)).eqSymm (.eqRefl _) (mul_lt _ _ _ _ (var 0) h1)
  have hr2 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 mulLeftInvBody (var 0) (Syn.shift (mulLeftData p N U Uinv))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_mulLeftData]
    exact lt_congr (mulLeftInvBody_at _ _ _ _ (var 0)).eqSymm (.eqRefl _) (mul_lt _ _ _ _ (var 0) h1)
  have hl : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 mulLeftInvBody (inst2 mulLeftBody (var 0) (Syn.shift (mulLeftData p N U Uinv)))
        (Syn.shift (mulLeftData p N U Uinv)) ≐ var 0) := by
    ipra_enter [hA] with [hp, h1, hbc] using [subst_lt, subst_size, subst_inst2, subst_mulLeftData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let U1 := Syn.shift U; let Uinv1 := Syn.shift Uinv
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    have h1m := mulLeftBody_at (Γ := Δ) p1 N1 U1 Uinv1 (var 0)
    have h2m := (congrInst2 mulLeftInvBody h1m (.eqRefl _)).eqTrans
      (mulLeftInvBody_at (Γ := Δ) p1 N1 U1 Uinv1 (mul p1 N1 N1 N1 U1 (var 0)))
    have hinv := (mat_mul_assoc N1 N1 N1 N1 Uinv1 U1 (var 0) h1).eqSymm.eqTrans
      ((mul_eq p1 N1 N1 N1 hbc.andE₂.andE₂ (.eqRefl _)).eqTrans (unit_mul hp hA))
    exact h2m.eqTrans hinv
  have hri : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 mulLeftBody (inst2 mulLeftInvBody (var 0) (Syn.shift (mulLeftData p N U Uinv)))
        (Syn.shift (mulLeftData p N U Uinv)) ≐ var 0) := by
    ipra_enter [hA] with [hp, h1, hrev] using [subst_lt, subst_size, subst_inst2, subst_mulLeftData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let U1 := Syn.shift U; let Uinv1 := Syn.shift Uinv
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    have h1m := mulLeftInvBody_at (Γ := Δ) p1 N1 U1 Uinv1 (var 0)
    have h2m := (congrInst2 mulLeftBody h1m (.eqRefl _)).eqTrans
      (mulLeftBody_at (Γ := Δ) p1 N1 U1 Uinv1 (mul p1 N1 N1 N1 Uinv1 (var 0)))
    have hinv := (mat_mul_assoc N1 N1 N1 N1 U1 Uinv1 (var 0) h1).eqSymm.eqTrans
      ((mul_eq p1 N1 N1 N1 hrev (.eqRefl _)).eqTrans (unit_mul hp hA))
    exact h2m.eqTrans hinv
  exact .andI hr1 (.andI hr2 (.andI hl hri))

/-- 10. Conjugation `A ↦ P A L` (with inverse `B ↦ L B P`) permutes `M_N(𝔽_p)`. -/
theorem conj_permutes {p N P L : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx] permutes conjDecBody conjEncBody (size p N N) (conjIndData p N P L) := by
  have h1 := le_trans Common.one_le_two hp
  have hr1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 conjDecBody (var 0) (Syn.shift (conjIndData p N P L))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_conjIndData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let P1 := Syn.shift P; let L1 := Syn.shift L
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    exact lt_congr (conjDecBody_at (Γ := Δ) p1 N1 P1 L1 (var 0)).eqSymm (.eqRefl _) (conjugate_lt N1 P1 L1 (var 0) h1)
  have hr2 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 conjEncBody (var 0) (Syn.shift (conjIndData p N P L))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_conjIndData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let P1 := Syn.shift P; let L1 := Syn.shift L
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    exact lt_congr (conjEncBody_at (Γ := Δ) p1 N1 P1 L1 (var 0)).eqSymm (.eqRefl _) (conjugate_lt N1 L1 P1 (var 0) h1)
  have hl : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 conjEncBody (inst2 conjDecBody (var 0) (Syn.shift (conjIndData p N P L)))
        (Syn.shift (conjIndData p N P L)) ≐ var 0) := by
    ipra_enter [hA] with [hp, hbc] using [subst_lt, subst_size, subst_inst2, subst_conjIndData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let P1 := Syn.shift P; let L1 := Syn.shift L
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    exact (congrInst2 conjEncBody (conjDecBody_at (Γ := Δ) p1 N1 P1 L1 (var 0)) (.eqRefl _)).eqTrans
      ((conjEncBody_at (Γ := Δ) p1 N1 P1 L1 _).eqTrans (conjugate_inverse hp hbc.andE₂.andE₂ hA))
  have hri : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 conjDecBody (inst2 conjEncBody (var 0) (Syn.shift (conjIndData p N P L)))
        (Syn.shift (conjIndData p N P L)) ≐ var 0) := by
    ipra_enter [hA] with [hp, hbc] using [subst_lt, subst_size, subst_inst2, subst_conjIndData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let P1 := Syn.shift P; let L1 := Syn.shift L
    let Δ := lt (var 0) (size p1 N1 N1) :: Γ.map Fm.shift
    have hrev : Δ ⊢[PRAAx] basisChange p1 N1 L1 P1 :=
      .andI hbc.andE₂.andE₁ (.andI hbc.andE₁ (basisChange_reverse hp hbc))
    exact (congrInst2 conjDecBody (conjEncBody_at (Γ := Δ) p1 N1 P1 L1 (var 0)) (.eqRefl _)).eqTrans
      ((conjDecBody_at (Γ := Δ) p1 N1 P1 L1 _).eqTrans (conjugate_inverse hp (basisChange_reverse hp hbc) hA))
  exact .andI hr1 (.andI hr2 (.andI hl hri))

/-- Packed parameter `⟨⟨⟨p, N⟩, ⟨r, zF⟩⟩, zD⟩` for `inducedFlagPrimary`. -/
def inducedFlagData (p N r zF zD : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r zF)) zD

ipra_subst inducedFlagData

/-- Summand over `H = var 0` under parameter `pairT A (inducedFlagData p N r zF zD)`:
`[H ∈ GL_N] · [H⁻¹ A H ∈ Stab(F)] · flagPrimaryProd F dH (H⁻¹ A H)`. -/
def inducedFlagTermZB (F dH : PTm 2) : ZB :=
  let H := var 0
  let A := fstT (var 1)
  let d := sndT (var 1)
  let p := fstT (fstT (fstT d))
  let N := sndT (fstT (fstT d))
  let r := fstT (sndT (fstT d))
  let zF := sndT (sndT (fstT d))
  let zD := sndT d
  let L := frameInverse p N N H
  let B := conjugate p N L H A
  let ind := frameTest p N N H * inst2 (flagStabInd F) B (flagStabData p N r zF)
  let v := ZT.ofNat ind * flagPrimaryProd F dH p N r zF B zD
  ⟨v.pos, v.neg⟩

private theorem inducedFlagTermZB_val (F dH : PTm 2) (p N r zF zD A H : PTm n) :
    let L := frameInverse p N N H
    let B := conjugate p N L H A
    Γ ⊢[PRAAx] ZT.eq
      ((inducedFlagTermZB F dH).val H (pairT A (inducedFlagData p N r zF zD)))
      (ZT.ofNat (frameTest p N N H * inst2 (flagStabInd F) B (flagStabData p N r zF)) *
        flagPrimaryProd F dH p N r zF B zD) := by
  intro L B
  let z := pairT A (inducedFlagData p N r zF zD)
  let p' := fstT (fstT (fstT (sndT z)))
  let N' := sndT (fstT (fstT (sndT z)))
  let r' := fstT (sndT (fstT (sndT z)))
  let zF' := sndT (sndT (fstT (sndT z)))
  let zD' := sndT (sndT z)
  let A' := fstT z
  let B' := conjugate p' N' (frameInverse p' N' N' H) H A'
  have hev : (inducedFlagTermZB F dH).val H z =
      ZT.ofNat (frameTest p' N' N' H * inst2 (flagStabInd F) B' (flagStabData p' N' r' zF')) *
        flagPrimaryProd F dH p' N' r' zF' B' zD' := by
    dsimp only [inducedFlagTermZB, p', N', r', zF', zD', A', B']
    simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, subst_flagPrimaryProd,
      subst_flagStabData, subst_conjugate, subst_frameInverse, subst_frameTest,
      subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]
  have hp' : Γ ⊢[PRAAx] p' ≐ p := by ipra_eval [z, inducedFlagData]
  have hN' : Γ ⊢[PRAAx] N' ≐ N := by ipra_eval [z, inducedFlagData]
  have hr' : Γ ⊢[PRAAx] r' ≐ r := by ipra_eval [z, inducedFlagData]
  have hzF' : Γ ⊢[PRAAx] zF' ≐ zF := by ipra_eval [z, inducedFlagData]
  have hzD' : Γ ⊢[PRAAx] zD' ≐ zD := by ipra_eval [z, inducedFlagData]
  have hA' : Γ ⊢[PRAAx] A' ≐ A := fst_pair _ _
  have hB' : Γ ⊢[PRAAx] B' ≐ B := by
    dsimp only [B', B]
    ipra_rw [hp', hN', hA'] using [subst_conjugate, subst_frameInverse]
  have hind : Γ ⊢[PRAAx]
      frameTest p' N' N' H * inst2 (flagStabInd F) B' (flagStabData p' N' r' zF') ≐
      frameTest p N N H * inst2 (flagStabInd F) B (flagStabData p N r zF) := by
    ipra_rw [hp', hN', hr', hzF', hB'] using [subst_frameTest, subst_inst2, subst_flagStabData]
  have hprod := flagPrimaryProd_congr_params F dH hp' hN' hr' hzF' hB' hzD'
  exact zt_mul_congr (zt_ofNat_congr hind) hprod

/-- Signed body evaluating `inducedFlagPrimary` at `A = var 0` under parameter
`inducedFlagData p N r zF zD`. -/
def inducedFlagZB (F dH : PTm 2) : ZB :=
  let A := var 0
  let d := var 1
  let p := fstT (fstT (fstT d))
  let N := sndT (fstT (fstT d))
  let s := (inducedFlagTermZB F dH).sum (size p N N) (pairT A d)
  ⟨s.pos, s.neg⟩

/-- Concrete parabolically induced primary flag class function
`∑_{H ∈ GL_N(𝔽_p)} [H⁻¹ A H ∈ Stab(F)] · flagPrimaryProd F dH (H⁻¹ A H)`. -/
def inducedFlagPrimary (F dH : PTm 2) (p N r zF zD A : PTm n) : ZT n :=
  (inducedFlagZB F dH).val A (inducedFlagData p N r zF zD)

@[simp] theorem subst_inducedFlagPrimary {k : ℕ} (σ : Fin n → PTm k)
    (F dH : PTm 2) (p N r zF zD A : PTm n) :
    (inducedFlagPrimary F dH p N r zF zD A).subst σ =
      inducedFlagPrimary F dH (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ zF) (Syn.subst σ zD) (Syn.subst σ A) := by
  simp only [inducedFlagPrimary, ZB.subst_val, subst_inducedFlagData]

private theorem inducedFlagPrimary_eq_sum (F dH : PTm 2) (p N r zF zD A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary F dH p N r zF zD A)
      ((inducedFlagTermZB F dH).sum (size p N N) (pairT A (inducedFlagData p N r zF zD))) := by
  let d := inducedFlagData p N r zF zD
  let p' := fstT (fstT (fstT d))
  let N' := sndT (fstT (fstT d))
  have hev : inducedFlagPrimary F dH p N r zF zD A =
      (inducedFlagTermZB F dH).sum (size p' N' N') (pairT A d) := by
    unfold inducedFlagPrimary inducedFlagZB
    dsimp only [p', N', d]
    simp only [zt_mk_val_eq, ZB.subst_sum, subst_size, subst_pairT,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]
  have hp' : Γ ⊢[PRAAx] p' ≐ p := by ipra_eval [d, inducedFlagData]
  have hN' : Γ ⊢[PRAAx] N' ≐ N := by ipra_eval [d, inducedFlagData]
  have hsz : Γ ⊢[PRAAx] size p' N' N' ≐ size p N N := by ipra_rw [hp', hN'] using [subst_size]
  exact zb_sum_congr_params (inducedFlagTermZB F dH) hsz (.eqRefl _)

/-- 11. Value at the identity matrix:
`inducedFlagPrimary F dH I_N = |GL_N(𝔽_p)| · flagPrimaryProd F dH I_N`. -/
theorem inducedFlagPrimary_at_unit {F dH : PTm 2} {p N r zF zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF) :
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary F dH p N r zF zD (unit p N))
      (ZT.ofNat (glOrder p N) * flagPrimaryProd F dH p N r zF (unit p N) zD) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hgl_u := isGL_unit p N h2
  have hpres_u : Γ ⊢[PRAAx] preservesFlag F p N r (unit p N) zF := by
    unfold preservesFlag
    ipra_enter [_hj] with [h2] using [subst_le, subst_preservesSubspace, subst_unit, subst_pairT]
    exact LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.preservesSubspace_unit h2
  have hstab_u : Γ ⊢[PRAAx] inst2 (flagStabInd F) (unit p N) (flagStabData p N r zF) ≐ one :=
    (flagStabInd_eq_one_iff hp hF hgl_u.andE₁).mpr (.andI hgl_u hpres_u)
  have heq_sum := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD (unit p N)
  have hscale := ZB.toZ_sum_scale (Γ := Γ) (inducedFlagTermZB F dH)
    (⟨frameIndBody, (zero : PTm 2)⟩ : ZB)
    (flagPrimaryProd F dH p N r zF (unit p N) zD)
    (size p N N) (pairT (unit p N) (inducedFlagData p N r zF zD)) (frameIndData p N N) ?_
  · have hgl := frameTest_zb_sum_eq_glOrder p N hp
    apply ZT.derive
    rw [ZT.toZ_eq heq_sum, hscale, ZT.toZ_mul, ZT.toZ_eq hgl]
    ring
  · ipra_enter [hH] with [h2, hstab_u]
      using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_flagPrimaryProd, subst_unit,
             subst_pairT, subst_inducedFlagData, subst_frameIndData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zD1 := Syn.shift zD; let H : PTm (n + 1) := var 0
    let ΔH := lt H (size p1 N1 N1) :: Γ.map Fm.shift
    have htv := inducedFlagTermZB_val (Γ := ΔH) F dH p1 N1 r1 zF1 zD1 (unit p1 N1) H
    have hft_val : ΔH ⊢[PRAAx] ZT.eq ((⟨frameIndBody, (zero : PTm 2)⟩ : ZB).val H (frameIndData p1 N1 N1))
        (ZT.ofNat (frameTest p1 N1 N1 H)) := by
      apply ZT.derive
      have e1 := frameIndBody_at (Γ := ΔH) p1 N1 N1 H
      have e2 : ΔH ⊢[PRAAx] inst2 (zero : PTm 2) H (frameIndData p1 N1 N1) ≐ zero := by simp only [inst2_unfold, PTm.subst_zero]; exact .eqRefl zero
      rw [zb_val_mk_eq]
      simp only [ZT.toZ, ZT.ofNat, natEq e1, natEq e2]
    refine .orE (frameTest_cases p1 N1 N1 H) ?_ ?_
    · let ΔH0 := (frameTest p1 N1 N1 H ≐ zero) :: ΔH
      have h0L : ΔH0 ⊢[PRAAx] ZT.eq
          (ZT.ofNat (frameTest p1 N1 N1 H * inst2 (flagStabInd F) (conjugate p1 N1 (frameInverse p1 N1 N1 H) H (unit p1 N1)) (flagStabData p1 N1 r1 zF1)) *
            flagPrimaryProd F dH p1 N1 r1 zF1 (conjugate p1 N1 (frameInverse p1 N1 N1 H) H (unit p1 N1)) zD1)
          (ZT.ofNat zero) :=
        zt_eq_trans (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left Prf.hyp0)) zt_eq_refl) (zt_eq_zero_mul_left _)
      have h0R : ΔH0 ⊢[PRAAx] ZT.eq
          (flagPrimaryProd F dH p1 N1 r1 zF1 (unit p1 N1) zD1 * ZT.ofNat (frameTest p1 N1 N1 H))
          (ZT.ofNat zero) :=
        zt_eq_trans (zt_mul_congr zt_eq_refl (zt_ofNat_congr Prf.hyp0)) (zt_eq_mul_zero_right _)
      exact zt_eq_trans htv.wk (zt_eq_trans h0L (zt_eq_symm (zt_eq_trans (zt_mul_congr zt_eq_refl hft_val.wk) h0R)))
    · have hHgl : _ ⊢[PRAAx] isGL p1 N1 H := .andI hH.wk Prf.hyp0
      have hbcH := isGL_basisChange h2.wk hHgl
      have hcu : _ ⊢[PRAAx] conjugate p1 N1 (frameInverse p1 N1 N1 H) H (unit p1 N1) ≐ unit p1 N1 :=
        (mul_eq p1 N1 N1 N1 (mul_unit h2.wk hbcH.andE₂.andE₁) (.eqRefl H)).eqTrans hbcH.andE₂.andE₂
      have hind1 : ((frameTest p1 N1 N1 H ≐ one) :: ΔH) ⊢[PRAAx]
          frameTest p1 N1 N1 H * inst2 (flagStabInd F) (conjugate p1 N1 (frameInverse p1 N1 N1 H) H (unit p1 N1)) (flagStabData p1 N1 r1 zF1) ≐
          frameTest p1 N1 N1 H :=
        (congrMul (.eqRefl _) ((congrInst2 (flagStabInd F) hcu (.eqRefl _)).eqTrans hstab_u.wk)).eqTrans (Common.mul_one_right _)
      have hp_eq := congr_flagPrimaryProd (Γ := (frameTest p1 N1 N1 H ≐ one) :: ΔH) (F := F) (dH := dH) (p := p1) (N := N1) (r := r1) (zF := zF1) (zD := zD1) hcu
      apply ZT.derive
      change ZT.toZ ((frameTest p1 N1 N1 H ≐ one) :: ΔH)
          ((inducedFlagTermZB F dH).val H (pairT (unit p1 N1) (inducedFlagData p1 N1 r1 zF1 zD1))) =
        ZT.toZ ((frameTest p1 N1 N1 H ≐ one) :: ΔH)
          (flagPrimaryProd F dH p1 N1 r1 zF1 (unit p1 N1) zD1 *
            ({ pos := frameIndBody, neg := zero } : ZB).val H (frameIndData p1 N1 N1))
      have htv1 := htv.wk (ψ := frameTest p1 N1 N1 H ≐ one)
      have hft1 := hft_val.wk (ψ := frameTest p1 N1 N1 H ≐ one)
      rw [ZT.toZ_eq htv1, ZT.toZ_mul, ZT.toZ_eq (zt_ofNat_congr hind1), ZT.toZ_eq hp_eq,
        ZT.toZ_mul, ZT.toZ_eq hft1]
      ring

/-- 12. Conjugation invariance: `inducedFlagPrimary` is a class function on `GL_N(𝔽_p)`. -/
theorem inducedFlagPrimary_conjugate_eq {F dH : PTm 2} {p N r zF zD g A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] isGL p N g) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    let gInv := frameInverse p N N g
    Γ ⊢[PRAAx] ZT.eq
      (inducedFlagPrimary F dH p N r zF zD (conjugate p N g gInv A))
      (inducedFlagPrimary F dH p N r zF zD A) := by
  intro gInv
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hbcg := isGL_basisChange h2 hg
  have hgInv_gl : Γ ⊢[PRAAx] isGL p N gInv :=
    isGL_of_left_inv hbcg.andE₂.andE₁ hbcg.andE₁ (basisChange_reverse h2 hbcg)
  let d := inducedFlagData p N r zF zD
  let Ag := conjugate p N g gInv A
  have hL := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD Ag
  have hR := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD A
  have hperm := mulLeft_permutes h2 hbcg
  have hreidx : Γ ⊢[PRAAx] ZT.eq
      ((inducedFlagTermZB F dH).sum (size p N N) (pairT A d))
      ((inducedFlagTermZB F dH).sum (size p N N) (pairT Ag d)) := by
    refine signed_sum (embeds_of_permutes hperm) ?_
    dsimp only [gInv, Ag, d] at hgInv_gl hbcg ⊢
    ipra_enter [hH] with [h2, h1, hg, hgInv_gl, hbcg, hA]
      using [subst_lt, subst_size, subst_inst2, subst_mulLeftData, subst_pairT,
             subst_inducedFlagData, subst_conjugate, subst_frameInverse,
             subst_isGL, subst_basisChange, subst_frameTest, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zD1 := Syn.shift zD; let g1 := Syn.shift g
    let gInv1 := frameInverse p1 N1 N1 g1; let A1 := Syn.shift A; let H : PTm (n + 1) := var 0
    let gH := mul p1 N1 N1 N1 g1 H
    let ΔH := lt H (size p1 N1 N1) :: Γ.map Fm.shift
    have hgH_eq := mulLeftBody_at (Γ := ΔH) p1 N1 g1 gInv1 H
    have htvL := inducedFlagTermZB_val (Γ := ΔH) F dH p1 N1 r1 zF1 zD1 (conjugate p1 N1 g1 gInv1 A1)
      (inst2 mulLeftBody H (mulLeftData p1 N1 g1 gInv1))
    have htvR := inducedFlagTermZB_val (Γ := ΔH) F dH p1 N1 r1 zF1 zD1 A1 H
    have hft_eq : ΔH ⊢[PRAAx] frameTest p1 N1 N1 gH ≐ frameTest p1 N1 N1 H := by
      refine .orE (frameTest_cases p1 N1 N1 H) ?_ ?_
      · have hgH0 : (frameTest p1 N1 N1 H ≐ zero) :: ΔH ⊢[PRAAx] frameTest p1 N1 N1 gH ≐ zero := by
          refine .orE (frameTest_cases p1 N1 N1 gH) Prf.hyp0 ?_
          let ΔH01 := (frameTest p1 N1 N1 gH ≐ one) :: (frameTest p1 N1 N1 H ≐ zero) :: ΔH
          have hH_rec : ΔH01 ⊢[PRAAx] mul p1 N1 N1 N1 gInv1 gH ≐ H :=
            (mat_mul_assoc N1 N1 N1 N1 gInv1 g1 H h1.wk.wk).eqSymm.eqTrans
              ((mul_eq p1 N1 N1 N1 hbcg.wk.wk.andE₂.andE₂ (.eqRefl H)).eqTrans (unit_mul h2.wk.wk hH.wk.wk))
          have hgl_H := isGL_mul (Γ := ΔH01) h2.wk.wk hgInv_gl.wk.wk (.andI (mul_lt N1 N1 N1 g1 H h1.wk.wk) Prf.hyp0)
          have hft_rec : ΔH01 ⊢[PRAAx] frameTest p1 N1 N1 (mul p1 N1 N1 N1 gInv1 gH) ≐ frameTest p1 N1 N1 H :=
            frameTest_congr_mat hH_rec
          exact eq_one_zero_bot _ (hft_rec.eqSymm.eqTrans hgl_H.andE₂) Prf.hyp1
        exact hgH0.eqTrans Prf.hyp0.eqSymm
      · have hgl_gH := isGL_mul h2.wk hg.wk (.andI hH.wk Prf.hyp0)
        exact hgl_gH.andE₂.eqTrans Prf.hyp0.eqSymm
    refine .orE (frameTest_cases p1 N1 N1 H) ?_ ?_
    · let ΔH0 := (frameTest p1 N1 N1 H ≐ zero) :: ΔH
      have h0L : ΔH0 ⊢[PRAAx] ZT.eq
          ((inducedFlagTermZB F dH).val (inst2 mulLeftBody H (mulLeftData p1 N1 g1 gInv1))
            (pairT (conjugate p1 N1 g1 gInv1 A1) (inducedFlagData p1 N1 r1 zF1 zD1)))
          (ZT.ofNat zero) := by
        have hft_i0 : ΔH0 ⊢[PRAAx] frameTest p1 N1 N1 (inst2 mulLeftBody H (mulLeftData p1 N1 g1 gInv1)) ≐ zero :=
          (frameTest_congr_mat hgH_eq.wk).eqTrans (hft_eq.wk.eqTrans Prf.hyp0)
        exact zt_eq_trans htvL.wk (zt_eq_trans
          (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left hft_i0)) zt_eq_refl)
          (zt_eq_zero_mul_left _))
      have h0R : ΔH0 ⊢[PRAAx] ZT.eq
          ((inducedFlagTermZB F dH).val H (pairT A1 (inducedFlagData p1 N1 r1 zF1 zD1)))
          (ZT.ofNat zero) :=
        zt_eq_trans htvR.wk (zt_eq_trans
          (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left Prf.hyp0)) zt_eq_refl)
          (zt_eq_zero_mul_left _))
      exact zt_eq_trans h0R (zt_eq_symm h0L)
    · let ΔH1 := (frameTest p1 N1 N1 H ≐ one) :: ΔH
      have hHgl : ΔH1 ⊢[PRAAx] isGL p1 N1 H := .andI hH.wk Prf.hyp0
      have hbcH := isGL_basisChange h2.wk hHgl
      have hinv_gH := frameInverse_mul h2.wk hg.wk hHgl
      have hconj_eq : ΔH1 ⊢[PRAAx]
          conjugate p1 N1 (frameInverse p1 N1 N1 gH) gH (conjugate p1 N1 g1 gInv1 A1) ≐
          conjugate p1 N1 (frameInverse p1 N1 N1 H) H A1 := by
        unfold conjugate
        let Ag1 := mul p1 N1 N1 N1 (mul p1 N1 N1 N1 g1 A1) gInv1
        have ha1 := mul_eq (Γ := ΔH1) p1 N1 N1 N1 (mul_eq (Γ := ΔH1) p1 N1 N1 N1 hinv_gH (.eqRefl Ag1)) (.eqRefl gH)
        have ha2 := mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 (frameInverse p1 N1 N1 H) gInv1 Ag1 h1.wk
        have ha3 := (mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 gInv1 (mul p1 N1 N1 N1 g1 A1) gInv1 h1.wk).eqSymm
        have ha4 := (mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 gInv1 g1 A1 h1.wk).eqSymm
        have hs1 := (mul_eq (Γ := ΔH1) p1 N1 N1 N1 hbcg.wk.andE₂.andE₂ (.eqRefl A1)).eqTrans
          (unit_mul (Γ := ΔH1) h2.wk hA.wk)
        have hL_part : ΔH1 ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 H) gInv1) Ag1 ≐
            mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 H) A1) gInv1 :=
          ha2.eqTrans ((mul_eq (Γ := ΔH1) p1 N1 N1 N1 (.eqRefl _)
            (ha3.eqTrans (mul_eq (Γ := ΔH1) p1 N1 N1 N1 (ha4.eqTrans hs1) (.eqRefl _)))).eqTrans
            (mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 (frameInverse p1 N1 N1 H) A1 gInv1 h1.wk).eqSymm)
        have ha5 := mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 H) A1) gInv1 gH h1.wk
        have ha6 := (mat_mul_assoc (Γ := ΔH1) N1 N1 N1 N1 gInv1 g1 H h1.wk).eqSymm
        have hs2 := (mul_eq (Γ := ΔH1) p1 N1 N1 N1 hbcg.wk.andE₂.andE₂ (.eqRefl H)).eqTrans
          (unit_mul (Γ := ΔH1) h2.wk hH.wk)
        exact ha1.eqTrans ((mul_eq (Γ := ΔH1) p1 N1 N1 N1 hL_part (.eqRefl gH)).eqTrans
          (ha5.eqTrans (mul_eq (Γ := ΔH1) p1 N1 N1 N1 (.eqRefl _) (ha6.eqTrans hs2))))
      have htvL' : ΔH1 ⊢[PRAAx] ZT.eq
          ((inducedFlagTermZB F dH).val (inst2 mulLeftBody H (mulLeftData p1 N1 g1 gInv1))
            (pairT (conjugate p1 N1 g1 gInv1 A1) (inducedFlagData p1 N1 r1 zF1 zD1)))
          (ZT.ofNat (frameTest p1 N1 N1 gH * inst2 (flagStabInd F) (conjugate p1 N1 (frameInverse p1 N1 N1 gH) gH (conjugate p1 N1 g1 gInv1 A1)) (flagStabData p1 N1 r1 zF1)) *
            flagPrimaryProd F dH p1 N1 r1 zF1 (conjugate p1 N1 (frameInverse p1 N1 N1 gH) gH (conjugate p1 N1 g1 gInv1 A1)) zD1) := by
        apply ZT.derive
        have e1 := ZT.toZ_eq (Γ := ΔH1) htvL.wk
        rw [e1]; simp only [ZT.toZ_mul, ZT.toZ_ofNat]
        have hgH1 : ΔH1 ⊢[PRAAx] inst2 mulLeftBody H (mulLeftData p1 N1 g1 gInv1) ≐ gH := hgH_eq.wk
        have ep := frameTest_congr_mat (p := p1) (N := N1) hgH1
        have ec := conjSelf_congr_mat (p := p1) (N := N1) (A := conjugate p1 N1 g1 gInv1 A1) hgH1
        have es := congrInst2 (flagStabInd F) ec (.eqRefl (flagStabData p1 N1 r1 zF1))
        have efp := congr_flagPrimaryProd (F := F) (dH := dH) (p := p1) (N := N1) (r := r1) (zF := zF1) (zD := zD1) ec
        rw [natEq (congrMul ep es), ZT.toZ_eq efp]
      have hind := congrMul (Γ := ΔH1) hft_eq.wk (congrInst2 (flagStabInd F) hconj_eq (.eqRefl (flagStabData p1 N1 r1 zF1)))
      have hfp := congr_flagPrimaryProd (F := F) (dH := dH) (p := p1) (N := N1) (r := r1) (zF := zF1) (zD := zD1) hconj_eq
      exact zt_eq_trans htvR.wk (zt_eq_symm (zt_eq_trans htvL' (zt_mul_congr (zt_ofNat_congr hind) hfp)))
  exact zt_eq_trans hL (zt_eq_trans (zt_eq_symm hreidx) (zt_eq_symm hR))

/-- 13. `inducedFlagPrimary` vanishes identically outside `GL_N(𝔽_p)`. -/
theorem inducedFlagPrimary_zero_of_not_isGL {F dH : PTm 2} {p N r zF zD A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hnot : Γ ⊢[PRAAx] neg (isGL p N A)) :
    Γ ⊢[PRAAx] ZT.eq (inducedFlagPrimary F dH p N r zF zD A) (ZT.ofNat zero) := by
  have heq := inducedFlagPrimary_eq_sum (Γ := Γ) F dH p N r zF zD A
  apply ZT.derive
  rw [ZT.toZ_eq heq]
  refine (ZB.toZ_sum_zero_of_all _ _ _ ?_).trans (by simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero])
  ipra_enter [hH] with [hp, hF, hA, hnot]
    using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
  let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
  let zF1 := Syn.shift zF; let zD1 := Syn.shift zD; let A1 := Syn.shift A; let H : PTm (n + 1) := var 0
  let ΔH := lt H (size p1 N1 N1) :: Γ.map Fm.shift
  have htv := inducedFlagTermZB_val (Γ := ΔH) F dH p1 N1 r1 zF1 zD1 A1 H
  refine .orE (frameTest_cases p1 N1 N1 H) ?_ ?_
  · exact zt_eq_trans htv.wk (zt_eq_trans
      (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left Prf.hyp0)) zt_eq_refl)
      (zt_eq_zero_mul_left _))
  · have hHgl : _ ⊢[PRAAx] isGL p1 N1 H := .andI hH.wk Prf.hyp0
    have hbcH := isGL_basisChange hp.wk.andE₁ hHgl
    have hB_lt : (frameTest p1 N1 N1 H ≐ one) :: ΔH ⊢[PRAAx] lt (conjugate p1 N1 (frameInverse p1 N1 N1 H) H A1) (size p1 N1 N1) :=
      conjugate_lt N1 (frameInverse p1 N1 N1 H) H A1 (le_trans Common.one_le_two hp.wk.andE₁)
    refine .orE (flagStabInd_cases F p1 N1 r1 zF1 (conjugate p1 N1 (frameInverse p1 N1 N1 H) H A1)) ?_ ?_
    · exact zt_eq_trans htv.wk.wk (zt_eq_trans
        (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_right Prf.hyp0)) zt_eq_refl)
        (zt_eq_zero_mul_left _))
    · have hB_gl := ((flagStabInd_eq_one_iff hp.wk.wk hF.wk.wk hB_lt.wk).mp Prf.hyp0).andE₁
      have hA_gl := (isGL_conjugate_iff hp.wk.wk.andE₁ hbcH.wk hA.wk.wk).mp hB_gl
      exact .botE _ (hnot.wk.wk.impE hA_gl)

/-! ## Section 3 — Exact `GL_N(𝔽_p)` inner product, missing-label orthogonality & squarefree self-norm (3 theorems) -/

/-- Pointwise product of two induced primary flag class functions under parameter
`pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)`. -/
def inducedPairZB (F G dHF dHG : PTm 2) : ZB :=
  let A := var 0
  let dF := fstT (var 1)
  let dG := sndT (var 1)
  let v := (inducedFlagZB F dHF).val A dF * (inducedFlagZB G dHG).val A dG
  ⟨v.pos, v.neg⟩

private theorem inducedPairZB_val (F G dHF dHG : PTm 2) (p N r zF s zG zDF zDG A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).val A
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      (inducedFlagPrimary F dHF p N r zF zDF A * inducedFlagPrimary G dHG p N s zG zDG A) := by
  let z := pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)
  have hev : (inducedPairZB F G dHF dHG).val A z =
      (inducedFlagZB F dHF).val A (fstT z) * (inducedFlagZB G dHG).val A (sndT z) := by
    unfold inducedPairZB
    simp only [zt_mk_val_eq, ZT.subst_mul, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]
  exact zt_mul_congr
    (zb_val_congr_params (inducedFlagZB F dHF) (.eqRefl A) (fst_pair _ _))
    (zb_val_congr_params (inducedFlagZB G dHG) (.eqRefl A) (snd_pair _ _))

/-- Summand over `K = var 0` in the reduced two-flag pairing sum:
`[K ∈ GL_N] · ∑_{A ∈ Stab(F) ∩ Stab(K·G)} Φ_F(A) Φ_{K·G}(A)`. -/
def transTwoFlagPairZB (F G dHF dHG : PTm 2) : ZB :=
  let K := var 0
  let z := var 1
  let p := fstT (fstT (fstT (fstT z)))
  let N := sndT (fstT (fstT (fstT z)))
  let r := fstT (sndT (fstT (fstT z)))
  let zF := sndT (sndT (fstT (fstT z)))
  let s := fstT (sndT (fstT z))
  let zG := sndT (sndT (fstT z))
  let zDF := fstT (sndT z)
  let zDG := sndT (sndT z)
  let zKG := transFlagData p N K zG
  let pairSum := (indScaleZB (twoFlagJointStabInd F (transFlag G))
    (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p N N)
      (pairT (twoFlagJointStabData p N r s zF zKG)
        (twoFlagPrimaryPairData p N r zF s zKG zDF zDG))
  let v := ZT.ofNat (frameTest p N N K) * pairSum
  ⟨v.pos, v.neg⟩

private theorem transTwoFlagPairZB_val (F G dHF dHG : PTm 2)
    (p N r zF s zG zDF zDG K : PTm n) :
    let zKG := transFlagData p N K zG
    Γ ⊢[PRAAx] ZT.eq
      ((transTwoFlagPairZB F G dHF dHG).val K (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
      (ZT.ofNat (frameTest p N N K) *
        (indScaleZB (twoFlagJointStabInd F (transFlag G))
          (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p N N)
          (pairT (twoFlagJointStabData p N r s zF zKG)
            (twoFlagPrimaryPairData p N r zF s zKG zDF zDG))) := by
  intro zKG
  let z := twoFlagPrimaryPairData p N r zF s zG zDF zDG
  let p' := fstT (fstT (fstT (fstT z)))
  let N' := sndT (fstT (fstT (fstT z)))
  let r' := fstT (sndT (fstT (fstT z)))
  let zF' := sndT (sndT (fstT (fstT z)))
  let s' := fstT (sndT (fstT z))
  let zG' := sndT (sndT (fstT z))
  let zDF' := fstT (sndT z)
  let zDG' := sndT (sndT z)
  let zKG' := transFlagData p' N' K zG'
  have hev : (transTwoFlagPairZB F G dHF dHG).val K z =
      ZT.ofNat (frameTest p' N' N' K) *
        (indScaleZB (twoFlagJointStabInd F (transFlag G))
          (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p' N' N')
          (pairT (twoFlagJointStabData p' N' r' s' zF' zKG')
            (twoFlagPrimaryPairData p' N' r' zF' s' zKG' zDF' zDG')) := by
    unfold transTwoFlagPairZB
    dsimp only [p', N', r', zF', s', zG', zDF', zDG', zKG']
    simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_sum, subst_size,
      subst_pairT, subst_twoFlagJointStabData, subst_twoFlagPrimaryPairData,
      subst_transFlagData, subst_frameTest, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]
  have hp' : Γ ⊢[PRAAx] p' ≐ p := by ipra_eval [z, twoFlagPrimaryPairData]
  have hN' : Γ ⊢[PRAAx] N' ≐ N := by ipra_eval [z, twoFlagPrimaryPairData]
  have hr' : Γ ⊢[PRAAx] r' ≐ r := by ipra_eval [z, twoFlagPrimaryPairData]
  have hzF' : Γ ⊢[PRAAx] zF' ≐ zF := by ipra_eval [z, twoFlagPrimaryPairData]
  have hs' : Γ ⊢[PRAAx] s' ≐ s := by ipra_eval [z, twoFlagPrimaryPairData]
  have hzG' : Γ ⊢[PRAAx] zG' ≐ zG := by ipra_eval [z, twoFlagPrimaryPairData]
  have hzDF' : Γ ⊢[PRAAx] zDF' ≐ zDF := by ipra_eval [z, twoFlagPrimaryPairData]
  have hzDG' : Γ ⊢[PRAAx] zDG' ≐ zDG := by ipra_eval [z, twoFlagPrimaryPairData]
  have hft : Γ ⊢[PRAAx] frameTest p' N' N' K ≐ frameTest p N N K := by
    ipra_rw [hp', hN'] using [subst_frameTest]
  have hsz : Γ ⊢[PRAAx] size p' N' N' ≐ size p N N := by ipra_rw [hp', hN'] using [subst_size]
  have hkg : Γ ⊢[PRAAx] zKG' ≐ zKG :=
    congrPairT (congrPairT hp' hN') (congrPairT (.eqRefl K) hzG')
  have hjs : Γ ⊢[PRAAx] twoFlagJointStabData p' N' r' s' zF' zKG' ≐
      twoFlagJointStabData p N r s zF zKG :=
    congrPairT (congrPairT (congrPairT hp' hN') (congrPairT hr' hs')) (congrPairT hzF' hkg)
  have hpp : Γ ⊢[PRAAx] twoFlagPrimaryPairData p' N' r' zF' s' zKG' zDF' zDG' ≐
      twoFlagPrimaryPairData p N r zF s zKG zDF zDG :=
    congrPairT (congrPairT (congrPairT (congrPairT hp' hN') (congrPairT hr' hzF')) (congrPairT hs' hkg))
      (congrPairT hzDF' hzDG')
  exact zt_mul_congr (zt_ofNat_congr hft)
    (zb_sum_congr_params (indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG))
      hsz (congrPairT hjs hpp))

/-- First Fubini 3-body: `t_F(A, H₁) * Ξ_G(A)` indexed by `(A, H₁)` under parameter
`pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)`. -/
private def fubini1ZB3 (F G dHF dHG : PTm 2) : ZB3 :=
  let A := var 0
  let H1 := var 1
  let z := var 2
  let dF := fstT z
  let dG := sndT z
  let v := (inducedFlagTermZB F dHF).val H1 (pairT A dF) * (inducedFlagZB G dHG).val A dG
  ⟨v.pos, v.neg⟩

/-- Second Fubini 3-body: `[A ∈ Stab(F)] · Φ_F(A) · t_G(A, K)` indexed by `(A, K)` under
parameter `twoFlagPrimaryPairData p N r zF s zG zDF zDG`. -/
private def fubini2ZB3 (F G dHF dHG : PTm 2) : ZB3 :=
  let A := var 0
  let K := var 1
  let z := var 2
  let p := fstT (fstT (fstT (fstT z)))
  let N := sndT (fstT (fstT (fstT z)))
  let r := fstT (sndT (fstT (fstT z)))
  let zF := sndT (sndT (fstT (fstT z)))
  let s := fstT (sndT (fstT z))
  let zG := sndT (sndT (fstT z))
  let zDF := fstT (sndT z)
  let zDG := sndT (sndT z)
  let vF := ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p N r zF)) * flagPrimaryProd F dHF p N r zF A zDF
  let vG := (inducedFlagTermZB G dHG).val K (pairT A (inducedFlagData p N s zG zDG))
  let v := vF * vG
  ⟨v.pos, v.neg⟩

private theorem inst2_zero_eq (i x : PTm n) : Γ ⊢[PRAAx] inst2 (zero : PTm 2) i x ≐ zero := by
  simp only [inst2, PTm.subst_zero]
  exact .eqRefl zero

private theorem groth_sub_eq_toZ (u : ZT n) :
    Groth.ι (Q.mk Γ u.pos) - Groth.ι (Q.mk Γ u.neg) = ZT.toZ Γ u := rfl

private theorem fubini1ZB3_val_eq (F G dHF dHG : PTm 2) {p N r zF s zG zDF zDG A H : PTm n} :
    let dF := inducedFlagData p N r zF zDF
    let dG := inducedFlagData p N s zG zDG
    Γ ⊢[PRAAx] ZT.eq
      (⟨inst3 (fubini1ZB3 F G dHF dHG).pos A H (pairT dF dG),
        inst3 (fubini1ZB3 F G dHF dHG).neg A H (pairT dF dG)⟩ : ZT n)
      ((inducedFlagTermZB F dHF).val H (pairT A dF) * inducedFlagPrimary G dHG p N s zG zDG A) := by
  intro dF dG
  have hev : (⟨inst3 (fubini1ZB3 F G dHF dHG).pos A H (pairT dF dG),
        inst3 (fubini1ZB3 F G dHF dHG).neg A H (pairT dF dG)⟩ : ZT n) =
      (inducedFlagTermZB F dHF).val H (pairT A (fstT (pairT dF dG))) *
        (inducedFlagZB G dHG).val A (sndT (pairT dF dG)) := by
    refine congrArg₂ ZT.mk ?_ ?_ <;> dsimp only [inst3, fubini1ZB3]
    · rw [← zt_subst_pos, ZT.subst_mul]
      simp only [ZB.subst_val, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl
    · rw [← zt_subst_neg, ZT.subst_mul]
      simp only [ZB.subst_val, subst_pairT, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl
  rw [hev]
  exact zt_mul_congr
    (zb_val_congr_params (inducedFlagTermZB F dHF) (.eqRefl H) (congrPairT (.eqRefl A) (fst_pair dF dG)))
    (zb_val_congr_params (inducedFlagZB G dHG) (.eqRefl A) (snd_pair dF dG))

private theorem fubini2ZB3_val_eq (F G dHF dHG : PTm 2) {p N r zF s zG zDF zDG A K : PTm n} :
    let zP := twoFlagPrimaryPairData p N r zF s zG zDF zDG
    Γ ⊢[PRAAx] ZT.eq
      (⟨inst3 (fubini2ZB3 F G dHF dHG).pos A K zP,
        inst3 (fubini2ZB3 F G dHF dHG).neg A K zP⟩ : ZT n)
      ((ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p N r zF)) * flagPrimaryProd F dHF p N r zF A zDF) *
        (inducedFlagTermZB G dHG).val K (pairT A (inducedFlagData p N s zG zDG))) := by
  intro zP
  let p' := fstT (fstT (fstT (fstT zP)))
  let N' := sndT (fstT (fstT (fstT zP)))
  let r' := fstT (sndT (fstT (fstT zP)))
  let zF' := sndT (sndT (fstT (fstT zP)))
  let s' := fstT (sndT (fstT zP))
  let zG' := sndT (sndT (fstT zP))
  let zDF' := fstT (sndT zP)
  let zDG' := sndT (sndT zP)
  have hev : (⟨inst3 (fubini2ZB3 F G dHF dHG).pos A K zP,
        inst3 (fubini2ZB3 F G dHF dHG).neg A K zP⟩ : ZT n) =
      (ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p' N' r' zF')) *
        flagPrimaryProd F dHF p' N' r' zF' A zDF') *
        (inducedFlagTermZB G dHG).val K (pairT A (inducedFlagData p' N' s' zG' zDG')) := by
    refine congrArg₂ ZT.mk ?_ ?_ <;> dsimp only [inst3, fubini2ZB3]
    · rw [← zt_subst_pos, ZT.subst_mul, ZT.subst_mul, ZT.subst_ofNat]
      simp only [ZB.subst_val, subst_pairT, subst_flagPrimaryProd, subst_flagStabData,
        subst_inducedFlagData, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl
    · rw [← zt_subst_neg, ZT.subst_mul, ZT.subst_mul, ZT.subst_ofNat]
      simp only [ZB.subst_val, subst_pairT, subst_flagPrimaryProd, subst_flagStabData,
        subst_inducedFlagData, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl
  rw [hev]
  have e_p : Γ ⊢[PRAAx] p' ≐ p := by ipra_eval [p', zP, twoFlagPrimaryPairData]
  have e_N : Γ ⊢[PRAAx] N' ≐ N := by ipra_eval [N', zP, twoFlagPrimaryPairData]
  have e_r : Γ ⊢[PRAAx] r' ≐ r := by ipra_eval [r', zP, twoFlagPrimaryPairData]
  have e_zF : Γ ⊢[PRAAx] zF' ≐ zF := by ipra_eval [zF', zP, twoFlagPrimaryPairData]
  have e_s : Γ ⊢[PRAAx] s' ≐ s := by ipra_eval [s', zP, twoFlagPrimaryPairData]
  have e_zG : Γ ⊢[PRAAx] zG' ≐ zG := by ipra_eval [zG', zP, twoFlagPrimaryPairData]
  have e_zDF : Γ ⊢[PRAAx] zDF' ≐ zDF := by ipra_eval [zDF', zP, twoFlagPrimaryPairData]
  have e_zDG : Γ ⊢[PRAAx] zDG' ≐ zDG := by ipra_eval [zDG', zP, twoFlagPrimaryPairData]
  have es_d : Γ ⊢[PRAAx] flagStabData p' N' r' zF' ≐ flagStabData p N r zF := by
    ipra_rw [e_p, e_N, e_r, e_zF] using [subst_flagStabData]
  have eg_d : Γ ⊢[PRAAx] inducedFlagData p' N' s' zG' zDG' ≐ inducedFlagData p N s zG zDG :=
    congrPairT (congrPairT (congrPairT e_p e_N) (congrPairT e_s e_zG)) e_zDG
  exact zt_mul_congr
    (zt_mul_congr
      (zt_ofNat_congr (congrInst2 (flagStabInd F) (.eqRefl A) es_d))
      (flagPrimaryProd_congr_params F dHF e_p e_N e_r e_zF (.eqRefl A) e_zDF))
    (zb_val_congr_params (inducedFlagTermZB G dHG) (.eqRefl K) (congrPairT (.eqRefl A) eg_d))

/-- 14. Exact `GL_N(𝔽_p)` inner-product reduction to a sum of fixed two-flag pairings over `K ∈ GL_N(𝔽_p)`:
`∑_A Ξ_F(A) Ξ_G(A) = |GL_N(𝔽_p)| · ∑_{K ∈ GL_N} ∑_{A ∈ Stab(F) ∩ Stab(K · G)} Φ_F(A) Φ_{K · G}(A)`. -/
theorem inducedFlagPrimary_inner_eq_twoFlag_sum {F G dHF dHG : PTm 2}
    {p N r zF s zG zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hvG_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))))) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N s zG zDG)))
      (ZT.ofNat (glOrder p N) *
        (transTwoFlagPairZB F G dHF dHG).sum (size p N N)
          (twoFlagPrimaryPairData p N r zF s zG zDF zDG)) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  let M := size p N N
  let dF := inducedFlagData p N r zF zDF
  let dG := inducedFlagData p N s zG zDG
  let z12 := pairT dF dG
  let zP := twoFlagPrimaryPairData p N r zF s zG zDF zDG
  let I0ZB : ZB :=
    let A := var 0
    let z := var 1
    let p' := fstT (fstT (fstT (fstT z)))
    let N' := sndT (fstT (fstT (fstT z)))
    let r' := fstT (sndT (fstT (fstT z)))
    let zF' := sndT (sndT (fstT (fstT z)))
    let s' := fstT (sndT (fstT z))
    let zG' := sndT (sndT (fstT z))
    let zDF' := fstT (sndT z)
    let zDG' := sndT (sndT z)
    let v := ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p' N' r' zF')) *
      flagPrimaryProd F dHF p' N' r' zF' A zDF' *
      inducedFlagPrimary G dHG p' N' s' zG' zDG' A
    ⟨v.pos, v.neg⟩
  have hI0_val : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' r' zF' s' zG' zDF' zDG' A : PTm m),
      Δ ⊢[PRAAx] ZT.eq (I0ZB.val A (twoFlagPrimaryPairData p' N' r' zF' s' zG' zDF' zDG'))
        (ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p' N' r' zF')) *
          flagPrimaryProd F dHF p' N' r' zF' A zDF' *
          inducedFlagPrimary G dHG p' N' s' zG' zDG' A) := by
    intro m Δ p' N' r' zF' s' zG' zDF' zDG' A
    let z := twoFlagPrimaryPairData p' N' r' zF' s' zG' zDF' zDG'
    have hev : I0ZB.val A z =
        ZT.ofNat (inst2 (flagStabInd F) A (flagStabData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z)))) (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z)))))) *
          flagPrimaryProd F dHF (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z)))) (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z)))) A (fstT (sndT z)) *
          inducedFlagPrimary G dHG (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z)))) (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (sndT (sndT z)) A := by
      dsimp only [I0ZB]
      simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, subst_flagPrimaryProd,
        subst_inducedFlagPrimary, subst_flagStabData, subst_inst2,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hev]
    have e_p : Δ ⊢[PRAAx] fstT (fstT (fstT (fstT z))) ≐ p' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_N : Δ ⊢[PRAAx] sndT (fstT (fstT (fstT z))) ≐ N' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_r : Δ ⊢[PRAAx] fstT (sndT (fstT (fstT z))) ≐ r' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_zF : Δ ⊢[PRAAx] sndT (sndT (fstT (fstT z))) ≐ zF' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_s : Δ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ s' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_zG : Δ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ zG' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_zDF : Δ ⊢[PRAAx] fstT (sndT z) ≐ zDF' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e_zDG : Δ ⊢[PRAAx] sndT (sndT z) ≐ zDG' := by ipra_eval [z, twoFlagPrimaryPairData]
    have e1d : Δ ⊢[PRAAx] flagStabData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z)))) (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z)))) ≐ flagStabData p' N' r' zF' := by
      ipra_rw [e_p, e_N, e_r, e_zF] using [subst_flagStabData]
    have e1 := congrInst2 (flagStabInd F) (.eqRefl A) e1d
    have e2 := flagPrimaryProd_congr_params F dHF e_p e_N e_r e_zF (.eqRefl A) e_zDF
    have e3d : Δ ⊢[PRAAx] inducedFlagData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (sndT (sndT z)) ≐
        inducedFlagData p' N' s' zG' zDG' :=
      congrPairT (congrPairT (congrPairT e_p e_N) (congrPairT e_s e_zG)) e_zDG
    have e3 := zb_val_congr_params (inducedFlagZB G dHG) (.eqRefl A) e3d
    exact zt_mul_congr (zt_mul_congr (zt_ofNat_congr e1) e2) e3
  -- Step 1: Rewrite LHS as rows sum of `fubini1ZB3`, then swap via `ZB3.toZ_fubini`.
  have hstep1 : ZT.toZ Γ ((inducedPairZB F G dHF dHG).sum M z12) =
      ZT.toZ Γ ((fubini1ZB3 F G dHF dHG).rows.sum M (pairT M z12)) := by
    refine ZB.toZ_sum_congr (inducedPairZB F G dHF dHG) (fubini1ZB3 F G dHF dHG).rows z12 (pairT M z12) M ?_
    dsimp only [M, z12, dF, dG]
    ipra_enter [hA] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_size, subst_inducedFlagData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let s1 := Syn.shift s; let zG1 := Syn.shift zG
    let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let M1 := size p1 N1 N1
    let dF1 := inducedFlagData p1 N1 r1 zF1 zDF1
    let dG1 := inducedFlagData p1 N1 s1 zG1 zDG1
    let A : PTm (n + 1) := var 0
    let ΔA := lt A M1 :: Γ.map Fm.shift
    have hpv := inducedPairZB_val (Γ := ΔA) F G dHF dHG p1 N1 r1 zF1 s1 zG1 zDF1 zDG1 A
    have hfsum := inducedFlagPrimary_eq_sum (Γ := ΔA) F dHF p1 N1 r1 zF1 zDF1 A
    let rowZB : ZB := ⟨rowB (fubini1ZB3 F G dHF dHG).pos, rowB (fubini1ZB3 F G dHF dHG).neg⟩
    have hrow_eq : ZT.toZ ΔA ((fubini1ZB3 F G dHF dHG).rows.val A (pairT M1 (pairT dF1 dG1))) =
        ZT.toZ ΔA (rowZB.sum M1 (pairT A (pairT dF1 dG1))) := by
      rw [ZB.toZ_val, ZB.toZ_sum]
      have ep := oB_at (Γ := ΔA) (fubini1ZB3 F G dHF dHG).pos A M1 (pairT dF1 dG1)
      have en := oB_at (Γ := ΔA) (fubini1ZB3 F G dHF dHG).neg A M1 (pairT dF1 dG1)
      dsimp only [ZB3.rows]
      rw [natEq ep, natEq en]
    have hsc := ZB.toZ_sum_scale (Γ := ΔA) rowZB (inducedFlagTermZB F dHF)
      (inducedFlagPrimary G dHG p1 N1 s1 zG1 zDG1 A)
      M1 (pairT A (pairT dF1 dG1)) (pairT A dF1) ?_
    · apply ZT.derive
      change ZT.toZ ΔA ((inducedPairZB F G dHF dHG).val A (pairT dF1 dG1)) =
        ZT.toZ ΔA ((fubini1ZB3 F G dHF dHG).rows.val A (pairT M1 (pairT dF1 dG1)))
      rw [ZT.toZ_eq hpv, ZT.toZ_mul, ZT.toZ_eq hfsum, hrow_eq, hsc]
      ring
    · dsimp only [dF1, dG1, M1]
      ipra_enter [hH1] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT, subst_inducedFlagPrimary, subst_inducedFlagData, subst_size]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
      let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
      let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
      let A2 := Syn.shift A; let H1 : PTm (n + 2) := var 0
      let dF2 := inducedFlagData p2 N2 r2 zF2 zDF2
      let dG2 := inducedFlagData p2 N2 s2 zG2 zDG2
      let ΔAH1 := lt H1 (size p2 N2 N2) :: List.map Fm.shift ΔA
      have hp_pos := Fubini.row_pt (Γ := ΔAH1) (fubini1ZB3 F G dHF dHG).pos A2 H1 (pairT dF2 dG2)
      have hp_neg := Fubini.row_pt (Γ := ΔAH1) (fubini1ZB3 F G dHF dHG).neg A2 H1 (pairT dF2 dG2)
      have e1 := congrInst2 (inducedFlagTermZB F dHF).pos (.eqRefl H1) (congrPairT (.eqRefl A2) (fst_pair (Γ := ΔAH1) dF2 dG2))
      have e2 := congrInst2 (inducedFlagTermZB F dHF).neg (.eqRefl H1) (congrPairT (.eqRefl A2) (fst_pair (Γ := ΔAH1) dF2 dG2))
      have e3 := congrInst2 (inducedFlagZB G dHG).pos (.eqRefl A2) (snd_pair (Γ := ΔAH1) dF2 dG2)
      have e4 := congrInst2 (inducedFlagZB G dHG).neg (.eqRefl A2) (snd_pair (Γ := ΔAH1) dF2 dG2)
      have hv_pos : ΔAH1 ⊢[PRAAx] inst3 (fubini1ZB3 F G dHF dHG).pos A2 H1 (pairT dF2 dG2) ≐
          ((inducedFlagTermZB F dHF).val H1 (pairT A2 dF2) * inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2).pos := by
        change ΔAH1 ⊢[PRAAx] Syn.subst ![A2, H1, pairT dF2 dG2]
            ((inducedFlagTermZB F dHF).val (var 1) (pairT (var 0) (fstT (var 2))) *
             (inducedFlagZB G dHG).val (var 0) (sndT (var 2))).pos ≐ _
        rw [← zt_subst_pos, ZT.subst_mul]
        simp only [ZB.subst_val, subst_pairT, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        exact congrAdd (congrMul e1 e3) (congrMul e2 e4)
      have hv_neg : ΔAH1 ⊢[PRAAx] inst3 (fubini1ZB3 F G dHF dHG).neg A2 H1 (pairT dF2 dG2) ≐
          ((inducedFlagTermZB F dHF).val H1 (pairT A2 dF2) * inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2).neg := by
        change ΔAH1 ⊢[PRAAx] Syn.subst ![A2, H1, pairT dF2 dG2]
            ((inducedFlagTermZB F dHF).val (var 1) (pairT (var 0) (fstT (var 2))) *
             (inducedFlagZB G dHG).val (var 0) (sndT (var 2))).neg ≐ _
        rw [← zt_subst_neg, ZT.subst_mul]
        simp only [ZB.subst_val, subst_pairT, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        exact congrAdd (congrMul e1 e4) (congrMul e2 e3)
      apply ZT.derive
      change ZT.toZ ΔAH1 (rowZB.val H1 (pairT A2 (pairT dF2 dG2))) =
        ZT.toZ ΔAH1 (inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2 * (inducedFlagTermZB F dHF).val H1 (pairT A2 dF2))
      rw [ZB.toZ_val]; simp only [rowZB, natEq hp_pos, natEq hp_neg, natEq hv_pos, natEq hv_neg]
      have hm1 : Groth.ι (Q.mk ΔAH1 ((inducedFlagTermZB F dHF).val H1 (pairT A2 dF2) * inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2).pos) -
          Groth.ι (Q.mk ΔAH1 ((inducedFlagTermZB F dHF).val H1 (pairT A2 dF2) * inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2).neg) =
          ZT.toZ ΔAH1 ((inducedFlagTermZB F dHF).val H1 (pairT A2 dF2) * inducedFlagPrimary G dHG p2 N2 s2 zG2 zDG2 A2) := rfl
      rw [hm1, ZT.toZ_mul, ZT.toZ_mul]; ring
  have hfub1 := ZB3.toZ_fubini (Γ := Γ) (fubini1ZB3 F G dHF dHG) M M z12
  -- Step 2: Evaluate each `H₁`-column sum by conjugating `A ↦ H₁ A H₁⁻¹`.
  have hstep2 : ZT.toZ Γ ((fubini1ZB3 F G dHF dHG).cols.sum M (pairT M z12)) =
      ZT.toZ Γ (ZT.ofNat (glOrder p N)) * ZT.toZ Γ (I0ZB.sum M zP) := by
    have hsc := ZB.toZ_sum_scale (Γ := Γ) (fubini1ZB3 F G dHF dHG).cols
      (⟨frameIndBody, (zero : PTm 2)⟩ : ZB)
      (I0ZB.sum M zP) M (pairT M z12) (frameIndData p N N) ?_
    · rw [hsc, ZT.toZ_eq (frameTest_zb_sum_eq_glOrder p N hp)]
      ring
    · dsimp only [M, z12, zP, dF, dG]
      ipra_enter [hH1] with [hp, h2, h1]
        using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, ZB.subst_sum, subst_pairT, subst_size,
               subst_twoFlagPrimaryPairData, subst_frameIndData, subst_inducedFlagData]
      let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
      let zF1 := Syn.shift zF; let s1 := Syn.shift s; let zG1 := Syn.shift zG
      let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
      let M1 := size p1 N1 N1
      let dF1 := inducedFlagData p1 N1 r1 zF1 zDF1
      let dG1 := inducedFlagData p1 N1 s1 zG1 zDG1
      let zP1 := twoFlagPrimaryPairData p1 N1 r1 zF1 s1 zG1 zDF1 zDG1
      let H1 : PTm (n + 1) := var 0
      let ΔH1 := lt H1 M1 :: Γ.map Fm.shift
      let colZB : ZB := ⟨colB (fubini1ZB3 F G dHF dHG).pos, colB (fubini1ZB3 F G dHF dHG).neg⟩
      have hcol_eq : ∀ {Δ : List (Fm PTm (n + 1))},
          ZT.toZ Δ ((fubini1ZB3 F G dHF dHG).cols.val H1 (pairT M1 (pairT dF1 dG1))) =
          ZT.toZ Δ (colZB.sum M1 (pairT H1 (pairT dF1 dG1))) := by
        intro Δ
        rw [ZB.toZ_val, ZB.toZ_sum]
        dsimp only [ZB3.cols]
        rw [natEq (pB_at (Γ := Δ) (fubini1ZB3 F G dHF dHG).pos H1 M1 (pairT dF1 dG1)),
            natEq (pB_at (Γ := Δ) (fubini1ZB3 F G dHF dHG).neg H1 M1 (pairT dF1 dG1))]
      have hft_val : ΔH1 ⊢[PRAAx] ZT.eq ((⟨frameIndBody, (zero : PTm 2)⟩ : ZB).val H1 (frameIndData p1 N1 N1))
          (ZT.ofNat (frameTest p1 N1 N1 H1)) := by
        apply ZT.derive
        rw [zb_val_mk_eq]
        simp only [ZT.toZ, ZT.ofNat, natEq (frameIndBody_at (Γ := ΔH1) p1 N1 N1 H1),
          natEq (inst2_zero_eq (Γ := ΔH1) H1 (frameIndData p1 N1 N1))]
      refine .orE (frameTest_cases p1 N1 N1 H1) ?_ ?_
      · let ΔH10 := (frameTest p1 N1 N1 H1 ≐ zero) :: ΔH1
        have hft0 : ΔH10 ⊢[PRAAx] frameTest p1 N1 N1 H1 ≐ zero := Prf.hyp0
        have hz_col : ZT.toZ ΔH10 (colZB.sum M1 (pairT H1 (pairT dF1 dG1))) = 0 := by
          refine ZB.toZ_sum_zero_of_all _ _ _ ?_
          dsimp only [M1, dF1, dG1]
          ipra_enter [_hA] with [hft0]
            using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_size, subst_inducedFlagData, subst_frameTest]
          let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
          let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
          let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
          let H2 := Syn.shift H1; let A : PTm (n + 2) := var 0
          let dF2 := inducedFlagData p2 N2 r2 zF2 zDF2
          let dG2 := inducedFlagData p2 N2 s2 zG2 zDG2
          let ΔH10A := lt A (size p2 N2 N2) :: List.map Fm.shift ΔH10
          have hp_pos := Fubini.col_pt (Γ := ΔH10A) (fubini1ZB3 F G dHF dHG).pos A H2 (pairT dF2 dG2)
          have hp_neg := Fubini.col_pt (Γ := ΔH10A) (fubini1ZB3 F G dHF dHG).neg A H2 (pairT dF2 dG2)
          have hval := fubini1ZB3_val_eq (Γ := ΔH10A) F G dHF dHG (p := p2) (N := N2) (r := r2)
            (zF := zF2) (s := s2) (zG := zG2) (zDF := zDF2) (zDG := zDG2) (A := A) (H := H2)
          have htv := inducedFlagTermZB_val (Γ := ΔH10A) F dHF p2 N2 r2 zF2 zDF2 A H2
          have h0 := zt_eq_trans htv
            (zt_eq_trans (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left hft0)) zt_eq_refl) (zt_eq_zero_mul_left _))
          apply ZT.derive
          change ZT.toZ ΔH10A (colZB.val A (pairT H2 (pairT dF2 dG2))) = ZT.toZ ΔH10A (ZT.ofNat zero)
          rw [ZB.toZ_val]; dsimp only [colZB]
          rw [natEq hp_pos, natEq hp_neg, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval,
            ZT.toZ_mul, ZT.toZ_eq h0, ZT.toZ_ofNat, Q.mk_zero, map_zero, MulZeroClass.zero_mul]
        apply ZT.derive
        change ZT.toZ ΔH10 ((fubini1ZB3 F G dHF dHG).cols.val H1 (pairT M1 (pairT dF1 dG1))) =
          ZT.toZ ΔH10 (I0ZB.sum M1 zP1 * (⟨frameIndBody, (zero : PTm 2)⟩ : ZB).val H1 (frameIndData p1 N1 N1))
        rw [hcol_eq, hz_col, ZT.toZ_mul, ZT.toZ_eq hft_val.wk, ZT.toZ_ofNat, natEq hft0,
          Q.mk_zero, map_zero, MulZeroClass.mul_zero]
      · let ΔH11 := (frameTest p1 N1 N1 H1 ≐ one) :: ΔH1
        have hft1_0 : ΔH11 ⊢[PRAAx] frameTest p1 N1 N1 H1 ≐ one := Prf.hyp0
        have hHgl : ΔH11 ⊢[PRAAx] isGL p1 N1 H1 := .andI hH1.wk hft1_0
        have hbcH := isGL_basisChange h2.wk hHgl
        let L1 := frameInverse p1 N1 N1 H1
        have hperm := conj_permutes h2.wk hbcH
        have hreidx : ΔH11 ⊢[PRAAx] ZT.eq (I0ZB.sum M1 zP1) (colZB.sum M1 (pairT H1 (pairT dF1 dG1))) := by
          refine signed_sum (embeds_of_permutes hperm) ?_
          have hp1 : ΔH11 ⊢[PRAAx] prime p1 := hp.wk
          have h2_1 : ΔH11 ⊢[PRAAx] le two p1 := h2.wk
          dsimp only [M1, L1, dF1, dG1, zP1]
          ipra_enter [hA] with [hp1, h2_1, hHgl, hbcH, hft1_0]
            using [subst_lt, subst_size, subst_inst2, subst_conjIndData, subst_pairT,
                   subst_twoFlagPrimaryPairData, subst_inducedFlagData, subst_frameInverse,
                   subst_isGL, subst_basisChange, subst_frameTest, ZT.subst_eq, ZB.subst_val]
          let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
          let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
          let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
          let H2 := Syn.shift H1; let L2 := frameInverse p2 N2 N2 H2; let A : PTm (n + 2) := var 0
          let dF2 := inducedFlagData p2 N2 r2 zF2 zDF2
          let dG2 := inducedFlagData p2 N2 s2 zG2 zDG2
          let zP2 := twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2
          let B := conjugate p2 N2 H2 L2 A
          let ΔH11A := lt A (size p2 N2 N2) :: List.map Fm.shift ΔH11
          have hdec := conjDecBody_at (Γ := ΔH11A) p2 N2 H2 L2 A
          have hp_pos := Fubini.col_pt (Γ := ΔH11A) (fubini1ZB3 F G dHF dHG).pos (inst2 conjDecBody A (conjIndData p2 N2 H2 L2)) H2 (pairT dF2 dG2)
          have hp_neg := Fubini.col_pt (Γ := ΔH11A) (fubini1ZB3 F G dHF dHG).neg (inst2 conjDecBody A (conjIndData p2 N2 H2 L2)) H2 (pairT dF2 dG2)
          have hc_pos := congrInst3 (fubini1ZB3 F G dHF dHG).pos hdec (.eqRefl H2) (.eqRefl (pairT dF2 dG2))
          have hc_neg := congrInst3 (fubini1ZB3 F G dHF dHG).neg hdec (.eqRefl H2) (.eqRefl (pairT dF2 dG2))
          have hval := fubini1ZB3_val_eq (Γ := ΔH11A) F G dHF dHG (p := p2) (N := N2) (r := r2)
            (zF := zF2) (s := s2) (zG := zG2) (zDF := zDF2) (zDG := zDG2) (A := B) (H := H2)
          have hinv_c : ΔH11A ⊢[PRAAx] conjugate p2 N2 L2 H2 B ≐ A := conjugate_inverse h2_1 hbcH.andE₂.andE₂ hA
          have htv := inducedFlagTermZB_val (Γ := ΔH11A) F dHF p2 N2 r2 zF2 zDF2 B H2
          have hft1 : ΔH11A ⊢[PRAAx] frameTest p2 N2 N2 H2 ≐ one := hft1_0
          have hclsG := inducedFlagPrimary_conjugate_eq (Γ := ΔH11A) (F := G) (dH := dHG) (r := s2) (zF := zG2) (zD := zDG2)
            hp1 hHgl hA
          have hI0 := hI0_val (Δ := ΔH11A) p2 N2 r2 zF2 s2 zG2 zDF2 zDG2 A
          apply ZT.derive
          change ZT.toZ ΔH11A (I0ZB.val A zP2) =
            ZT.toZ ΔH11A (colZB.val (inst2 conjDecBody A (conjIndData p2 N2 H2 L2)) (pairT H2 (pairT dF2 dG2)))
          rw [ZT.toZ_eq hI0, ZB.toZ_val]; dsimp only [colZB]
          rw [natEq hp_pos, natEq hp_neg, natEq hc_pos, natEq hc_neg, groth_sub_eq_toZ ⟨_, _⟩,
            ZT.toZ_eq hval, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq htv, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
            natEq (congrMul hft1 (.eqRefl _)), natEq (one_mul _),
            natEq (congrInst2 (flagStabInd F) hinv_c (.eqRefl _)),
            ZT.toZ_eq (congr_flagPrimaryProd hinv_c)]
          have hclsG' := ZT.toZ_eq hclsG
          dsimp only [p2, N2, s2, zG2, zDG2, H2, L2, B, Syn.shift] at hclsG' ⊢
          rw [hclsG']
        apply ZT.derive
        change ZT.toZ ΔH11 ((fubini1ZB3 F G dHF dHG).cols.val H1 (pairT M1 (pairT dF1 dG1))) =
          ZT.toZ ΔH11 (I0ZB.sum M1 zP1 * (⟨frameIndBody, (zero : PTm 2)⟩ : ZB).val H1 (frameIndData p1 N1 N1))
        rw [hcol_eq, ZT.toZ_eq (zt_eq_symm hreidx), ZT.toZ_mul, ZT.toZ_eq hft_val.wk, ZT.toZ_ofNat,
          natEq hft1_0, Q.mk_one, map_one, _root_.mul_one]
  -- Step 3: Expand `I0ZB.sum` into rows of `fubini2ZB3`, swap via `ZB3.toZ_fubini`.
  have hstep3 : ZT.toZ Γ (I0ZB.sum M zP) =
      ZT.toZ Γ ((fubini2ZB3 F G dHF dHG).rows.sum M (pairT M zP)) := by
    refine ZB.toZ_sum_congr I0ZB (fubini2ZB3 F G dHF dHG).rows zP (pairT M zP) M ?_
    dsimp only [M, zP]
    ipra_enter [hA] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_size, subst_twoFlagPrimaryPairData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let s1 := Syn.shift s; let zG1 := Syn.shift zG
    let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let M1 := size p1 N1 N1
    let zP1 := twoFlagPrimaryPairData p1 N1 r1 zF1 s1 zG1 zDF1 zDG1
    let A : PTm (n + 1) := var 0
    let ΔA := lt A M1 :: Γ.map Fm.shift
    have hI0 := hI0_val (Δ := ΔA) p1 N1 r1 zF1 s1 zG1 zDF1 zDG1 A
    have hGsum := inducedFlagPrimary_eq_sum (Γ := ΔA) G dHG p1 N1 s1 zG1 zDG1 A
    let rowZB : ZB := ⟨rowB (fubini2ZB3 F G dHF dHG).pos, rowB (fubini2ZB3 F G dHF dHG).neg⟩
    have hrow_eq : ZT.toZ ΔA ((fubini2ZB3 F G dHF dHG).rows.val A (pairT M1 zP1)) =
        ZT.toZ ΔA (rowZB.sum M1 (pairT A zP1)) := by
      rw [ZB.toZ_val, ZB.toZ_sum]
      dsimp only [ZB3.rows]
      rw [natEq (oB_at (Γ := ΔA) (fubini2ZB3 F G dHF dHG).pos A M1 zP1),
          natEq (oB_at (Γ := ΔA) (fubini2ZB3 F G dHF dHG).neg A M1 zP1)]
    have hsc := ZB.toZ_sum_scale (Γ := ΔA) rowZB (inducedFlagTermZB G dHG)
      (ZT.ofNat (inst2 (flagStabInd F) A (flagStabData p1 N1 r1 zF1)) *
        flagPrimaryProd F dHF p1 N1 r1 zF1 A zDF1)
      M1 (pairT A zP1) (pairT A (inducedFlagData p1 N1 s1 zG1 zDG1)) ?_
    · apply ZT.derive
      change ZT.toZ ΔA (I0ZB.val A zP1) = ZT.toZ ΔA ((fubini2ZB3 F G dHF dHG).rows.val A (pairT M1 zP1))
      rw [ZT.toZ_eq hI0, ZT.toZ_mul, ZT.toZ_eq hGsum, hrow_eq, hsc]
    · dsimp only [M1, zP1]
      ipra_enter [hK] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val,
        subst_pairT, subst_size, subst_twoFlagPrimaryPairData, subst_flagStabData,
        subst_inducedFlagData, subst_flagPrimaryProd, subst_inst2]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
      let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
      let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
      let A2 := Syn.shift A; let K : PTm (n + 2) := var 0
      let zP2 := twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2
      let ΔAK := lt K (size p2 N2 N2) :: List.map Fm.shift ΔA
      have hp_pos := Fubini.row_pt (Γ := ΔAK) (fubini2ZB3 F G dHF dHG).pos A2 K zP2
      have hp_neg := Fubini.row_pt (Γ := ΔAK) (fubini2ZB3 F G dHF dHG).neg A2 K zP2
      have hval := fubini2ZB3_val_eq (Γ := ΔAK) F G dHF dHG (p := p2) (N := N2) (r := r2)
        (zF := zF2) (s := s2) (zG := zG2) (zDF := zDF2) (zDG := zDG2) (A := A2) (K := K)
      apply ZT.derive
      change ZT.toZ ΔAK (rowZB.val K (pairT A2 zP2)) =
        ZT.toZ ΔAK ((ZT.ofNat (inst2 (flagStabInd F) A2 (flagStabData p2 N2 r2 zF2)) * flagPrimaryProd F dHF p2 N2 r2 zF2 A2 zDF2) *
          (inducedFlagTermZB G dHG).val K (pairT A2 (inducedFlagData p2 N2 s2 zG2 zDG2)))
      rw [ZB.toZ_val]; dsimp only [rowZB]
      rw [natEq hp_pos, natEq hp_neg, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval]
  have hfub2 := ZB3.toZ_fubini (Γ := Γ) (fubini2ZB3 F G dHF dHG) M M zP
  -- Step 4: Match each `K`-column sum with `transTwoFlagPairZB`.
  have hstep4 : ZT.toZ Γ ((fubini2ZB3 F G dHF dHG).cols.sum M (pairT M zP)) =
      ZT.toZ Γ ((transTwoFlagPairZB F G dHF dHG).sum M zP) := by
    refine ZB.toZ_sum_congr (fubini2ZB3 F G dHF dHG).cols (transTwoFlagPairZB F G dHF dHG) (pairT M zP) zP M ?_
    dsimp only [M, zP]
    ipra_enter [hK] with [hp, h2, h1, hF, hG, hvG_all]
      using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_size, subst_twoFlagPrimaryPairData,
             subst_up_shift_raw, subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_lt]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let s1 := Syn.shift s; let zG1 := Syn.shift zG
    let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let M1 := size p1 N1 N1
    let zP1 := twoFlagPrimaryPairData p1 N1 r1 zF1 s1 zG1 zDF1 zDG1
    let K : PTm (n + 1) := var 0
    let ΔK := lt K M1 :: Γ.map Fm.shift
    let zKG := transFlagData p1 N1 K zG1
    let colZB : ZB := ⟨colB (fubini2ZB3 F G dHF dHG).pos, colB (fubini2ZB3 F G dHF dHG).neg⟩
    have hcol_eq : ∀ {Δ : List (Fm PTm (n + 1))},
        ZT.toZ Δ ((fubini2ZB3 F G dHF dHG).cols.val K (pairT M1 zP1)) =
        ZT.toZ Δ (colZB.sum M1 (pairT K zP1)) := by
      intro Δ
      rw [ZB.toZ_val, ZB.toZ_sum]
      dsimp only [ZB3.cols]
      rw [natEq (pB_at (Γ := Δ) (fubini2ZB3 F G dHF dHG).pos K M1 zP1),
          natEq (pB_at (Γ := Δ) (fubini2ZB3 F G dHF dHG).neg K M1 zP1)]
    have htv_rhs := transTwoFlagPairZB_val (Γ := ΔK) F G dHF dHG p1 N1 r1 zF1 s1 zG1 zDF1 zDG1 K
    refine .orE (frameTest_cases p1 N1 N1 K) ?_ ?_
    · let ΔK0 := (frameTest p1 N1 N1 K ≐ zero) :: ΔK
      have hft0 : ΔK0 ⊢[PRAAx] frameTest p1 N1 N1 K ≐ zero := Prf.hyp0
      have hz_col : ZT.toZ ΔK0 (colZB.sum M1 (pairT K zP1)) = 0 := by
        refine ZB.toZ_sum_zero_of_all _ _ _ ?_
        dsimp only [M1, zP1]
        ipra_enter [_hA] with [hft0]
          using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_size, subst_twoFlagPrimaryPairData, subst_frameTest]
        let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
        let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
        let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
        let K2 := Syn.shift K; let A : PTm (n + 2) := var 0
        let zP2 := twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2
        let ΔK0A := lt A (size p2 N2 N2) :: List.map Fm.shift ΔK0
        have hp_pos := Fubini.col_pt (Γ := ΔK0A) (fubini2ZB3 F G dHF dHG).pos A K2 zP2
        have hp_neg := Fubini.col_pt (Γ := ΔK0A) (fubini2ZB3 F G dHF dHG).neg A K2 zP2
        have hval := fubini2ZB3_val_eq (Γ := ΔK0A) F G dHF dHG (p := p2) (N := N2) (r := r2)
          (zF := zF2) (s := s2) (zG := zG2) (zDF := zDF2) (zDG := zDG2) (A := A) (K := K2)
        have htv := inducedFlagTermZB_val (Γ := ΔK0A) G dHG p2 N2 s2 zG2 zDG2 A K2
        have h0 := zt_eq_trans htv
          (zt_eq_trans (zt_mul_congr (zt_ofNat_congr (mul_eq_zero_of_left hft0)) zt_eq_refl) (zt_eq_zero_mul_left _))
        apply ZT.derive
        change ZT.toZ ΔK0A (colZB.val A (pairT K2 zP2)) = ZT.toZ ΔK0A (ZT.ofNat zero)
        rw [ZB.toZ_val]; dsimp only [colZB]
        rw [natEq hp_pos, natEq hp_neg, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval,
          ZT.toZ_mul, ZT.toZ_eq h0, ZT.toZ_ofNat, Q.mk_zero, map_zero, MulZeroClass.mul_zero]
      apply ZT.derive
      change ZT.toZ ΔK0 ((fubini2ZB3 F G dHF dHG).cols.val K (pairT M1 zP1)) =
        ZT.toZ ΔK0 ((transTwoFlagPairZB F G dHF dHG).val K zP1)
      rw [hcol_eq, hz_col, ZT.toZ_eq htv_rhs.wk, ZT.toZ_mul, ZT.toZ_ofNat, natEq hft0,
        Q.mk_zero, map_zero, MulZeroClass.zero_mul]
    · let ΔK1 := (frameTest p1 N1 N1 K ≐ one) :: ΔK
      have hft1_0 : ΔK1 ⊢[PRAAx] frameTest p1 N1 N1 K ≐ one := Prf.hyp0
      have hKgl : ΔK1 ⊢[PRAAx] isGL p1 N1 K := .andI hK.wk hft1_0
      have hKG := transFlag_isFlag hp.wk hG.wk hKgl
      have hsum_eq : ZT.toZ ΔK1 (colZB.sum M1 (pairT K zP1)) =
          ZT.toZ ΔK1 ((indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum M1
            (pairT (twoFlagJointStabData p1 N1 r1 s1 zF1 zKG) (twoFlagPrimaryPairData p1 N1 r1 zF1 s1 zKG zDF1 zDG1))) := by
        refine ZB.toZ_sum_congr colZB _ _ _ M1 ?_
        have hp1 : ΔK1 ⊢[PRAAx] prime p1 := hp.wk
        have hF1 : ΔK1 ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := hF.wk
        have hG1 : ΔK1 ⊢[PRAAx] isFlag G p1 N1 s1 zG1 := hG.wk
        have hvG1 := hvG_all.wk (ψ := frameTest p1 N1 N1 K ≐ one)
        dsimp only [M1, zP1, zKG]
        ipra_enter [hA] with [hp1, hF1, hG1, hKG, hKgl, hvG1, hft1_0]
          using [subst_lt, subst_size, subst_pairT, subst_twoFlagJointStabData,
                 subst_twoFlagPrimaryPairData, subst_transFlagData, subst_isGL, subst_frameTest,
                 subst_up_shift_raw, subst_valid, subst_fstT, subst_sndT, subst_inst2,
                 ZT.subst_eq, ZB.subst_val]
        let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
        let zF2 := Syn.shift zF1; let s2 := Syn.shift s1; let zG2 := Syn.shift zG1
        let zDF2 := Syn.shift zDF1; let zDG2 := Syn.shift zDG1
        let K2 := Syn.shift K; let zKG2 := transFlagData p2 N2 K2 zG2; let A : PTm (n + 2) := var 0
        let zP2 := twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2
        let ΔK1A := lt A (size p2 N2 N2) :: List.map Fm.shift ΔK1
        have hp_pos := Fubini.col_pt (Γ := ΔK1A) (fubini2ZB3 F G dHF dHG).pos A K2 zP2
        have hp_neg := Fubini.col_pt (Γ := ΔK1A) (fubini2ZB3 F G dHF dHG).neg A K2 zP2
        have hval := fubini2ZB3_val_eq (Γ := ΔK1A) F G dHF dHG (p := p2) (N := N2) (r := r2)
          (zF := zF2) (s := s2) (zG := zG2) (zDF := zDF2) (zDG := zDG2) (A := A) (K := K2)
        have htv := inducedFlagTermZB_val (Γ := ΔK1A) G dHG p2 N2 s2 zG2 zDG2 A K2
        have hsc_rhs := indScaleZB_val (Γ := ΔK1A) (twoFlagJointStabInd F (transFlag G))
          (twoFlagPrimaryPairZB F (transFlag G) dHF dHG) A
          (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2)
          (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zKG2 zDF2 zDG2)
        have hpair_rhs := twoFlagPrimaryPairZB_val (Γ := ΔK1A) F (transFlag G) dHF dHG
          p2 N2 r2 zF2 s2 zKG2 zDF2 zDG2 A
        have hft1 : ΔK1A ⊢[PRAAx] frameTest p2 N2 N2 K2 ≐ one := hft1_0
        have hB_lt : ΔK1A ⊢[PRAAx] lt (conjugate p2 N2 (frameInverse p2 N2 N2 K2) K2 A) (size p2 N2 N2) :=
          conjugate_lt N2 _ _ _ (le_trans Common.one_le_two hp1.andE₁)
        refine .orE (flagStabInd_cases F p2 N2 r2 zF2 A) ?_ ?_
        · let ΔK1A0 := (inst2 (flagStabInd F) A (flagStabData p2 N2 r2 zF2) ≐ zero) :: ΔK1A
          let ΔK1A01 := (inst2 (twoFlagJointStabInd F (transFlag G)) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) ≐ one) :: ΔK1A0
          have hj0 : ΔK1A0 ⊢[PRAAx] inst2 (twoFlagJointStabInd F (transFlag G)) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) ≐ zero := by
            refine .orE (twoFlagJointStabInd_cases F (transFlag G) p2 N2 r2 s2 zF2 zKG2 A) Prf.hyp0 ?_
            have hgl_p := (twoFlagJointStabInd_eq_one_iff (Γ := ΔK1A01) hp1.wk.wk hF1.wk.wk hKG.wk.wk hA.wk.wk).mp Prf.hyp0
            have h1F := (flagStabInd_eq_one_iff (Γ := ΔK1A01) hp1.wk.wk hF1.wk.wk hA.wk.wk).mpr (.andI hgl_p.andE₁ hgl_p.andE₂.andE₁)
            exact .botE _ (one_ne_zero _ (h1F.eqSymm.eqTrans Prf.hyp1))
          apply ZT.derive
          change ZT.toZ ΔK1A0 (colZB.val A (pairT K2 zP2)) =
            ZT.toZ ΔK1A0 ((indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).val A
              (pairT (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zKG2 zDF2 zDG2)))
          rw [ZB.toZ_val]; dsimp only [colZB]
          rw [natEq hp_pos.wk, natEq hp_neg.wk, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval.wk,
            ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq Prf.hyp0, Q.mk_zero, map_zero,
            MulZeroClass.zero_mul, MulZeroClass.zero_mul,
            ZT.toZ_eq hsc_rhs.wk, ZT.toZ_mul, ZT.toZ_ofNat, natEq hj0, Q.mk_zero, map_zero, MulZeroClass.zero_mul]
        · let ΔK1A1 := (inst2 (flagStabInd F) A (flagStabData p2 N2 r2 zF2) ≐ one) :: ΔK1A
          refine .orE (flagStabInd_cases G p2 N2 s2 zG2 (conjugate p2 N2 (frameInverse p2 N2 N2 K2) K2 A)) ?_ ?_
          · let ΔK1A10 := (inst2 (flagStabInd G) (conjugate p2 N2 (frameInverse p2 N2 N2 K2) K2 A) (flagStabData p2 N2 s2 zG2) ≐ zero) :: ΔK1A1
            let ΔK1A101 := (inst2 (twoFlagJointStabInd F (transFlag G)) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) ≐ one) :: ΔK1A10
            have hj0 : ΔK1A10 ⊢[PRAAx] inst2 (twoFlagJointStabInd F (transFlag G)) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) ≐ zero := by
              refine .orE (twoFlagJointStabInd_cases F (transFlag G) p2 N2 r2 s2 zF2 zKG2 A) Prf.hyp0 ?_
              have hgl_p := (twoFlagJointStabInd_eq_one_iff (Γ := ΔK1A101) hp1.wk.wk.wk hF1.wk.wk.wk hKG.wk.wk.wk hA.wk.wk.wk).mp Prf.hyp0
              have hG_p := (transFlag_preserves_iff hp1.wk.wk.wk hG1.wk.wk.wk hKgl.wk.wk.wk hA.wk.wk.wk).mp hgl_p.andE₂.andE₂
              have hG_gl := (isGL_conjugate_iff hp1.wk.wk.wk.andE₁ (isGL_basisChange hp1.wk.wk.wk.andE₁ hKgl.wk.wk.wk) hA.wk.wk.wk).mpr hgl_p.andE₁
              have h1G := (flagStabInd_eq_one_iff (Γ := ΔK1A101) hp1.wk.wk.wk hG1.wk.wk.wk hB_lt.wk.wk.wk).mpr (.andI hG_gl hG_p)
              exact .botE _ (one_ne_zero _ (h1G.eqSymm.eqTrans Prf.hyp1))
            apply ZT.derive
            change ZT.toZ ΔK1A10 (colZB.val A (pairT K2 zP2)) =
              ZT.toZ ΔK1A10 ((indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).val A
                (pairT (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zKG2 zDF2 zDG2)))
            rw [ZB.toZ_val]; dsimp only [colZB]
            rw [natEq hp_pos.wk.wk, natEq hp_neg.wk.wk, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval.wk.wk,
              ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq htv.wk.wk, ZT.toZ_mul,
              ZT.toZ_ofNat (frameTest p2 N2 N2 K2 * _),
              natEq (mul_eq_zero_of_right Prf.hyp0), Q.mk_zero, map_zero,
              MulZeroClass.zero_mul, MulZeroClass.mul_zero,
              ZT.toZ_eq hsc_rhs.wk.wk, ZT.toZ_mul, ZT.toZ_ofNat, natEq hj0, Q.mk_zero, map_zero, MulZeroClass.zero_mul]
          · let ΔK1A11 := (inst2 (flagStabInd G) (conjugate p2 N2 (frameInverse p2 N2 N2 K2) K2 A) (flagStabData p2 N2 s2 zG2) ≐ one) :: ΔK1A1
            have hF_gp := (flagStabInd_eq_one_iff (Γ := ΔK1A11) hp1.wk.wk hF1.wk.wk hA.wk.wk).mp Prf.hyp1
            have hG_gp := (flagStabInd_eq_one_iff (Γ := ΔK1A11) hp1.wk.wk hG1.wk.wk hB_lt.wk.wk).mp Prf.hyp0
            have hKG_p := (transFlag_preserves_iff hp1.wk.wk hG1.wk.wk hKgl.wk.wk hA.wk.wk).mpr hG_gp.andE₂
            have hj1 := (twoFlagJointStabInd_eq_one_iff (Γ := ΔK1A11) hp1.wk.wk hF1.wk.wk hKG.wk.wk hA.wk.wk).mpr
              (.andI hF_gp.andE₁ (.andI hF_gp.andE₂ hKG_p))
            have hprodG := transFlag_flagPrimaryProd_eq (Γ := ΔK1A11)
              (p := p2) (N := N2) (r := s2) (H := K2) (z := zG2) (A := A) (zD := zDG2)
              hp1.wk.wk hG1.wk.wk hKgl.wk.wk hA.wk.wk hG_gp.andE₂ hvG1.wk.wk
            apply ZT.derive
            change ZT.toZ ΔK1A11 (colZB.val A (pairT K2 zP2)) =
              ZT.toZ ΔK1A11 ((indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).val A
                (pairT (twoFlagJointStabData p2 N2 r2 s2 zF2 zKG2) (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zKG2 zDF2 zDG2)))
            rw [ZB.toZ_val]; dsimp only [colZB]
            rw [natEq hp_pos.wk.wk, natEq hp_neg.wk.wk, groth_sub_eq_toZ ⟨_, _⟩, ZT.toZ_eq hval.wk.wk,
              ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq Prf.hyp1, Q.mk_one, map_one, _root_.one_mul,
              ZT.toZ_eq htv.wk.wk, ZT.toZ_mul, ZT.toZ_ofNat (frameTest p2 N2 N2 K2 * _),
              natEq (congrMul hft1.wk.wk Prf.hyp0), natEq (one_mul one), Q.mk_one, map_one, _root_.one_mul]
            dsimp only [ΔK1A11, ΔK1A1, ΔK1A, p2, N2, r2, zF2, s2, zG2, zDF2, zDG2, K2, zKG2, A, p1, N1, r1, s1, zF1, zG1, zDF1, zDG1, Syn.shift] at hprodG hsc_rhs hpair_rhs hj1 ⊢
            have hpG := ZT.toZ_eq (zt_eq_symm hprodG)
            have hsc' := ZT.toZ_eq (Γ := ΔK1A11) hsc_rhs.wk.wk
            have hpr' := ZT.toZ_eq (Γ := ΔK1A11) hpair_rhs.wk.wk
            dsimp only [ΔK1A11, ΔK1A1, ΔK1A, p2, N2, r2, zF2, s2, zG2, zDF2, zDG2, K2, zKG2, A, p1, N1, r1, s1, zF1, zG1, zDF1, zDG1, Syn.shift] at hpG hsc' hpr'
            rw [hpG, hsc', ZT.toZ_mul, ZT.toZ_ofNat,
              natEq hj1, Q.mk_one, map_one, _root_.one_mul, hpr', ZT.toZ_mul]
            rfl
      apply ZT.derive
      change ZT.toZ ΔK1 ((fubini2ZB3 F G dHF dHG).cols.val K (pairT M1 zP1)) =
        ZT.toZ ΔK1 ((transTwoFlagPairZB F G dHF dHG).val K zP1)
      rw [hcol_eq, hsum_eq, ZT.toZ_eq htv_rhs.wk, ZT.toZ_mul, ZT.toZ_ofNat, natEq hft1_0,
        Q.mk_one, map_one, _root_.one_mul]
  apply ZT.derive
  rw [hstep1, hfub1, hstep2, hstep3, hfub2, hstep4, ZT.toZ_mul]

/-- 15. **Missing-label orthogonality on `GL_N(𝔽_p)`**: if `dHF` contains an irreducible label
at index `i < r` that does not appear in `dHG`, the full `GL_N(𝔽_p)` inner product of
`inducedFlagPrimary F dHF` and `inducedFlagPrimary G dHG` vanishes identically. -/
theorem inducedFlagPrimary_orthogonal_of_missing_label {F G dHF dHG multF : PTm 2}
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
      neg (inst2 (canonPair dHF) (Syn.shift i) (Syn.shift zDF) ≐
        inst2 (canonPair dHG) (var 0) (Syn.shift zDG)))) :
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
             subst_valid, subst_fstT, subst_sndT, subst_inst2, PTm.subst_mul, PTm.subst_zero,
             subst_one_local, subst_up_shift_raw, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let s1 := Syn.shift s
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let zMF1 := Syn.shift zMF; let i1 := Syn.shift i; let K : PTm (n + 1) := var 0
    let ΔK := lt K (size p1 N1 N1) :: Γ.map Fm.shift
    have htv := transTwoFlagPairZB_val (Γ := ΔK) F G dHF dHG p1 N1 r1 zF1 s1 zG1 zDF1 zDG1 K
    refine .orE (frameTest_cases p1 N1 N1 K) ?_ ?_
    · exact zt_eq_trans htv.wk (zt_eq_trans
        (zt_mul_congr (zt_ofNat_congr Prf.hyp0) zt_eq_refl) (zt_eq_zero_mul_left _))
    · have hKgl : _ ⊢[PRAAx] isGL p1 N1 K := .andI hK.wk Prf.hyp0
      have hKG := transFlag_isFlag hp.wk hG.wk hKgl
      have hpK := hp.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hFK := hF.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hGK := hG.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hspecFK := hspecF.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hposGK := hposG.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hvGK := hvG_all.wk (ψ := frameTest p1 N1 N1 K ≐ one)
      have hposKG : ((frameTest p1 N1 N1 K ≐ one) :: ΔK) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s1) ⟶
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
        let zA := LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.twoFlagData p1 N1 zF1 (transFlagData p1 N1 K zG1)
        let Δ1 := (frameTest p1 N1 N1 K ≐ one) :: ΔK
        let ψ := unsplitRows At r1 s1 zA ⋏ unsplitCols At r1 s1 zA ⋏
          labelCompat (rowMatchBody At) (canonPair dHF) (canonPair dHG) r1 (pairT s1 zA) zDF1 zDG1 ⋏
          ZT.eq
            (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r1 (pairT p1 (flagData p1 N1 zF1))) *
              (indScaleZB (twoFlagJointStabInd F (transFlag G)) (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p1 N1 N1)
                (pairT (twoFlagJointStabData p1 N1 r1 s1 zF1 (transFlagData p1 N1 K zG1))
                  (twoFlagPrimaryPairData p1 N1 r1 zF1 s1 (transFlagData p1 N1 K zG1) zDF1 zDG1)))
            (ZT.ofNat (ap2 (prodF multF) r1 zMF1 *
              rank (twoFlagJointStabInd F (transFlag G)) (size p1 N1 N1)
                (twoFlagJointStabData p1 N1 r1 s1 zF1 (transFlagData p1 N1 K zG1))))
        have hhyp : (ψ :: Δ1) ⊢[PRAAx] ψ := Prf.hyp0
        have hrt := unsplit_row_col_roundtrip At hhyp.andE₁ hhyp.andE₂.andE₁ hi.wk.wk
        have hlc := labelCompat_at (rowMatchBody At) (canonPair dHF) (canonPair dHG) hhyp.andE₂.andE₂.andE₁ hi.wk.wk
        have hjm := inst2_rowMatchBody (Γ := ψ :: Δ1) At i1 s1 zA
        have heq_lab := hlc.eqTrans (congrInst2 (canonPair dHG) hjm (.eqRefl _))
        have hmq := Prf.allE (Γ := ψ :: Δ1) (Combinatorics.TwoFlagMatching.rowMatch At s1 i1 zA) hmiss.wk.wk
        simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hmq
        exact .botE _ ((hmq.impE hrt.andE₁).impE heq_lab)
  rw [hz]; simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring

/-- 16. **Squarefree self-pairing norm on `GL_N(𝔽_p)`**: for a squarefree label list `dH`,
after clearing by `∏_{i<r} clearFactor (flagStepWidth F) i`, the `GL_N(𝔽_p)` self-pairing of
`inducedFlagPrimary F dH` equals `(∏_{i<r} multF i) · |GL_N(𝔽_p)| · |Stab(F)|²`. -/
theorem inducedFlagPrimary_squarefree_self_norm_cleared {F dH multF : PTm 2}
    {p N r zF zD zMF : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hsqf : Γ ⊢[PRAAx] boundedInjective (canonPair dH) r zD)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zMF))) :
    let C := ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))
    let M := ap2 (prodF multF) r zMF
    let stab := parabolicStabOrder (flagStepWidth F) p r (flagData p N zF)
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat C * (inducedPairZB F F dH dH).sum (size p N N)
        (pairT (inducedFlagData p N r zF zD) (inducedFlagData p N r zF zD)))
      (ZT.ofNat (M * glOrder p N * (stab * stab))) := by
  intro C M stab
  have hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))) := by
    ipra_enter [hi] with [hspecF] using [subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2]
    have hsp := Prf.allE (var 0) hspecF
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_inst_up_shift_fun] at hsp
    exact (hsp.impE hi).andE₁
  have hinner := inducedFlagPrimary_inner_eq_twoFlag_sum (Γ := Γ) (F := F) (G := F) (dHF := dH) (dHG := dH)
    (zDF := zD) (zDG := zD) hp hF hF hv_all
  let R := rank (flagStabInd F) (size p N N) (flagStabData p N r zF)
  let scaledPairZB : ZB :=
    let K := var 0
    let z := var 1
    let p' := fstT (fstT (fstT (fstT z)))
    let N' := sndT (fstT (fstT (fstT z)))
    let r' := fstT (sndT (fstT (fstT z)))
    let zF' := sndT (sndT (fstT (fstT z)))
    let C' := ap2 (prodF (clearFactor (flagStepWidth F))) r' (pairT p' (flagData p' N' zF'))
    let v := ZT.ofNat C' * (transTwoFlagPairZB F F dH dH).val K z
    ⟨v.pos, v.neg⟩
  have hpush := ZB.toZ_sum_scale (Γ := Γ) scaledPairZB (transTwoFlagPairZB F F dH dH) (ZT.ofNat C)
    (size p N N) (twoFlagPrimaryPairData p N r zF r zF zD zD)
    (twoFlagPrimaryPairData p N r zF r zF zD zD) ?_
  · have heval := ZB.toZ_sum_scale (Γ := Γ) scaledPairZB (⟨flagStabInd F, (zero : PTm 2)⟩ : ZB)
      (ZT.ofNat (M * R)) (size p N N)
      (twoFlagPrimaryPairData p N r zF r zF zD zD)
      (flagStabData p N r zF) ?_
    · have hrank_sum := zb_sum_flagStabInd_eq_rank (Γ := Γ) F p N r zF
      have hcard := flag_stabilizer_card hp hF
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_eq hinner, ZT.toZ_mul]
      have hre : ZT.toZ Γ (ZT.ofNat C) * (ZT.toZ Γ (ZT.ofNat (glOrder p N)) *
            ZT.toZ Γ ((transTwoFlagPairZB F F dH dH).sum (size p N N) (twoFlagPrimaryPairData p N r zF r zF zD zD))) =
          ZT.toZ Γ (ZT.ofNat (glOrder p N)) * ZT.toZ Γ (scaledPairZB.sum (size p N N) (twoFlagPrimaryPairData p N r zF r zF zD zD)) := by
        rw [hpush]; ring
      rw [hre, heval, ZT.toZ_eq hrank_sum]
      dsimp only [R, stab]
      simp only [ZT.toZ_ofNat, natEq hcard, Q.mk_mul, map_mul]
      ring
    · dsimp only [M, R]
      ipra_enter [hK] with [hp, hF, hsqf, hspecF]
        using [subst_lt, subst_le, subst_size, subst_twoFlagPrimaryPairData, subst_flagStabData,
               subst_up_shift_raw, PTm.subst_mul, PTm.subst_zero, subst_one_local,
               subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
               subst_ap2, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
      let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
      let zF1 := Syn.shift zF; let zD1 := Syn.shift zD; let zMF1 := Syn.shift zMF
      let K : PTm (n + 1) := var 0
      let zP1 := twoFlagPrimaryPairData p1 N1 r1 zF1 r1 zF1 zD1 zD1
      let C1 := ap2 (prodF (clearFactor (flagStepWidth F))) r1 (pairT p1 (flagData p1 N1 zF1))
      let M1 := ap2 (prodF multF) r1 zMF1
      let R1 := rank (flagStabInd F) (size p1 N1 N1) (flagStabData p1 N1 r1 zF1)
      let ΔK := lt K (size p1 N1 N1) :: Γ.map Fm.shift
      have hsc_val : ΔK ⊢[PRAAx] ZT.eq (scaledPairZB.val K zP1)
          (ZT.ofNat C1 * (transTwoFlagPairZB F F dH dH).val K zP1) := by
        have hev : scaledPairZB.val K zP1 =
            ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT zP1))))
              (pairT (fstT (fstT (fstT (fstT zP1)))) (flagData (fstT (fstT (fstT (fstT zP1)))) (sndT (fstT (fstT (fstT zP1)))) (sndT (sndT (fstT (fstT zP1))))))) *
            (transTwoFlagPairZB F F dH dH).val K zP1 := by
          dsimp only [scaledPairZB]
          simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_ap2, subst_pairT, subst_flagData,
            subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hev]
        have e_p : ΔK ⊢[PRAAx] fstT (fstT (fstT (fstT zP1))) ≐ p1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
        have e_N : ΔK ⊢[PRAAx] sndT (fstT (fstT (fstT zP1))) ≐ N1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
        have e_r : ΔK ⊢[PRAAx] fstT (sndT (fstT (fstT zP1))) ≐ r1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
        have e_zF : ΔK ⊢[PRAAx] sndT (sndT (fstT (fstT zP1))) ≐ zF1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
        have eC : ΔK ⊢[PRAAx] ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT zP1))))
            (pairT (fstT (fstT (fstT (fstT zP1))))
              (flagData (fstT (fstT (fstT (fstT zP1)))) (sndT (fstT (fstT (fstT zP1)))) (sndT (sndT (fstT (fstT zP1)))))) ≐ C1 := by
          ipra_rw [e_p, e_N, e_r, e_zF] using [subst_ap2, subst_pairT, subst_flagData]
        exact zt_mul_congr (zt_ofNat_congr eC) zt_eq_refl
      have hind_val : ΔK ⊢[PRAAx] ZT.eq ((⟨flagStabInd F, (zero : PTm 2)⟩ : ZB).val K (flagStabData p1 N1 r1 zF1))
          (ZT.ofNat (inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1))) := by
        apply ZT.derive; rw [zb_val_mk_eq]
        have e0 : ΔK ⊢[PRAAx] inst2 (zero : PTm 2) K (flagStabData p1 N1 r1 zF1) ≐ zero := by
          simp only [inst2, PTm.subst_zero]
          exact .eqRefl zero
        simp only [ZT.toZ, ZT.ofNat, natEq e0]
      have htv := transTwoFlagPairZB_val (Γ := ΔK) F F dH dH p1 N1 r1 zF1 r1 zF1 zD1 zD1 K
      refine .orE (frameTest_cases p1 N1 N1 K) ?_ ?_
      · let ΔK0 := (frameTest p1 N1 N1 K ≐ zero) :: ΔK
        let ΔK01 := (inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1) ≐ one) :: ΔK0
        have hnot_stab : ΔK0 ⊢[PRAAx] inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1) ≐ zero := by
          refine .orE (flagStabInd_cases F p1 N1 r1 zF1 K) Prf.hyp0 ?_
          have hgl := ((flagStabInd_eq_one_iff (Γ := ΔK01) hp.wk.wk hF.wk.wk hK.wk.wk).mp Prf.hyp0).andE₁
          exact .botE _ (one_ne_zero _ (hgl.andE₂.eqSymm.eqTrans Prf.hyp1))
        apply ZT.derive
        change ZT.toZ ΔK0 (scaledPairZB.val K zP1) =
          ZT.toZ ΔK0
            (ZT.ofNat (M1 * R1) * (⟨flagStabInd F, (zero : PTm 2)⟩ : ZB).val K (flagStabData p1 N1 r1 zF1))
        rw [ZT.toZ_eq hsc_val.wk, ZT.toZ_mul, ZT.toZ_eq htv.wk, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
          natEq Prf.hyp0, Q.mk_zero, map_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero,
          ZT.toZ_mul, ZT.toZ_eq hind_val.wk, ZT.toZ_ofNat (inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1)),
          natEq hnot_stab, Q.mk_zero, map_zero, MulZeroClass.mul_zero]
      · let ΔK1 := (frameTest p1 N1 N1 K ≐ one) :: ΔK
        have hKgl : ΔK1 ⊢[PRAAx] isGL p1 N1 K := .andI hK.wk Prf.hyp0
        have hKF := transFlag_isFlag hp.wk hF.wk hKgl
        have hp1 : ΔK1 ⊢[PRAAx] prime p1 := hp.wk
        have hF1 : ΔK1 ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := hF.wk
        have hspecF1 := hspecF.wk (ψ := frameTest p1 N1 N1 K ≐ one)
        have hposKF : ΔK1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r1) ⟶
            le one (flagStepWidthVal (transFlag F) (Syn.shift p1) (Syn.shift N1) (Syn.shift (transFlagData p1 N1 K zF1)) (var 0))) := by
          ipra_enter [hi] with [hp1, hF1, hKgl, hspecF1]
            using [subst_lt, subst_le, subst_flagStepWidthVal, subst_transFlagData,
                   subst_up_shift_raw, PTm.subst_mul, PTm.subst_zero, subst_one_local,
                   subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_isGL]
          have hsp := Prf.allE (var 0) hspecF1
          simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
            subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
            PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
            subst_inst_shift_raw] at hsp
          have hsi := hsp.impE hi
          have hw1 : _ ⊢[PRAAx] le one (flagStepWidthVal F (Syn.shift p1) (Syn.shift N1) (Syn.shift zF1) (var 0)) :=
            le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
          exact le_congr (.eqRefl one) (transFlag_stepWidth_eq hp1 hF1 hKgl hi).eqSymm hw1
        have hdich := twoFlag_squarefree_self_pairing_dichotomy (Γ := ΔK1) (F := F) (G := transFlag F)
          (dH := dH) (multF := multF) hp1 hF1 hKF hsqf.wk hspecF1 hposKF
        refine .orE (flagStabInd_cases F p1 N1 r1 zF1 K) ?_ ?_
        · let ΔK10 := (inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1) ≐ zero) :: ΔK1
          let ΔK101 := Fm.all (le (var 0) (Syn.shift r1) ⟶
              subOf F (transFlag F) (Syn.shift p1) (Syn.shift N1)
                (pairT (var 0) (Syn.shift zF1)) (pairT (var 0) (Syn.shift (transFlagData p1 N1 K zF1))) ⋏
              subOf (transFlag F) F (Syn.shift p1) (Syn.shift N1)
                (pairT (var 0) (Syn.shift (transFlagData p1 N1 K zF1))) (pairT (var 0) (Syn.shift zF1))) :: ΔK10
          have hne_flags : ΔK10 ⊢[PRAAx] neg (Fm.all (le (var 0) (Syn.shift r1) ⟶
              subOf F (transFlag F) (Syn.shift p1) (Syn.shift N1)
                (pairT (var 0) (Syn.shift zF1)) (pairT (var 0) (Syn.shift (transFlagData p1 N1 K zF1))) ⋏
              subOf (transFlag F) F (Syn.shift p1) (Syn.shift N1)
                (pairT (var 0) (Syn.shift (transFlagData p1 N1 K zF1))) (pairT (var 0) (Syn.shift zF1)))) := by
            refine .impI ?_
            have hp2 : ΔK101 ⊢[PRAAx] prime p1 := hp1.wk.wk
            have hF2 : ΔK101 ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := hF1.wk.wk
            have hKgl2 : ΔK101 ⊢[PRAAx] isGL p1 N1 K := hKgl.wk.wk
            have hK2 : ΔK101 ⊢[PRAAx] lt K (size p1 N1 N1) := hK.wk.wk.wk
            have hpres := (transFlag_eq_base_iff (Γ := ΔK101) hp2 hF2 hKgl2).mp Prf.hyp0
            have h1 := (flagStabInd_eq_one_iff (Γ := ΔK101) hp2 hF2 hK2).mpr (.andI hKgl2 hpres)
            exact one_ne_zero _ (h1.eqSymm.eqTrans Prf.hyp1)
          have hS0 := hdich.wk.andE₂.impE hne_flags
          apply ZT.derive
          change ZT.toZ ΔK10 (scaledPairZB.val K zP1) =
            ZT.toZ ΔK10 (ZT.ofNat (M1 * R1) * (⟨flagStabInd F, (zero : PTm 2)⟩ : ZB).val K (flagStabData p1 N1 r1 zF1))
          rw [ZT.toZ_eq hsc_val.wk.wk, ZT.toZ_mul, ZT.toZ_eq htv.wk.wk, ZT.toZ_mul,
            ZT.toZ_ofNat (frameTest p1 N1 N1 K), natEq Prf.hyp1, Q.mk_one, map_one, _root_.one_mul]
          dsimp only [ΔK1, ΔK10, p1, N1, r1, zF1, zD1, zMF1, C1, M1, R1, Syn.shift] at hS0 ⊢
          have hS0' := ZT.toZ_eq hS0
          have hind10 := ZT.toZ_eq (Γ := ΔK10) hind_val.wk.wk
          dsimp only [ΔK1, ΔK10, p1, N1, r1, zF1, zD1, zMF1, C1, M1, R1, Syn.shift] at hS0' hind10
          rw [hS0', ZT.toZ_ofNat zero, Q.mk_zero, map_zero,
            ZT.toZ_mul, hind10,
            ZT.toZ_ofNat (inst2 (flagStabInd F) K (flagStabData _ _ _ _)),
            natEq Prf.hyp0, Q.mk_zero, map_zero]
          exact (MulZeroClass.mul_zero (M₀ := Groth (Q ΔK10)) _).trans
            (MulZeroClass.mul_zero (M₀ := Groth (Q ΔK10)) _).symm
        · let ΔK11 := (inst2 (flagStabInd F) K (flagStabData p1 N1 r1 zF1) ≐ one) :: ΔK1
          have hpres := ((flagStabInd_eq_one_iff (Γ := ΔK11) hp.wk.wk hF.wk.wk hK.wk.wk).mp Prf.hyp0).andE₂
          have heq_flags := (transFlag_eq_base_iff hp.wk.wk hF.wk.wk hKgl.wk).mpr hpres
          have hS_eq := hdich.wk.andE₁.impE heq_flags
          apply ZT.derive
          change ZT.toZ ΔK11 (scaledPairZB.val K zP1) =
            ZT.toZ ΔK11 (ZT.ofNat (M1 * R1) * (⟨flagStabInd F, (zero : PTm 2)⟩ : ZB).val K (flagStabData p1 N1 r1 zF1))
          rw [ZT.toZ_eq hsc_val.wk.wk, ZT.toZ_mul, ZT.toZ_eq htv.wk.wk, ZT.toZ_mul,
            ZT.toZ_ofNat (frameTest p1 N1 N1 K), natEq Prf.hyp1, Q.mk_one, map_one, _root_.one_mul]
          have hS_eq' := ZT.toZ_eq hS_eq
          rw [ZT.toZ_mul] at hS_eq'
          have hind11 := ZT.toZ_eq (Γ := ΔK11) hind_val.wk.wk
          dsimp only [ΔK1, ΔK11, p1, N1, r1, zF1, zD1, zMF1, C1, M1, R1, Syn.shift] at hS_eq' hind11 ⊢
          rw [hS_eq',
            ZT.toZ_mul, hind11,
            ZT.toZ_ofNat (inst2 (flagStabInd F) K (flagStabData _ _ _ _)),
            natEq Prf.hyp0, Q.mk_one, map_one, _root_.mul_one]
  · dsimp only [C]
    ipra_enter [hK] using [subst_lt, subst_size, subst_twoFlagPrimaryPairData, subst_ap2, subst_pairT, subst_flagData,
      ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let zF1 := Syn.shift zF; let zD1 := Syn.shift zD
    let K : PTm (n + 1) := var 0
    let zP1 := twoFlagPrimaryPairData p1 N1 r1 zF1 r1 zF1 zD1 zD1
    let ΔK := lt K (size p1 N1 N1) :: Γ.map Fm.shift
    have hev : scaledPairZB.val K zP1 =
        ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT zP1))))
          (pairT (fstT (fstT (fstT (fstT zP1)))) (flagData (fstT (fstT (fstT (fstT zP1)))) (sndT (fstT (fstT (fstT zP1)))) (sndT (sndT (fstT (fstT zP1))))))) *
        (transTwoFlagPairZB F F dH dH).val K zP1 := by
      dsimp only [scaledPairZB]
      simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_ap2, subst_pairT, subst_flagData,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ΔK ⊢[PRAAx] ZT.eq (scaledPairZB.val K zP1) _
    rw [hev]
    have e_p : ΔK ⊢[PRAAx] fstT (fstT (fstT (fstT zP1))) ≐ p1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
    have e_N : ΔK ⊢[PRAAx] sndT (fstT (fstT (fstT zP1))) ≐ N1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
    have e_r : ΔK ⊢[PRAAx] fstT (sndT (fstT (fstT zP1))) ≐ r1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
    have e_zF : ΔK ⊢[PRAAx] sndT (sndT (fstT (fstT zP1))) ≐ zF1 := by ipra_eval [zP1, twoFlagPrimaryPairData]
    have eC : ΔK ⊢[PRAAx] ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT zP1))))
        (pairT (fstT (fstT (fstT (fstT zP1))))
          (flagData (fstT (fstT (fstT (fstT zP1)))) (sndT (fstT (fstT (fstT zP1)))) (sndT (sndT (fstT (fstT zP1)))))) ≐
        ap2 (prodF (clearFactor (flagStepWidth F))) r1 (pairT p1 (flagData p1 N1 zF1)) := by
      ipra_rw [e_p, e_N, e_r, e_zF] using [subst_ap2, subst_pairT, subst_flagData]
    exact zt_mul_congr (zt_ofNat_congr eC) zt_eq_refl

end LeanProofs.IPRA.Algebra.FiniteFields.InducedFlagFunctions
