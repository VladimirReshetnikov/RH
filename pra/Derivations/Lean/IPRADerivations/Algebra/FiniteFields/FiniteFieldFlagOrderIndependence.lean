import IPRADerivations.Algebra.FiniteFields.FiniteFieldInducedFlagFunctions
import IPRADerivations.Core.Division
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Powers
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.FilteredParameters
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.SingleIndexSums

/-! # Bruhat double-coset characterization, permuted-order pairings & pointwise order-independence

General finite-field linear-algebra module (`0` direct or transitive `GRH/` file imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) building on `FiniteFieldInducedFlagFunctions` (Wave 91) to prove:

1. **Section 1 — Left-translation action & double-coset cell-dimension invariance** (3 theorems):
   - `transFlag_mul_eq`
   - `transFlag_twoFlagDimTable_doubleCoset_eq`
   - `transFlag_cellDim_doubleCoset_eq`
2. **Section 2 — Block-permutation matrix `blockPermMat` & Bruhat witness `permWitness`** (3 theorems):
   - `blockPermMat_spec`
   - `permWitness_isGL_and_dimTable`
   - `permWitness_unsplit_and_rowMatch`
3. **Section 3 — Bruhat double-coset characterization, fiber cardinality & stabilizer sum** (3 theorems):
   - `doubleCoset_iff_unsplit_match`
   - `doubleCoset_fiber_card`
   - `doubleCoset_stab_sum_eq`
4. **Section 4 — Parabolic stabilizer permutation invariance, permuted-order pairing & pointwise order-independence** (4 theorems):
   - `parabolicStabOrder_perm_eq`
   - `inducedFlagPrimary_permuted_pairing_cleared`
   - `zt_sum_sq_eq_zero_iff`
   - `inducedFlagPrimary_order_independent` -/

set_option autoImplicit false

open private frameInverse_mul transFlag_at transFlag_mem_iff flagStabInd_cases
  transTwoFlagPairZB_val inducedPairZB_val zb_val_congr_params zt_mk_val_eq
  zt_eq_refl zt_eq_symm zt_eq_trans zt_ofNat_congr zt_mul_congr
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldInducedFlagFunctions
open private flagBasis_spec_at flagBasis_prefix_col_in_subspace colVec_mul_eq_rect
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPrimaryPairing
open private flagStabInd_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit
open private twoFlagJointStabInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation

namespace LeanProofs.IPRA.Algebra.FiniteFields.FlagOrderIndependence

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size size_eq args entry subst_entry pack subst_pack pack_lt pack_at unit subst_unit unit_lt unit_at
   mul subst_mul mul_unit unit_mul mul_eq mul_lt mul_at dot factor factor_at
   conjugate subst_conjugate conjugate_lt conjugate_inverse
   basisChange subst_basisChange basisChange_reverse
   frameTest subst_frameTest frameTest_of frameTest_cases
   frameInverse subst_frameInverse frameInverse_spec
   agree sameColumn ext)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (isSubspace subst_isSubspace isSubspace_zero isSubspace_add
   subOf subst_subOf subOf_at
   spansSubspace subst_spansSubspace spansSubspace_iff
   inFrameSpan subst_inFrameSpan inFrameSpan_iff_coord
   interInd interInd_ne_zero_iff interInd_isSubspace
   subspaceDim subst_subspaceDim subspaceBasis subst_subspaceBasis subspaceBasis_spec
   subspace_card_eq_pw frame_dim_eq_of_spansSubspace colVec colVec_lt
   subspace_dim_le_of_subset colsInSubspace subst_colsInSubspace)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag isFlag_subspace isFlag_step isFlag_zero isFlag_top isFlag_le
   preservesSubspace subst_preservesSubspace preservesSubspace_at preservesSubspace_unit
   preservesSubspace_of_cols preservesFlag subst_preservesFlag preservesFlag_at
   isFlag_dim_top entry_colVec_eq colVec_mul_eq entry_unit_col
   flagBasisIter subst_flagBasisIter flagBasis_spec
   flag_stabilizer_entry_zero)
open LeanProofs.IPRA.SumTactics (sum_const_of sum_split_of_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_of_left_inv isGL_unit isGL_mul isGL_conjugate_iff
   glCount_eq_glOrder)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf subst_blockOf blockOf_lt blockOf_eq_of_interval
   isBoolRowMask rowMaskVecData subst_rowMaskVecData rowMaskVecInd
   rowMaskVecInd_eq_one_iff rowMaskVec_card)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (twoFlagJointStabData subst_twoFlagJointStabData twoFlagJointStabInd
   twoFlagJointStabInd_eq_one_iff lexCellWidth compSum_twoFlag_eq_iter)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagData subst_flagData flagStepWidth
   flagStabData subst_flagStabData flagStabInd
   flagStabInd_eq_one_iff flag_stabilizer_card flag_stabilizer_mul flag_stabilizer_inv
   compSum_flagStepWidth_eq_dim)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
  (flagStepWidthVal subst_flagStepWidthVal
   twoFlagPrimaryPairData subst_twoFlagPrimaryPairData twoFlagPrimaryPairZB)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagData subst_twoFlagData twoFlagDimTable twoFlagDimTable_at
   twoFlagBasisInv twoFlagBasisIter
   twoFlagBasis subst_twoFlagBasis twoFlagBasis_spec twoFlagBasis_row_prefix_spans
   colCellIdx subst_colCellIdx colCellIdx_spec colCellIdx_eq_of_interval)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation (indScaleZB rowSplitPre)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles
  (twoFlag_col_subset_spans)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation
  (canonPair compZB unsplit_row_col_interval_eq zprod_reindex_bij
   twoFlag_primary_pairing_unsplit_matched_cleared twoFlag_primary_pairing_dichotomy)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization
  (clearFactor clearFactor_at_pos clearFactor_at_zero)
open LeanProofs.IPRA.Algebra.FiniteFields.InducedFlagFunctions
  (transFlagData subst_transFlagData transFlag
   transFlag_isFlag transFlag_dim_eq transFlag_stepWidth_eq
   transFlag_preserves_iff transFlag_flagStab_eq transFlag_eq_base_iff
   mulLeftBody mulLeftInvBody mulLeftData subst_mulLeftData mulLeft_permutes conj_permutes
   inducedFlagData subst_inducedFlagData inducedFlagZB inducedFlagPrimary subst_inducedFlagPrimary
   inducedPairZB transTwoFlagPairZB inducedFlagPrimary_inner_eq_twoFlag_sum
   inducedFlagPrimary_squarefree_self_norm_cleared)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum upperArea compStairBody compProdStaircase compStairBody_at
   compGLBody compProdGLOrder compGLBody_at glOrder glOrder_congr
   staircase_zero staircase_congr staircase_comp
   parabolicStabOrder
   vecSum vecOffDiagBody vecOffDiag vecOffDiagBody_at unique_nonempty_cell_of_unsplit)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody cellDim_at)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal transposeCell transposeCell_at
   rowSum subst_rowSum rowOffDiag subst_rowOffDiag
   colSum subst_colSum colOffDiag subst_colOffDiag
   rowMatch subst_rowMatch rowMatchBody inst2_rowMatchBody
   labelCompat subst_labelCompat labelCompat_at
   unsplitRows subst_unsplitRows unsplitCols subst_unsplitCols unsplitRows_at unsplitCols_at unsplit_row_col_roundtrip)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds signed_sum)
open LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction (zprod_ofNat_eq_prod)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes subst_permutes)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase stair_succ square)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto subst_boundedInto boundedInjective subst_boundedInjective
   boundedLeftInv subst_boundedLeftInv bounded_injective_at)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (sgB inst2_sgB one_ne_zero exB wit ex_cases ex_intro ex_elim ex_none)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank retractsVia rank_eq_via)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at delta_sum)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA
  (rem_zero pw_one_le pw_lt_pw_exp pw_le_pw_exp monus_zero monus_self le_succ_self
   prod_one_le_bounded zt_mul_cancel_left)
open LeanProofs.IPRA.Order (succ_le_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local elementary helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i : Fin k => var i.succ) t := rfl

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_up_shift_fun {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t)
      (Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))
        (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u)) =
      Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u := by
  change Syn.subst (Syn.inst t) (Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.shift u)) = Syn.shift u
  rw [Syn.subst_up_shift]
  exact Syn.subst_inst_shift t (Syn.shift u)

private theorem mat_mul_assoc {p : PTm n} (m l k t A B C : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m k t (mul p m l k A B) C ≐ mul p m l t A (mul p l k t B C) :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m l k t A B C h1

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem congrAdd {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] a₁ + b₁ ≐ a₂ + b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_add]

private theorem congrMul {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] a₁ * b₁ ≐ a₂ * b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_mul]

private theorem congrMonus {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_monus]

private theorem congrEqb {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] eqb a₁ b₁ ≐ eqb a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_eqb]

private theorem eqb_symm_local (a b : PTm n) : Γ ⊢[PRAAx] eqb a b ≐ eqb b a := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact (eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq Prf.hyp0.eqSymm).eqSymm
  · exact (eqb_of_ne Prf.hyp0).eqTrans (eqb_of_ne (Prf.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqSymm

private theorem congrBlockOf {w : PTm 2} {k₁ k₂ x₁ x₂ r₁ r₂ : PTm n}
    (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] blockOf w k₁ x₁ r₁ ≐ blockOf w k₂ x₂ r₂ := by
  ipra_rw [hk, hx, hr] using [subst_blockOf]

private theorem congrCompSum {w : PTm 2} {s₁ s₂ x₁ x₂ : PTm n}
    (hs : Γ ⊢[PRAAx] s₁ ≐ s₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] compSum w s₁ x₁ ≐ compSum w s₂ x₂ := by
  ipra_rw [hs, hx] using [subst_compSum_local]

private theorem eq_one_zero_bot {t : PTm n} (φ : Fm PTm n)
    (h1 : Γ ⊢[PRAAx] t ≐ one) (h0 : Γ ⊢[PRAAx] t ≐ zero) : Γ ⊢[PRAAx] φ :=
  one_ne_zero φ (h1.eqSymm.eqTrans h0)

private theorem isGL_basisChange {p N A : PTm n}
    (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] basisChange p N A (frameInverse p N N A) :=
  let h := frameInverse_spec hA.andE₂
  .andI hA.andE₁ (.andI h.andE₁ h.andE₂)

private theorem frameTest_congr_mat {p N M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p N N M₁ ≐ frameTest p N N M₂ := by
  ipra_rw [h] using [subst_frameTest]

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [h] using [subst_entry]

private theorem frameInverse_congr_mat {p N M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameInverse p N N M₁ ≐ frameInverse p N N M₂ := by
  ipra_rw [h] using [subst_frameInverse]

private theorem isGL_congr_mat {p N M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) (hgl : Γ ⊢[PRAAx] isGL p N M₁) :
    Γ ⊢[PRAAx] isGL p N M₂ :=
  .andI (lt_congr h (.eqRefl _) hgl.andE₁) ((frameTest_congr_mat h).eqSymm.eqTrans hgl.andE₂)

private theorem frameInverse_isGL {p N A : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] isGL p N (frameInverse p N N A) := by
  have hbc := isGL_basisChange hA
  exact isGL_of_left_inv hbc.andE₂.andE₁ hbc.andE₁ (basisChange_reverse hp hbc)

private theorem frameInverse_invol {p N A : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] frameInverse p N N (frameInverse p N N A) ≐ A := by
  have h1 := le_trans Common.one_le_two hp
  have hbc := isGL_basisChange hA
  have hLgl := frameInverse_isGL hp hA
  have hbcL := isGL_basisChange hLgl
  have ha := mat_mul_assoc N N N N (frameInverse p N N (frameInverse p N N A)) (frameInverse p N N A) A h1
  have hb := (mul_eq p N N N hbcL.andE₂.andE₂ (.eqRefl A)).eqTrans (unit_mul hp hA.andE₁)
  have hc := (mul_eq p N N N (.eqRefl (frameInverse p N N (frameInverse p N N A))) hbc.andE₂.andE₂).eqTrans (mul_unit hp hbcL.andE₂.andE₁)
  exact hc.eqSymm.eqTrans (ha.eqSymm.eqTrans hb)

private theorem mul_left_inv_vec {p N H L v : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hHL : Γ ⊢[PRAAx] mul p N N N H L ≐ unit p N)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    Γ ⊢[PRAAx] mul p N N one H (mul p N N one L v) ≐ v :=
  (mat_mul_assoc N N N one H L v h1).eqSymm.eqTrans
    ((mul_eq p N N one hHL (.eqRefl v)).eqTrans (unit_mul h2 hv))

private theorem mul_left_inv_mat {p N H L A : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hHL : Γ ⊢[PRAAx] mul p N N N H L ≐ unit p N)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] mul p N N N H (mul p N N N L A) ≐ A :=
  (mat_mul_assoc N N N N H L A h1).eqSymm.eqTrans
    ((mul_eq p N N N hHL (.eqRefl A)).eqTrans (unit_mul h2 hA))

private theorem mul_right_inv_mat {p N A H L : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hHL : Γ ⊢[PRAAx] mul p N N N H L ≐ unit p N)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] mul p N N N (mul p N N N A H) L ≐ A :=
  (mat_mul_assoc N N N N A H L h1).eqTrans
    ((mul_eq p N N N (.eqRefl A) hHL).eqTrans (mul_unit h2 hA))

/-- A bijection `(σ, σInv)` on `{0, …, r − 1}` with parameters `(zS, zSI)`. -/
def isPermPair (σ σInv : PTm 2) (r zS zSI : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    lt (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift r) ⋏
    lt (inst2 σInv (var 0) (Syn.shift zSI)) (Syn.shift r) ⋏
    (inst2 σInv (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zSI) ≐ var 0) ⋏
    (inst2 σ (inst2 σInv (var 0) (Syn.shift zSI)) (Syn.shift zS) ≐ var 0))

@[simp] theorem subst_isPermPair {k : ℕ} (τ : Fin n → PTm k) (σ σInv : PTm 2) (r zS zSI : PTm n) :
    (isPermPair σ σInv r zS zSI).subst τ =
      isPermPair σ σInv (Syn.subst τ r) (Syn.subst τ zS) (Syn.subst τ zSI) := by
  simp [isPermPair, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2,
    Syn.subst_var, shift_eq_subst, subst_up_shift_raw]

private theorem isPermPair_at {σ σInv : PTm 2} {r zS zSI i : PTm n}
    (hp : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx]
      lt (inst2 σ i zS) r ⋏
      lt (inst2 σInv i zSI) r ⋏
      (inst2 σInv (inst2 σ i zS) zSI ≐ i) ⋏
      (inst2 σ (inst2 σInv i zSI) zS ≐ i) := by
  have hq := Prf.allE i hp
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2,
    Syn.subst_var, Syn.inst_zero, shift_eq_subst, subst_inst_shift_raw] at hq
  exact hq.impE hi

private theorem isPermPair_symm {σ σInv : PTm 2} {r zS zSI : PTm n}
    (hp : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI) :
    Γ ⊢[PRAAx] isPermPair σInv σ r zSI zS := by
  unfold isPermPair
  ipra_enter [hi] with [hp] using [subst_lt, subst_inst2]
  have ha := isPermPair_at hp hi
  exact .andI ha.andE₂.andE₁ (.andI ha.andE₁ (.andI ha.andE₂.andE₂.andE₂ ha.andE₂.andE₂.andE₁))

/-! ## Section 1 — Left-translation action & double-coset cell-dimension invariance -/

/-- 1. Left translation of a flag is associative: `(A · B) · G = A · (B · G)` pointwise. -/
theorem transFlag_mul_eq {G : PTm 2} {p N A B zG k v : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (hA : Γ ⊢[PRAAx] isGL p N A) (hB : Γ ⊢[PRAAx] isGL p N B)
    (_hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] neg (inst2 (transFlag G) v (pairT k (transFlagData p N (mul p N N N A B) zG)) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 (transFlag (transFlag G)) v (pairT k (transFlagData p N A (transFlagData p N B zG))) ≐ zero)) := by
  have h1 := le_trans Common.one_le_two h2
  have hinv := frameInverse_mul h2 hA hB
  have hvec : Γ ⊢[PRAAx]
      mul p N N one (frameInverse p N N (mul p N N N A B)) v ≐
      mul p N N one (frameInverse p N N B) (mul p N N one (frameInverse p N N A) v) :=
    (mul_eq p N N one hinv (.eqRefl v)).eqTrans
      (mat_mul_assoc N N N one (frameInverse p N N B) (frameInverse p N N A) v h1)
  have hiff1 := transFlag_mem_iff (Γ := Γ) (F := G) (p := p) (N := N) (H := mul p N N N A B) (z := zG) (k := k) (v := v)
  have hiff2 := transFlag_mem_iff (Γ := Γ) (F := transFlag G) (p := p) (N := N) (H := A) (z := transFlagData p N B zG) (k := k) (v := v)
  have hiff3 := transFlag_mem_iff (Γ := Γ) (F := G) (p := p) (N := N) (H := B) (z := zG) (k := k) (v := mul p N N one (frameInverse p N N A) v)
  have hcong : (Γ ⊢[PRAAx] neg (inst2 G (mul p N N one (frameInverse p N N (mul p N N N A B)) v) (pairT k zG) ≐ zero)) ↔
      (Γ ⊢[PRAAx] neg (inst2 G (mul p N N one (frameInverse p N N B) (mul p N N one (frameInverse p N N A) v)) (pairT k zG) ≐ zero)) :=
    ⟨fun h => .impI (h.wk.impE ((congrInst2 G hvec.wk (.eqRefl _)).eqTrans Prf.hyp0)),
     fun h => .impI (h.wk.impE ((congrInst2 G hvec.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0))⟩
  exact hiff1.trans (hcong.trans (hiff3.symm.trans hiff2.symm))

/-- Vector membership in `W` is preserved by `u ∈ Stab(W)` and `u⁻¹`. -/
private theorem preservesSubspace_iff_inv {W : PTm 2} {p N u z v : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hu : Γ ⊢[PRAAx] isGL p N u)
    (hpres : Γ ⊢[PRAAx] preservesSubspace W p N u z)
    (hpresInv : Γ ⊢[PRAAx] preservesSubspace W p N (frameInverse p N N u) z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] neg (inst2 W (mul p N N one (frameInverse p N N u) v) z ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) := by
  have hbc := isGL_basisChange hu
  have hHL := basisChange_reverse h2 hbc
  constructor
  · intro hm
    have h1' := preservesSubspace_at hpres (mul_lt N N one _ v h1) hm
    have hrec := mul_left_inv_vec h2 h1 hHL hv
    exact .impI (h1'.wk.impE ((congrInst2 W hrec.wk (.eqRefl _)).eqTrans Prf.hyp0))
  · intro hm
    exact preservesSubspace_at hpresInv hv hm

/-- Pointwise membership equivalence for `F_i ∩ (u · K · v · G)_j` vs `u⁻¹ · (F_i ∩ (K · G)_j)`. -/
private theorem doubleCoset_inter_mem_iff {F G : PTm 2} {p N u K v zF zG i j w : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hu : Γ ⊢[PRAAx] isGL p N u) (hup : Γ ⊢[PRAAx] preservesSubspace F p N u (pairT i zF))
    (hupInv : Γ ⊢[PRAAx] preservesSubspace F p N (frameInverse p N N u) (pairT i zF))
    (hK : Γ ⊢[PRAAx] isGL p N K)
    (hv : Γ ⊢[PRAAx] isGL p N v) (hvp : Γ ⊢[PRAAx] preservesSubspace G p N v (pairT j zG))
    (hvpInv : Γ ⊢[PRAAx] preservesSubspace G p N (frameInverse p N N v) (pairT j zG))
    (hw : Γ ⊢[PRAAx] lt w (size p N one)) :
    let uKv := mul p N N N (mul p N N N u K) v
    let zK := transFlagData p N K zG
    let zUKV := transFlagData p N uKv zG
    (Γ ⊢[PRAAx] neg (inst2 (interInd F (transFlag G)) w (pairT (pairT i zF) (pairT j zUKV)) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 (interInd F (transFlag G)) (mul p N N one (frameInverse p N N u) w) (pairT (pairT i zF) (pairT j zK)) ≐ zero)) := by
  intro uKv zK zUKV
  have huK := isGL_mul h2 hu hK
  have hLw_lt := mul_lt N N one (frameInverse p N N u) w h1
  have hKLw_lt := mul_lt N N one (frameInverse p N N K) (mul p N N one (frameInverse p N N u) w) h1
  have hF_iff := (preservesSubspace_iff_inv h2 h1 hu hup hupInv hw).symm
  have hG_iff : (Γ ⊢[PRAAx] neg (inst2 (transFlag G) w (pairT j zUKV) ≐ zero)) ↔
      (Γ ⊢[PRAAx] neg (inst2 (transFlag G) (mul p N N one (frameInverse p N N u) w) (pairT j zK) ≐ zero)) := by
    have t1 := transFlag_mul_eq (G := G) (p := p) (N := N) (A := mul p N N N u K) (B := v) (zG := zG) (k := j) h2 huK hv hw
    have t2 := transFlag_mem_iff (Γ := Γ) (F := transFlag G) (p := p) (N := N) (H := mul p N N N u K) (z := transFlagData p N v zG) (k := j) (v := w)
    have hinv_uK := frameInverse_mul h2 hu hK
    have hvec1 : Γ ⊢[PRAAx]
        mul p N N one (frameInverse p N N (mul p N N N u K)) w ≐
        mul p N N one (frameInverse p N N K) (mul p N N one (frameInverse p N N u) w) :=
      (mul_eq p N N one hinv_uK (.eqRefl w)).eqTrans
        (mat_mul_assoc N N N one (frameInverse p N N K) (frameInverse p N N u) w h1)
    have t3 : (Γ ⊢[PRAAx] neg (inst2 (transFlag G) (mul p N N one (frameInverse p N N (mul p N N N u K)) w) (pairT j (transFlagData p N v zG)) ≐ zero)) ↔
        (Γ ⊢[PRAAx] neg (inst2 (transFlag G) (mul p N N one (frameInverse p N N K) (mul p N N one (frameInverse p N N u) w)) (pairT j (transFlagData p N v zG)) ≐ zero)) :=
      ⟨fun h => .impI (h.wk.impE ((congrInst2 (transFlag G) hvec1.wk (.eqRefl _)).eqTrans Prf.hyp0)),
       fun h => .impI (h.wk.impE ((congrInst2 (transFlag G) hvec1.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0))⟩
    have t4 := transFlag_mem_iff (Γ := Γ) (F := G) (p := p) (N := N) (H := v) (z := zG) (k := j) (v := mul p N N one (frameInverse p N N K) (mul p N N one (frameInverse p N N u) w))
    have t5 := preservesSubspace_iff_inv h2 h1 hv hvp hvpInv hKLw_lt
    have t6 := (transFlag_mem_iff (Γ := Γ) (F := G) (p := p) (N := N) (H := K) (z := zG) (k := j) (v := mul p N N one (frameInverse p N N u) w)).symm
    exact t1.trans (t2.trans (t3.trans (t4.trans (t5.trans t6))))
  constructor
  · intro hm
    have hp' := (interInd_ne_zero_iff F (transFlag G) _ _ _).mp hm
    exact (interInd_ne_zero_iff F (transFlag G) _ _ _).mpr (.andI (hF_iff.mp hp'.andE₁) (hG_iff.mp hp'.andE₂))
  · intro hm
    have hp' := (interInd_ne_zero_iff F (transFlag G) _ _ _).mp hm
    exact (interInd_ne_zero_iff F (transFlag G) _ _ _).mpr (.andI (hF_iff.mpr hp'.andE₁) (hG_iff.mpr hp'.andE₂))

/-- 2. Double-coset invariance of the two-flag intersection dimension table:
for `u ∈ Stab(F)`, `v ∈ Stab(G)`, `K ∈ GL_N(𝔽_p)`, `i ≤ r`, `j ≤ s`,
`dim(F_i ∩ (u · K · v · G)_j) = dim(F_i ∩ (K · G)_j)`. -/
theorem transFlag_twoFlagDimTable_doubleCoset_eq {F G : PTm 2} {p N r s u K v zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hu : Γ ⊢[PRAAx] isGL p N u) (hup : Γ ⊢[PRAAx] preservesFlag F p N r u zF)
    (hK : Γ ⊢[PRAAx] isGL p N K)
    (hv : Γ ⊢[PRAAx] isGL p N v) (hvp : Γ ⊢[PRAAx] preservesFlag G p N s v zG)
    (hi : Γ ⊢[PRAAx] le i r) (hj : Γ ⊢[PRAAx] le j s) :
    let uKv := mul p N N N (mul p N N N u K) v
    Γ ⊢[PRAAx]
      cellVal (twoFlagDimTable F (transFlag G)) i j (twoFlagData p N zF (transFlagData p N uKv zG)) ≐
      cellVal (twoFlagDimTable F (transFlag G)) i j (twoFlagData p N zF (transFlagData p N K zG)) := by
  intro uKv
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have huInv_all := flag_stabilizer_inv hp hF hu hup
  have hvInv_all := flag_stabilizer_inv hp hG hv hvp
  have hup_i := preservesFlag_at hup hi
  have hupInv_i := preservesFlag_at huInv_all hi
  have hvp_j := preservesFlag_at hvp hj
  have hvpInv_j := preservesFlag_at hvInv_all hj
  have hKG := transFlag_isFlag hp hG hK
  have huK := isGL_mul h2 hu hK
  have huKv_gl := isGL_mul h2 huK hv
  have huKvG := transFlag_isFlag hp hG huKv_gl
  have hbcU := isGL_basisChange hu
  have hUL := basisChange_reverse h2 hbcU
  let zK := transFlagData p N K zG
  let zUKV := transFlagData p N uKv zG
  let zIK := pairT (pairT i zF) (pairT j zK)
  let zIUKV := pairT (pairT i zF) (pairT j zUKV)
  have hIK := interInd_isSubspace (isFlag_subspace hF hi) (isFlag_subspace hKG hj)
  have hIUKV := interInd_isSubspace (isFlag_subspace hF hi) (isFlag_subspace huKvG hj)
  have hbK := subspaceBasis_spec hp hIK
  have hbUKV := subspaceBasis_spec hp hIUKV
  let d := subspaceDim (interInd F (transFlag G)) p N zIK
  let B := subspaceBasis (interInd F (transFlag G)) p N zIK
  let L := frameInverse p N N u
  let B' := mul p N N d u B
  let Linv' := mul p d N N (frameInverse p N d B) L
  have hB_inv := frameInverse_spec hbK.andE₂.andE₂.andE₁
  have hB'_lt : Γ ⊢[PRAAx] lt B' (size p N d) := mul_lt N N d u B h1
  have hLinv'_lt : Γ ⊢[PRAAx] lt Linv' (size p d N) := mul_lt d N N _ L h1
  have hft' : Γ ⊢[PRAAx] frameTest p N d B' ≐ one := by
    refine frameTest_of hLinv'_lt ?_
    have ha := mat_mul_assoc d N N d (frameInverse p N d B) L (mul p N N d u B) h1
    have hb := (mat_mul_assoc N N N d L u B h1).eqSymm
    have hc := (mul_eq p N N d hbcU.andE₂.andE₂ (.eqRefl B)).eqTrans (unit_mul h2 hbK.andE₂.andE₁)
    exact ha.eqTrans ((mul_eq p d N d (.eqRefl _) (hb.eqTrans hc)).eqTrans hB_inv.andE₂)
  have hsp' : Γ ⊢[PRAAx] spansSubspace (interInd F (transFlag G)) p N d B' zIUKV := by
    unfold spansSubspace
    dsimp only [d, B, B', L, uKv, zK, zUKV, zIK, zIUKV] at hB'_lt hft' hbcU hUL hbK hup_i hupInv_i hvp_j hvpInv_j ⊢
    ipra_enter [hw] with [h2, h1, hu, hK, hv, hup_i, hupInv_i, hvp_j, hvpInv_j, hbcU, hUL, hbK, hB'_lt, hft']
      using [subst_lt, subst_size, subst_inst2, subst_inFrameSpan, subst_pairT,
             subst_transFlagData, subst_mul, subst_frameTest, subst_spansSubspace,
             subst_basisChange, subst_frameInverse, subst_unit, subst_subspaceDim, subst_subspaceBasis,
             subst_preservesSubspace]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let u1 := Syn.shift u; let K1 := Syn.shift K; let v1 := Syn.shift v
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let i1 := Syn.shift i; let j1 := Syn.shift j
    let uKv1 := mul p1 N1 N1 N1 (mul p1 N1 N1 N1 u1 K1) v1
    let zK1 := transFlagData p1 N1 K1 zG1
    let zUKV1 := transFlagData p1 N1 uKv1 zG1
    let zIK1 := pairT (pairT i1 zF1) (pairT j1 zK1)
    let zIUKV1 := pairT (pairT i1 zF1) (pairT j1 zUKV1)
    let d1 := subspaceDim (interInd F (transFlag G)) p1 N1 zIK1
    let B1 := subspaceBasis (interInd F (transFlag G)) p1 N1 zIK1
    let L1 := frameInverse p1 N1 N1 u1
    let B1' := mul p1 N1 N1 d1 u1 B1
    let w : PTm (n + 1) := var 0
    let Δw := lt w (size p1 N1 one) :: Γ.map Fm.shift
    have hLw_lt : Δw ⊢[PRAAx] lt (mul p1 N1 N1 one L1 w) (size p1 N1 one) := mul_lt N1 N1 one L1 w h1
    refine .andI ?_ ?_
    · let ψ := neg (inst2 (interInd F (transFlag G)) w zIUKV1 ≐ zero)
      let Δw1 := ψ :: Δw
      have h2_1 : Δw1 ⊢[PRAAx] le two p1 := h2.wk
      have h1_1 : Δw1 ⊢[PRAAx] le one p1 := h1.wk
      have hu1 : Δw1 ⊢[PRAAx] isGL p1 N1 u1 := hu.wk
      have hK1 : Δw1 ⊢[PRAAx] isGL p1 N1 K1 := hK.wk
      have hv1 : Δw1 ⊢[PRAAx] isGL p1 N1 v1 := hv.wk
      have hw1 : Δw1 ⊢[PRAAx] lt w (size p1 N1 one) := hw.wk
      have hmK := (doubleCoset_inter_mem_iff (Γ := Δw1) h2_1 h1_1 hu1 hup_i.wk hupInv_i.wk hK1 hv1 hvp_j.wk hvpInv_j.wk hw1).mp Prf.hyp0
      have hbK1 := hbK.wk (ψ := ψ)
      have hLw1 : Δw1 ⊢[PRAAx] lt (mul p1 N1 N1 one L1 w) (size p1 N1 one) := hLw_lt.wk
      have ⟨c, hc_lt, hBc⟩ := (inFrameSpan_iff_coord h2_1 hbK1.andE₂.andE₁ hbK1.andE₂.andE₂.andE₁ hLw1).mp
        ((spansSubspace_iff hbK1.andE₂.andE₂.andE₂.andE₂ hLw1).mp hmK)
      have hrec := mul_left_inv_vec (Γ := Δw1) h2_1 h1_1 hUL.wk hw1
      have hB'c : Δw1 ⊢[PRAAx] mul p1 N1 d1 one B1' c ≐ w :=
        (mat_mul_assoc (Γ := Δw1) N1 N1 d1 one u1 B1 c h1_1).eqTrans
          ((mul_eq (Γ := Δw1) p1 N1 N1 one (.eqRefl u1) hBc).eqTrans hrec)
      exact .impI ((inFrameSpan_iff_coord h2_1 hB'_lt.wk hft'.wk hw1).mpr ⟨c, hc_lt, hB'c⟩)
    · let ψ := inFrameSpan p1 N1 d1 B1' w
      let Δw1 := ψ :: Δw
      have h2_1 : Δw1 ⊢[PRAAx] le two p1 := h2.wk
      have h1_1 : Δw1 ⊢[PRAAx] le one p1 := h1.wk
      have hu1 : Δw1 ⊢[PRAAx] isGL p1 N1 u1 := hu.wk
      have hK1 : Δw1 ⊢[PRAAx] isGL p1 N1 K1 := hK.wk
      have hv1 : Δw1 ⊢[PRAAx] isGL p1 N1 v1 := hv.wk
      have hw1 : Δw1 ⊢[PRAAx] lt w (size p1 N1 one) := hw.wk
      have ⟨c, hc_lt, hB'c⟩ := (inFrameSpan_iff_coord h2_1 hB'_lt.wk hft'.wk hw1).mp Prf.hyp0
      have hbK1 := hbK.wk (ψ := ψ)
      have hBc : Δw1 ⊢[PRAAx] mul p1 N1 d1 one B1 c ≐ mul p1 N1 N1 one L1 w := by
        have ha := mul_eq (Γ := Δw1) p1 N1 N1 one (.eqRefl L1) hB'c
        have hb := (mat_mul_assoc (Γ := Δw1) N1 N1 d1 one L1 B1' c h1_1).eqSymm
        have hc := (mat_mul_assoc (Γ := Δw1) N1 N1 N1 d1 L1 u1 B1 h1_1).eqSymm
        have hd : Δw1 ⊢[PRAAx] mul p1 N1 N1 d1 (mul p1 N1 N1 N1 L1 u1) B1 ≐ B1 :=
          (mul_eq (Γ := Δw1) p1 N1 N1 d1 hbcU.wk.andE₂.andE₂ (.eqRefl B1)).eqTrans (unit_mul h2_1 hbK1.andE₂.andE₁)
        exact ((mul_eq (Γ := Δw1) p1 N1 d1 one hd (.eqRefl c)).eqSymm.eqTrans
          ((mul_eq (Γ := Δw1) p1 N1 d1 one hc.eqSymm (.eqRefl c)).eqTrans (hb.eqSymm.eqTrans ha)))
      have hmK := (spansSubspace_iff hbK1.andE₂.andE₂.andE₂.andE₂ hLw_lt.wk).mpr
        ((inFrameSpan_iff_coord h2_1 hbK1.andE₂.andE₁ hbK1.andE₂.andE₂.andE₁ hLw_lt.wk).mpr ⟨c, hc_lt, hBc⟩)
      exact .impI ((doubleCoset_inter_mem_iff (Γ := Δw1) h2_1 h1_1 hu1 hup_i.wk hupInv_i.wk hK1 hv1 hvp_j.wk hvpInv_j.wk hw1).mpr hmK)
  have ht1 := twoFlagDimTable_at (Γ := Γ) F (transFlag G) p N zF zUKV i j
  have ht2 := twoFlagDimTable_at (Γ := Γ) F (transFlag G) p N zF zK i j
  have hdeq := frame_dim_eq_of_spansSubspace h2
    hbUKV.andE₂.andE₁ hbUKV.andE₂.andE₂.andE₁ hbUKV.andE₂.andE₂.andE₂.andE₂
    hB'_lt hft' hsp'
  exact ht1.eqTrans (hdeq.eqTrans ht2.eqSymm)

/-- 3. Double-coset invariance of every two-flag cell dimension `cellDim(F_i, (K · G)_j)`. -/
theorem transFlag_cellDim_doubleCoset_eq {F G : PTm 2} {p N r s u K v zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hu : Γ ⊢[PRAAx] isGL p N u) (hup : Γ ⊢[PRAAx] preservesFlag F p N r u zF)
    (hK : Γ ⊢[PRAAx] isGL p N K)
    (hv : Γ ⊢[PRAAx] isGL p N v) (hvp : Γ ⊢[PRAAx] preservesFlag G p N s v zG)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    let uKv := mul p N N N (mul p N N N u K) v
    let A_tbl := cellDimBody (twoFlagDimTable F (transFlag G))
    Γ ⊢[PRAAx]
      cellVal A_tbl i j (twoFlagData p N zF (transFlagData p N uKv zG)) ≐
      cellVal A_tbl i j (twoFlagData p N zF (transFlagData p N K zG)) := by
  intro uKv A_tbl
  have d00 := transFlag_twoFlagDimTable_doubleCoset_eq hp hF hG hu hup hK hv hvp (le_of_lt hi) (le_of_lt hj)
  have d01 := transFlag_twoFlagDimTable_doubleCoset_eq hp hF hG hu hup hK hv hvp (le_of_lt hi) hj
  have d10 := transFlag_twoFlagDimTable_doubleCoset_eq hp hF hG hu hup hK hv hvp hi (le_of_lt hj)
  have d11 := transFlag_twoFlagDimTable_doubleCoset_eq hp hF hG hu hup hK hv hvp hi hj
  have h1 := LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_at (Γ := Γ) (twoFlagDimTable F (transFlag G)) i j (twoFlagData p N zF (transFlagData p N uKv zG))
  have h2 := LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_at (Γ := Γ) (twoFlagDimTable F (transFlag G)) i j (twoFlagData p N zF (transFlagData p N K zG))
  exact h1.eqTrans ((congrMonus (congrAdd d11 d00) (congrAdd d01 d10)).eqTrans h2.eqSymm)

/-! ## Section 2 — Block-permutation matrix `blockPermMat` & Bruhat witness `permWitness` -/

private theorem subst_sg_local {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst σ (sg t) = sg (Syn.subst σ t) := by
  simp [sg]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_digit {k r : ℕ} (σ : Fin k → PTm r) (m w i : PTm k) :
    Syn.subst σ (digit m w i) = digit (Syn.subst σ m) (Syn.subst σ w) (Syn.subst σ i) := by
  simp [digit, subst_ap2, rem, quo]

private theorem subst_colVec_local {k r : ℕ} (σ : Fin k → PTm r) (p N M j : PTm k) :
    Syn.subst σ (colVec p N M j) =
      colVec (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ M) (Syn.subst σ j) := by
  simp [colVec]

private theorem congrPair {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_pairT]

private theorem congrSg {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sg a ≐ sg b :=
  Common.congrSg h

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem congrColVec_local {p N M₁ M₂ c : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] colVec p N M₁ c ≐ colVec p N M₂ c := by
  ipra_rw [h] using [subst_colVec_local]

private theorem congrEntry_row {p N M r₁ r₂ c : PTm n} (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] entry p N M r₁ c ≐ entry p N M r₂ c := by
  ipra_rw [hr] using [subst_entry]

private theorem flagStepWidth_at_eq (F : PTm 2) (p N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (flagStepWidth F) i (flagData p N z) ≐ flagStepWidthVal F p N z i :=
  .eqRefl _

private theorem add_lt_add_left_local {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) :=
  le_congr (add_succ a b) (.eqRefl _) (add_le_add_left a h)

private theorem monus_eq_zero_of_le_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus a b ≐ zero :=
  (congrMonus (.eqRefl a) (eq_add_of_le h)).eqTrans (LeanProofs.IPRA.monus_add a (monus b a))

private theorem rem_eq_of_lt_two {a p : PTm n} (h2 : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] a ≐ zero ⋎ a ≐ one) :
    Γ ⊢[PRAAx] rem a p ≐ a := by
  have hp_pos := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  refine .orE ha ?_ ?_
  · exact (congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans ((rem_zero p).eqTrans Prf.hyp0.eqSymm)
  · have h1_lt : Γ ⊢[PRAAx] lt one p := h2
    exact (congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans ((rem_of_lt hp_pos.wk h1_lt.wk).eqTrans Prf.hyp0.eqSymm)

private theorem quo_eq_zero_of_lt_local {x K : PTm n} (h : Γ ⊢[PRAAx] lt x K) :
    Γ ⊢[PRAAx] quo x K ≐ zero := by
  have hK1 : Γ ⊢[PRAAx] le one K := le_trans (succ_le_succ (zero_le x)) h
  have hdm := (div_mod_at (x := x) (Common.pos_of_one_le hK1)).andE₁
  ipra_cases (zero_or_succ (quo x K)) as [hz, hs] with [h, hdm]
  · exact hz
  · have hq1 : _ ⊢[PRAAx] le one (quo x K) :=
      le_congr (.eqRefl one) hs.eqSymm (succ_le_succ (zero_le (pred (quo x K))))
    have hK_le : _ ⊢[PRAAx] le K x :=
      le_trans (le_congr (Common.mul_one_right K) (.eqRefl _) (Common.mul_le_mul (le_refl K) hq1))
        (le_congr (.eqRefl _) hdm.eqSymm (le_add_right _ _))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le h hK_le))

private theorem digit_eq_zero_of_lt_pw {p k c d : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hdk : Γ ⊢[PRAAx] le d k) (hc : Γ ⊢[PRAAx] lt c (pw p d)) :
    Γ ⊢[PRAAx] digit p c k ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt c (pw p k) := lt_of_lt_of_le hc (pw_le_pw_exp h1 hdk)
  unfold digit
  exact (congrAp2 remF (quo_eq_zero_of_lt_local hlt) (.eqRefl p)).eqTrans (rem_zero p)

private theorem eqb_cases_eq {a b : PTm n} :
    Γ ⊢[PRAAx] eqb a b ≐ zero ⋎ eqb a b ≐ one :=
  .orE (eq_or_ne a b) (.orI₂ (eqb_of_eq Prf.hyp0)) (.orI₁ (eqb_of_ne Prf.hyp0))

private theorem monus_add_self (a b : PTm n) : Γ ⊢[PRAAx] monus (a + b) a ≐ b :=
  add_left_cancel (eq_add_of_le (le_add_right a b)).eqSymm

private theorem lt_monus_of_lt_add {a b c : PTm n}
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] lt b (a + c)) :
    Γ ⊢[PRAAx] lt (monus b a) c := by
  have hb := eq_add_of_le h1
  ipra_cases (lt_or_le (monus b a) c) as [hlt, hge] with [h2, hb]
  · exact hlt
  · exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_congr hb (.eqRefl _) h2) (add_le_add_left a hge)))

private theorem compSum_mono_le_local (w : PTm 2) {a b x : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (compSum w a x) (compSum w b x) := by
  have hsp := sum_split_of_eq w (x := x) (eq_add_of_le hab)
  exact le_congr (.eqRefl _) hsp.eqSymm (le_add_right _ _)

private theorem compSum_succ_eq (w : PTm 2) (a x : PTm n) :
    Γ ⊢[PRAAx] compSum w (succ a) x ≐ compSum w a x + inst2 w a x :=
  sum_succ w a x

private theorem compSum_zero_eq (w : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] compSum w zero x ≐ zero :=
  sum_zero w x

private theorem pw_inj {p a b : PTm n} (h2 : Γ ⊢[PRAAx] le two p)
    (heq : Γ ⊢[PRAAx] pw p a ≐ pw p b) : Γ ⊢[PRAAx] a ≐ b := by
  have h1lt : Γ ⊢[PRAAx] lt one p := h2
  ipra_cases (lt_or_le a b) as [hab, hba] with [h1lt, heq]
  · exact .botE _ (lt_irrefl _ _ (lt_congr heq (.eqRefl _) (pw_lt_pw_exp h1lt hab)))
  · ipra_cases (lt_or_eq_of_le hba) as [hblt, hbeq] with [h1lt, heq]
    · exact .botE _ (lt_irrefl _ _ (lt_congr heq.eqSymm (.eqRefl _) (pw_lt_pw_exp h1lt hblt)))
    · exact hbeq.eqSymm

private theorem ltB_at_lt {x y : PTm n} (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] sg (monus y x) ≐ one := by
  have hm := eq_add_of_le (le_of_lt h)
  have hne : Γ ⊢[PRAAx] neg (monus y x ≐ zero) := by
    refine .impI ?_
    have hyx : (monus y x ≐ zero) :: Γ ⊢[PRAAx] y ≐ x :=
      hm.wk.eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero x))
    exact lt_irrefl _ _ (lt_congr (.eqRefl _) hyx h.wk)
  exact sg_of_ne hne

private theorem ltB_at_le {x y : PTm n} (h : Γ ⊢[PRAAx] le y x) :
    Γ ⊢[PRAAx] sg (monus y x) ≐ zero :=
  (congrSg (monus_eq_zero_of_le_local h)).eqTrans sg_zero

private theorem ltB_cases (x y : PTm n) :
    Γ ⊢[PRAAx] sg (monus y x) ≐ zero ⋎ sg (monus y x) ≐ one := by
  ipra_cases (lt_or_le x y) as [hlt, hle]
  · exact .orI₂ (ltB_at_lt hlt)
  · exact .orI₁ (ltB_at_le hle)

private theorem ltB_diff_eqb (x j : PTm n) :
    Γ ⊢[PRAAx] monus (sg (monus (succ j) x)) (sg (monus j x)) ≐ eqb j x := by
  ipra_cases (lt_or_le x j) as [h1, h2]
  · have a1 := ltB_at_lt (lt_of_lt_of_le h1 (le_succ_self j))
    have a2 := ltB_at_lt h1
    have hne : _ ⊢[PRAAx] neg (j ≐ x) := .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 h1.wk))
    exact (congrMonus a1 a2).eqTrans ((monus_self one).eqTrans (eqb_of_ne hne).eqSymm)
  · ipra_cases (lt_or_eq_of_le h2) as [h3, heq]
    · have a1 := ltB_at_le h3
      have a2 := ltB_at_le (h2.wk (ψ := lt j x))
      have hne : _ ⊢[PRAAx] neg (j ≐ x) := .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) h3.wk))
      exact (congrMonus a1 a2).eqTrans ((monus_zero zero).eqTrans (eqb_of_ne hne).eqSymm)
    · have a1 := ltB_at_lt (le_congr (.eqRefl (succ x)) (congrSucc heq.eqSymm) (le_refl (succ x)))
      have a2 := ltB_at_le (le_congr heq.eqSymm (.eqRefl _) (le_refl x))
      exact (congrMonus a1 a2).eqTrans ((monus_zero one).eqTrans (eqb_of_eq heq).eqSymm)

/-- Width-matching predicate under a permutation `σ`: `∀ i < r, wF(i) = wG(σ(i))`. -/
def matchWidths (wF wG σ : PTm 2) (r xF xG zS : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    inst2 wF (var 0) (Syn.shift xF) ≐ inst2 wG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift xG))

@[simp] theorem subst_matchWidths {k : ℕ} (τ : Fin n → PTm k)
    (wF wG σ : PTm 2) (r xF xG zS : PTm n) :
    (matchWidths wF wG σ r xF xG zS).subst τ =
      matchWidths wF wG σ (Syn.subst τ r) (Syn.subst τ xF) (Syn.subst τ xG) (Syn.subst τ zS) := by
  simp [matchWidths, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
    Syn.subst_var, shift_eq_subst, subst_up_shift_raw]

private theorem matchWidths_at {wF wG σ : PTm 2} {r xF xG zS i : PTm n}
    (h : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 wF i xF ≐ inst2 wG (inst2 σ i zS) xG := by
  have hq := Prf.allE i h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
    shift_eq_subst, subst_inst_shift_raw] at hq
  exact hq.impE hi

private theorem matchWidths_symm {wF wG σ σInv : PTm 2} {r xF xG zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS) :
    Γ ⊢[PRAAx] matchWidths wG wF σInv r xG xF zSI := by
  unfold matchWidths
  ipra_enter [hj] with [hperm, hmw] using [subst_lt, subst_inst2]
  have hpj := isPermPair_at hperm hj
  have hm := matchWidths_at hmw hpj.andE₂.andE₁
  exact (congrInst2 wG hpj.andE₂.andE₂.andE₂.eqSymm (.eqRefl _)).eqTrans hm.eqSymm

/-- Packed parameters for `blockPermMat`. -/
def blockPermData (r xF xG zSI : PTm n) : PTm n := pairT r (pairT xF (pairT xG zSI))

ipra_subst blockPermData

/-- Column-to-row index bijection induced by a block permutation `σ⁻¹`. -/
def blockPermColMap (wF wG σInv : PTm 2) (r xF xG zSI col : PTm n) : PTm n :=
  let j := blockOf wG r xG col
  compSum wF (inst2 σInv j zSI) xF + monus col (compSum wG j xG)

@[simp] theorem subst_blockPermColMap {k : ℕ} (τ : Fin n → PTm k)
    (wF wG σInv : PTm 2) (r xF xG zSI col : PTm n) :
    Syn.subst τ (blockPermColMap wF wG σInv r xF xG zSI col) =
      blockPermColMap wF wG σInv (Syn.subst τ r) (Syn.subst τ xF) (Syn.subst τ xG)
        (Syn.subst τ zSI) (Syn.subst τ col) := by
  simp [blockPermColMap, subst_blockOf, subst_compSum_local, subst_inst2, PTm.subst_add, PTm.subst_monus]

private theorem congrBlockPermColMap {wF wG σInv : PTm 2}
    {r₁ r₂ xF₁ xF₂ xG₁ xG₂ zSI₁ zSI₂ c₁ c₂ : PTm n}
    (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hxF : Γ ⊢[PRAAx] xF₁ ≐ xF₂) (hxG : Γ ⊢[PRAAx] xG₁ ≐ xG₂)
    (hzSI : Γ ⊢[PRAAx] zSI₁ ≐ zSI₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] blockPermColMap wF wG σInv r₁ xF₁ xG₁ zSI₁ c₁ ≐
      blockPermColMap wF wG σInv r₂ xF₂ xG₂ zSI₂ c₂ := by
  ipra_rw [hr, hxF, hxG, hzSI, hc] using [subst_blockPermColMap]

/-- Entry body for `PackedRectangle.pack`: `var 0 = col`, `var 1 = row`, `var 2 = blockPermData`. -/
def blockPermBody (wF wG σInv : PTm 2) : PTm 3 :=
  let r := fstT (var 2)
  let xF := fstT (sndT (var 2))
  let xG := fstT (sndT (sndT (var 2)))
  let zSI := sndT (sndT (sndT (var 2)))
  eqb (var 1) (blockPermColMap wF wG σInv r xF xG zSI (var 0))

/-- Block-permutation matrix `W` sending column `c` (in `G`-block `j`) to row
`compSum wF (σ⁻¹ j) xF + (c ∸ compSum wG j xG)`. -/
def blockPermMat (wF wG σInv : PTm 2) (p N r xF xG zSI : PTm n) : PTm n :=
  pack (blockPermBody wF wG σInv) p N N (blockPermData r xF xG zSI)

@[simp] theorem subst_blockPermMat {k : ℕ} (τ : Fin n → PTm k)
    (wF wG σInv : PTm 2) (p N r xF xG zSI : PTm n) :
    Syn.subst τ (blockPermMat wF wG σInv p N r xF xG zSI) =
      blockPermMat wF wG σInv (Syn.subst τ p) (Syn.subst τ N) (Syn.subst τ r)
        (Syn.subst τ xF) (Syn.subst τ xG) (Syn.subst τ zSI) := by
  simp [blockPermMat, subst_pack, subst_blockPermData]

private theorem blockPermMat_entry (wF wG σInv : PTm 2) {p N r xF xG zSI row col : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (hrow : Γ ⊢[PRAAx] lt row N) (hcol : Γ ⊢[PRAAx] lt col N) :
    Γ ⊢[PRAAx] entry p N (blockPermMat wF wG σInv p N r xF xG zSI) row col ≐
      eqb row (blockPermColMap wF wG σInv r xF xG zSI col) := by
  have h1 := le_trans Common.one_le_two h2
  have hpk := pack_at (blockPermBody wF wG σInv) (blockPermData r xF xG zSI) h1 hrow hcol
  let d := blockPermData r xF xG zSI
  have hr : Γ ⊢[PRAAx] fstT d ≐ r := fst_pair r _
  have h1d : Γ ⊢[PRAAx] sndT d ≐ pairT xF (pairT xG zSI) := snd_pair r _
  have hxF : Γ ⊢[PRAAx] fstT (sndT d) ≐ xF := (fst_congr h1d).eqTrans (fst_pair _ _)
  have h2d : Γ ⊢[PRAAx] sndT (sndT d) ≐ pairT xG zSI := (snd_congr h1d).eqTrans (snd_pair _ _)
  have hxG : Γ ⊢[PRAAx] fstT (sndT (sndT d)) ≐ xG := (fst_congr h2d).eqTrans (fst_pair _ _)
  have hzSI : Γ ⊢[PRAAx] sndT (sndT (sndT d)) ≐ zSI := (snd_congr h2d).eqTrans (snd_pair _ _)
  have hinst : inst3 (blockPermBody wF wG σInv) col row d =
      eqb row (blockPermColMap wF wG σInv (fstT d) (fstT (sndT d)) (fstT (sndT (sndT d))) (sndT (sndT (sndT d))) col) := by
    change Syn.subst ![col, row, d] (blockPermBody wF wG σInv) = _
    simp only [blockPermBody, subst_eqb, subst_blockPermColMap, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have heq : Γ ⊢[PRAAx] inst3 (blockPermBody wF wG σInv) col row d ≐
      eqb row (blockPermColMap wF wG σInv r xF xG zSI col) := by
    rw [hinst]
    exact congrEqb (.eqRefl row) (congrBlockPermColMap hr hxF hxG hzSI (.eqRefl col))
  exact hpk.eqTrans ((congrAp2 remF heq (.eqRefl p)).eqTrans (rem_eq_of_lt_two h2 eqb_cases_eq))

/-- Explicit Bruhat double-coset representative `K₀ = P_F · W · L_G`. -/
def permWitness (F G σInv : PTm 2) (p N r zF zG zSI : PTm n) : PTm n :=
  let P_F := sndT (flagBasisIter F p N zF r)
  let P_G := sndT (flagBasisIter G p N zG r)
  let W := blockPermMat (flagStepWidth F) (flagStepWidth G) σInv p N r (flagData p N zF) (flagData p N zG) zSI
  mul p N N N (mul p N N N P_F W) (frameInverse p N N P_G)

@[simp] theorem subst_permWitness {k : ℕ} (τ : Fin n → PTm k)
    (F G σInv : PTm 2) (p N r zF zG zSI : PTm n) :
    Syn.subst τ (permWitness F G σInv p N r zF zG zSI) =
      permWitness F G σInv (Syn.subst τ p) (Syn.subst τ N) (Syn.subst τ r)
        (Syn.subst τ zF) (Syn.subst τ zG) (Syn.subst τ zSI) := by
  simp [permWitness, subst_mul, subst_sndT, subst_flagBasisIter, subst_blockPermMat,
    subst_flagData, subst_frameInverse]

private theorem blockPermColMap_spec {wF wG σ σInv : PTm 2} {N r xF xG zS zSI col : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hN_G : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS)
    (hcol : Γ ⊢[PRAAx] lt col N) :
    let row := blockPermColMap wF wG σInv r xF xG zSI col
    Γ ⊢[PRAAx]
      lt row N ⋏
      (blockOf wF r xF row ≐ inst2 σInv (blockOf wG r xG col) zSI) ⋏
      (blockPermColMap wG wF σ r xG xF zS row ≐ col) := by
  intro row
  let j := blockOf wG r xG col
  let i := inst2 σInv j zSI
  have hcol_G := lt_congr (.eqRefl col) hN_G.eqSymm hcol
  have hjb := blockOf_lt wG hcol_G
  have hj_lt : Γ ⊢[PRAAx] lt j r := hjb.andE₁
  have hlo_G : Γ ⊢[PRAAx] le (compSum wG j xG) col := hjb.andE₂.andE₁
  have hhi_G : Γ ⊢[PRAAx] lt col (compSum wG (succ j) xG) := hjb.andE₂.andE₂
  have hpj := isPermPair_at hperm hj_lt
  have hi_lt : Γ ⊢[PRAAx] lt i r := hpj.andE₂.andE₁
  have hσi : Γ ⊢[PRAAx] inst2 σ i zS ≐ j := hpj.andE₂.andE₂.andE₂
  have hw_eq : Γ ⊢[PRAAx] inst2 wG j xG ≐ inst2 wF i xF :=
    matchWidths_at (matchWidths_symm hperm hmw) hj_lt
  let off := monus col (compSum wG j xG)
  have hoff_lt_G : Γ ⊢[PRAAx] lt off (inst2 wG j xG) :=
    lt_monus_of_lt_add hlo_G (lt_congr (.eqRefl col) (compSum_succ_eq wG j xG) hhi_G)
  have hoff_lt_F : Γ ⊢[PRAAx] lt off (inst2 wF i xF) :=
    lt_congr (.eqRefl off) hw_eq hoff_lt_G
  have hlo_F : Γ ⊢[PRAAx] le (compSum wF i xF) row := le_add_right _ _
  have hhi_F : Γ ⊢[PRAAx] lt row (compSum wF (succ i) xF) :=
    lt_congr (.eqRefl row) (compSum_succ_eq wF i xF).eqSymm (add_lt_add_left_local hoff_lt_F)
  have hrow_lt : Γ ⊢[PRAAx] lt row N :=
    lt_of_lt_of_le hhi_F (le_congr (.eqRefl _) hN_F (compSum_mono_le_local wF hi_lt))
  have hblk_F : Γ ⊢[PRAAx] blockOf wF r xF row ≐ i :=
    blockOf_eq_of_interval wF hi_lt hlo_F hhi_F
  have hσ_blk : Γ ⊢[PRAAx] inst2 σ (blockOf wF r xF row) zS ≐ j :=
    (congrInst2 σ hblk_F (.eqRefl zS)).eqTrans hσi
  have hback : Γ ⊢[PRAAx] blockPermColMap wG wF σ r xG xF zS row ≐ col := by
    dsimp only [blockPermColMap]
    have ht1 : Γ ⊢[PRAAx] compSum wG (inst2 σ (blockOf wF r xF row) zS) xG ≐ compSum wG j xG :=
      congrCompSum hσ_blk (.eqRefl xG)
    have ht2 : Γ ⊢[PRAAx] monus row (compSum wF (blockOf wF r xF row) xF) ≐ off :=
      (congrMonus (.eqRefl row) (congrCompSum hblk_F (.eqRefl xF))).eqTrans (monus_add_self _ _)
    exact (congrAdd ht1 ht2).eqTrans (eq_add_of_le hlo_G).eqSymm
  exact .andI hrow_lt (.andI hblk_F hback)

/-- Helper: entry `c` of `W_inv · u` equals entry `row*(c)` of `u`. -/
private theorem entry_mul_blockPermInv_vec {wF wG σ σInv : PTm 2} {p N r xF xG zS zSI u c : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hN_G : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS)
    (_hu : Γ ⊢[PRAAx] lt u (size p N one)) (hc : Γ ⊢[PRAAx] lt c N) :
    let W_inv := blockPermMat wG wF σ p N r xG xF zS
    Γ ⊢[PRAAx] entry p N (mul p N N one W_inv u) c zero ≐
      entry p N u (blockPermColMap wF wG σInv r xF xG zSI c) zero := by
  intro W_inv
  have h1 := le_trans Common.one_le_two h2
  have hsp := blockPermColMap_spec hperm hN_F hN_G hmw hc
  have hrow_lt := hsp.andE₁
  have hback := hsp.andE₂.andE₂
  have hma := mul_at N W_inv u h1 hc Order.zero_lt_one
  have hmw_sym := matchWidths_symm hperm hmw
  have hsupp : Γ ⊢[PRAAx] dot p N N W_inv u c zero ≐
      entry p N W_inv c (blockPermColMap wF wG σInv r xF xG zSI c) *
      entry p N u (blockPermColMap wF wG σInv r xF xG zSI c) zero := by
    dsimp only [W_inv]
    unfold dot
    refine (sum_supported_at factor hrow_lt ?_).eqTrans (factor_at p N N _ u c zero _)
    ipra_enter [hk, hne] with [h2, hperm, hN_F, hN_G, hmw_sym, hc]
      using [subst_lt, Fm.subst_eq, subst_blockPermColMap, subst_blockPermMat, subst_inst2, subst_pairT,
        subst_isPermPair, subst_compSum_local, subst_matchWidths]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let xF1 := Syn.shift xF; let xG1 := Syn.shift xG; let zS1 := Syn.shift zS; let zSI1 := Syn.shift zSI
    let c1 := Syn.shift c; let k : PTm (n + 1) := var 0
    let Δk := neg (blockPermColMap wF wG σInv r1 xF1 xG1 zSI1 c1 ≐ k) :: lt k N1 :: List.map Fm.shift Γ
    have hsp_k := blockPermColMap_spec (Γ := Δk) (isPermPair_symm hperm) hN_G hN_F hmw_sym hk
    have hne_c : Δk ⊢[PRAAx] neg (c1 ≐ blockPermColMap wG wF σ r1 xG1 xF1 zS1 k) := by
      refine .impI ?_
      have heq1 : (c1 ≐ blockPermColMap wG wF σ r1 xG1 xF1 zS1 k) :: Δk ⊢[PRAAx]
          blockPermColMap wF wG σInv r1 xF1 xG1 zSI1 c1 ≐ k :=
        (congrBlockPermColMap (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqTrans hsp_k.wk.andE₂.andE₂
      exact hne.wk.impE heq1
    have hW_e : Δk ⊢[PRAAx] entry p1 N1 (blockPermMat wG wF σ p1 N1 r1 xG1 xF1 zS1) c1 k ≐ zero :=
      (blockPermMat_entry wG wF σ h2 hc hk).eqTrans (eqb_of_ne hne_c)
    exact (factor_at p1 N1 N1 (blockPermMat wG wF σ p1 N1 r1 xG1 xF1 zS1) (Syn.shift u) c1 zero k).eqTrans
      (mul_eq_zero_of_left hW_e)
  have hdiag : Γ ⊢[PRAAx] entry p N W_inv c (blockPermColMap wF wG σInv r xF xG zSI c) ≐ one :=
    (blockPermMat_entry wG wF σ h2 hc hrow_lt).eqTrans (eqb_of_eq hback.eqSymm)
  have hdot_eq : Γ ⊢[PRAAx] dot p N N W_inv u c zero ≐
      entry p N u (blockPermColMap wF wG σInv r xF xG zSI c) zero :=
    hsupp.eqTrans ((congrMul hdiag (.eqRefl _)).eqTrans (one_mul _))
  have hent_lt : Γ ⊢[PRAAx] lt (entry p N u (blockPermColMap wF wG σInv r xF xG zSI c) zero) p :=
    rem_lt _ _ h1
  have hrem_eq := rem_of_lt (Common.pos_of_one_le h1) hent_lt
  exact hma.eqTrans ((congrAp2 remF hdot_eq (.eqRefl p)).eqTrans hrem_eq)

/-- Helper: column `c` of `M · W` equals column `row*(c)` of `M`. -/
private theorem colVec_mul_blockPerm {wF wG σ σInv : PTm 2} {p N r xF xG zS zSI M c : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hN_G : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS)
    (hc : Γ ⊢[PRAAx] lt c N) :
    let W := blockPermMat wF wG σInv p N r xF xG zSI
    Γ ⊢[PRAAx] colVec p N (mul p N N N M W) c ≐
      colVec p N M (blockPermColMap wF wG σInv r xF xG zSI c) := by
  intro W
  have h1 := le_trans Common.one_le_two h2
  have hsp := blockPermColMap_spec hperm hN_F hN_G hmw hc
  have hrow_lt := hsp.andE₁
  refine ext h1 (colVec_lt p N _ c h1) (colVec_lt p N M _ h1) ?_
  unfold agree sameColumn
  dsimp only [W]
  ipra_enter [hj, hi] with [h2, h1, hc, hrow_lt]
    using [subst_entry, subst_colVec_local, subst_mul, subst_blockPermColMap, subst_blockPermMat]
  have hj0 := Order.eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_colVec_local, subst_mul, subst_blockPermColMap]
  let p1 := Syn.shift (Syn.shift p); let N1 := Syn.shift (Syn.shift N); let r1 := Syn.shift (Syn.shift r)
  let xF1 := Syn.shift (Syn.shift xF); let xG1 := Syn.shift (Syn.shift xG)
  let zSI1 := Syn.shift (Syn.shift zSI)
  let M1 := Syn.shift (Syn.shift M); let c1 := Syn.shift (Syn.shift c); let i1 : PTm (n + 2) := var 0
  let W1 := blockPermMat wF wG σInv p1 N1 r1 xF1 xG1 zSI1
  let rc1 := blockPermColMap wF wG σInv r1 xF1 xG1 zSI1 c1
  let Δi := lt i1 N1 :: lt (var 1) one :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hL := (entry_colVec_eq (Γ := Δi) h1 hi).eqTrans (mul_at (Γ := Δi) N1 M1 W1 h1 hi hc)
  have hR := entry_colVec_eq (Γ := Δi) (p := p1) (N := N1) (M := M1) (r := i1) (c := rc1) h1 hi
  have hsupp : Δi ⊢[PRAAx] dot p1 N1 N1 M1 W1 i1 c1 ≐ entry p1 N1 M1 i1 rc1 * entry p1 N1 W1 rc1 c1 := by
    dsimp only [W1]
    unfold dot
    refine (sum_supported_at factor hrow_lt ?_).eqTrans (factor_at p1 N1 N1 M1 _ i1 c1 rc1)
    ipra_enter [hk, hne] with [h2, hc]
      using [subst_lt, Fm.subst_eq, subst_blockPermColMap, subst_blockPermMat, subst_inst2]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
    let xF2 := Syn.shift xF1; let xG2 := Syn.shift xG1; let zSI2 := Syn.shift zSI1
    let M2 := Syn.shift M1; let c2 := Syn.shift c1; let i2 := Syn.shift i1; let k2 : PTm (n + 3) := var 0
    let W2 := blockPermMat wF wG σInv p2 N2 r2 xF2 xG2 zSI2
    have hW_e : _ ⊢[PRAAx] entry p2 N2 W2 k2 c2 ≐ zero :=
      (blockPermMat_entry wF wG σInv h2 hk hc).eqTrans (eqb_of_ne (Prf.impI (hne.wk.impE Prf.hyp0.eqSymm)))
    exact (factor_at p2 N2 N2 M2 W2 i2 c2 k2).eqTrans (mul_eq_zero_of_right hW_e)
  have hW_d : Δi ⊢[PRAAx] entry p1 N1 W1 rc1 c1 ≐ one :=
    (blockPermMat_entry wF wG σInv h2 hrow_lt hc).eqTrans (eqb_of_eq (.eqRefl rc1))
  have hdot : Δi ⊢[PRAAx] dot p1 N1 N1 M1 W1 i1 c1 ≐ entry p1 N1 M1 i1 rc1 :=
    hsupp.eqTrans ((congrMul (.eqRefl (entry p1 N1 M1 i1 rc1)) hW_d).eqTrans (Common.mul_one_right (entry p1 N1 M1 i1 rc1)))
  have hent_lt : Δi ⊢[PRAAx] lt (entry p1 N1 M1 i1 rc1) p1 := rem_lt _ _ h1
  have hrem_dot : Δi ⊢[PRAAx] rem (dot p1 N1 N1 M1 W1 i1 c1) p1 ≐ entry p1 N1 M1 i1 rc1 :=
    (congrAp2 remF hdot (.eqRefl p1)).eqTrans (rem_of_lt (Common.pos_of_one_le h1) hent_lt)
  exact hL.eqTrans (hrem_dot.eqTrans hR.eqSymm)

/-- 4. Exact invertibility specification for the block-permutation matrix `blockPermMat`:
`W` and `W_inv` lie in `GL_N(𝔽_p)` and are mutually inverse (`frameInverse W = W_inv`). -/
theorem blockPermMat_spec {wF wG σ σInv : PTm 2} {p N r xF xG zS zSI : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hN_G : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 wF (var 0) (Syn.shift xF) ≐ inst2 wG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift xG))) :
    let W := blockPermMat wF wG σInv p N r xF xG zSI
    let W_inv := blockPermMat wG wF σ p N r xG xF zS
    Γ ⊢[PRAAx]
      isGL p N W ⋏
      isGL p N W_inv ⋏
      (frameInverse p N N W ≐ W_inv) ⋏
      (mul p N N N W_inv W ≐ unit p N) ⋏
      (mul p N N N W W_inv ≐ unit p N) := by
  intro W W_inv
  have h1 := le_trans Common.one_le_two h2
  have hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS := hmatch_w
  have hmw_sym := matchWidths_symm hperm hmw
  have hW_lt : Γ ⊢[PRAAx] lt W (size p N N) := pack_lt _ N N _ h1
  have hWinv_lt : Γ ⊢[PRAAx] lt W_inv (size p N N) := pack_lt _ N N _ h1
  have hWinvW : Γ ⊢[PRAAx] mul p N N N W_inv W ≐ unit p N := by
    refine ext h1 (mul_lt N N N W_inv W h1) (unit_lt N h1) ?_
    unfold agree sameColumn
    dsimp only [W, W_inv]
    ipra_enter [hc, hr] with [h2, h1, hperm, hN_F, hN_G, hmw]
      using [subst_entry, subst_mul, subst_unit, subst_isPermPair, subst_compSum_local, subst_matchWidths, subst_blockPermMat]
    let p1 := Syn.shift (Syn.shift p); let N1 := Syn.shift (Syn.shift N); let r1 := Syn.shift (Syn.shift r)
    let xF1 := Syn.shift (Syn.shift xF); let xG1 := Syn.shift (Syn.shift xG)
    let zS1 := Syn.shift (Syn.shift zS); let zSI1 := Syn.shift (Syn.shift zSI)
    let c : PTm (n + 2) := var 1; let r0 : PTm (n + 2) := var 0
    let W1 := blockPermMat wF wG σInv p1 N1 r1 xF1 xG1 zSI1
    let Wi1 := blockPermMat wG wF σ p1 N1 r1 xG1 xF1 zS1
    let rc1 := blockPermColMap wF wG σInv r1 xF1 xG1 zSI1 c
    let Δcr := lt r0 N1 :: lt c N1 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hsp := blockPermColMap_spec (Γ := Δcr) hperm hN_F hN_G hmw hc
    have hrc_lt := hsp.andE₁
    have hback := hsp.andE₂.andE₂
    have hL := mul_at (Γ := Δcr) N1 Wi1 W1 h1 hr hc
    have hR := unit_at (Γ := Δcr) h2 hr hc
    have hsupp : Δcr ⊢[PRAAx] dot p1 N1 N1 Wi1 W1 r0 c ≐ entry p1 N1 Wi1 r0 rc1 * entry p1 N1 W1 rc1 c := by
      dsimp only [Wi1, W1]
      unfold dot
      refine (sum_supported_at factor hrc_lt ?_).eqTrans (factor_at p1 N1 N1 _ _ r0 c rc1)
      ipra_enter [hk, hne] with [h2, hc]
        using [subst_lt, Fm.subst_eq, subst_blockPermColMap, subst_blockPermMat, subst_inst2]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
      let xF2 := Syn.shift xF1; let xG2 := Syn.shift xG1; let zS2 := Syn.shift zS1; let zSI2 := Syn.shift zSI1
      let c2 := Syn.shift c; let r02 := Syn.shift r0; let k2 : PTm (n + 3) := var 0
      let W2 := blockPermMat wF wG σInv p2 N2 r2 xF2 xG2 zSI2
      let Wi2 := blockPermMat wG wF σ p2 N2 r2 xG2 xF2 zS2
      have hWe : _ ⊢[PRAAx] entry p2 N2 W2 k2 c2 ≐ zero :=
        (blockPermMat_entry wF wG σInv h2 hk hc).eqTrans (eqb_of_ne (Prf.impI (hne.wk.impE Prf.hyp0.eqSymm)))
      exact (factor_at p2 N2 N2 Wi2 W2 r02 c2 k2).eqTrans (mul_eq_zero_of_right hWe)
    have he1 := (blockPermMat_entry wG wF σ h2 hr hrc_lt).eqTrans (congrEqb (.eqRefl r0) hback)
    have he2 := (blockPermMat_entry wF wG σInv h2 hrc_lt hc).eqTrans (eqb_of_eq (.eqRefl _))
    have hdot : Δcr ⊢[PRAAx] dot p1 N1 N1 Wi1 W1 r0 c ≐ eqb r0 c :=
      hsupp.eqTrans ((congrMul he1 he2).eqTrans (Common.mul_one_right (eqb r0 c)))
    have hrem_dot : Δcr ⊢[PRAAx] rem (dot p1 N1 N1 Wi1 W1 r0 c) p1 ≐ eqb r0 c :=
      (congrAp2 remF hdot (.eqRefl p1)).eqTrans (rem_eq_of_lt_two h2 eqb_cases_eq)
    exact hL.eqTrans (hrem_dot.eqTrans ((eqb_symm_local r0 c).eqTrans hR.eqSymm))
  have hWWinv : Γ ⊢[PRAAx] mul p N N N W W_inv ≐ unit p N := by
    refine ext h1 (mul_lt N N N W W_inv h1) (unit_lt N h1) ?_
    unfold agree sameColumn
    dsimp only [W, W_inv]
    ipra_enter [hc, hr] with [h2, h1, hperm, hN_F, hN_G, hmw_sym]
      using [subst_entry, subst_mul, subst_unit, subst_isPermPair, subst_compSum_local, subst_matchWidths, subst_blockPermMat]
    let p1 := Syn.shift (Syn.shift p); let N1 := Syn.shift (Syn.shift N); let r1 := Syn.shift (Syn.shift r)
    let xF1 := Syn.shift (Syn.shift xF); let xG1 := Syn.shift (Syn.shift xG)
    let zS1 := Syn.shift (Syn.shift zS); let zSI1 := Syn.shift (Syn.shift zSI)
    let c : PTm (n + 2) := var 1; let r0 : PTm (n + 2) := var 0
    let W1 := blockPermMat wF wG σInv p1 N1 r1 xF1 xG1 zSI1
    let Wi1 := blockPermMat wG wF σ p1 N1 r1 xG1 xF1 zS1
    let rc1 := blockPermColMap wG wF σ r1 xG1 xF1 zS1 c
    let Δcr := lt r0 N1 :: lt c N1 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hsp := blockPermColMap_spec (Γ := Δcr) (isPermPair_symm hperm) hN_G hN_F hmw_sym hc
    have hrc_lt := hsp.andE₁
    have hback := hsp.andE₂.andE₂
    have hL := mul_at (Γ := Δcr) N1 W1 Wi1 h1 hr hc
    have hR := unit_at (Γ := Δcr) h2 hr hc
    have hsupp : Δcr ⊢[PRAAx] dot p1 N1 N1 W1 Wi1 r0 c ≐ entry p1 N1 W1 r0 rc1 * entry p1 N1 Wi1 rc1 c := by
      dsimp only [W1, Wi1]
      unfold dot
      refine (sum_supported_at factor hrc_lt ?_).eqTrans (factor_at p1 N1 N1 _ _ r0 c rc1)
      ipra_enter [hk, hne] with [h2, hc]
        using [subst_lt, Fm.subst_eq, subst_blockPermColMap, subst_blockPermMat, subst_inst2]
      let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
      let xF2 := Syn.shift xF1; let xG2 := Syn.shift xG1; let zS2 := Syn.shift zS1; let zSI2 := Syn.shift zSI1
      let c2 := Syn.shift c; let r02 := Syn.shift r0; let k2 : PTm (n + 3) := var 0
      let W2 := blockPermMat wF wG σInv p2 N2 r2 xF2 xG2 zSI2
      let Wi2 := blockPermMat wG wF σ p2 N2 r2 xG2 xF2 zS2
      have hWe : _ ⊢[PRAAx] entry p2 N2 Wi2 k2 c2 ≐ zero :=
        (blockPermMat_entry wG wF σ h2 hk hc).eqTrans (eqb_of_ne (Prf.impI (hne.wk.impE Prf.hyp0.eqSymm)))
      exact (factor_at p2 N2 N2 W2 Wi2 r02 c2 k2).eqTrans (mul_eq_zero_of_right hWe)
    have he1 := (blockPermMat_entry wF wG σInv h2 hr hrc_lt).eqTrans (congrEqb (.eqRefl r0) hback)
    have he2 := (blockPermMat_entry wG wF σ h2 hrc_lt hc).eqTrans (eqb_of_eq (.eqRefl _))
    have hdot : Δcr ⊢[PRAAx] dot p1 N1 N1 W1 Wi1 r0 c ≐ eqb r0 c :=
      hsupp.eqTrans ((congrMul he1 he2).eqTrans (Common.mul_one_right (eqb r0 c)))
    have hrem_dot : Δcr ⊢[PRAAx] rem (dot p1 N1 N1 W1 Wi1 r0 c) p1 ≐ eqb r0 c :=
      (congrAp2 remF hdot (.eqRefl p1)).eqTrans (rem_eq_of_lt_two h2 eqb_cases_eq)
    exact hL.eqTrans (hrem_dot.eqTrans ((eqb_symm_local r0 c).eqTrans hR.eqSymm))
  have hW_gl := isGL_of_left_inv hW_lt hWinv_lt hWinvW
  have hWinv_gl := isGL_of_left_inv hWinv_lt hW_lt hWWinv
  have hfinv := frameInverse_spec hW_gl.andE₂
  have hfinv_eq : Γ ⊢[PRAAx] frameInverse p N N W ≐ W_inv := by
    have ha := mat_mul_assoc N N N N (frameInverse p N N W) W W_inv h1
    have hb := (mul_eq p N N N hfinv.andE₂ (.eqRefl W_inv)).eqTrans (unit_mul h2 hWinv_lt)
    have hc := (mul_eq p N N N (.eqRefl (frameInverse p N N W)) hWWinv).eqTrans (mul_unit h2 hfinv.andE₁)
    exact hc.eqSymm.eqTrans (ha.eqSymm.eqTrans hb)
  exact .andI hW_gl (.andI hWinv_gl (.andI hfinv_eq (.andI hWinvW hWWinv)))

/-- Helper: multiplying a full matrix `P` by a vector `c < size p d one` equals
multiplying its `d`-column prefix `Ma = rem P (size p N d)` by `c`. -/
private theorem prefix_frame_mul_eq {p N d P Ma c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hdN : Γ ⊢[PRAAx] le d N)
    (hpref : Γ ⊢[PRAAx] rem P (size p N d) ≐ Ma)
    (hc : Γ ⊢[PRAAx] lt c (size p d one)) :
    Γ ⊢[PRAAx] mul p N N one P c ≐ mul p N d one Ma c := by
  refine ext h1 (mul_lt N N one P c h1) (mul_lt N d one Ma c h1) ?_
  unfold agree sameColumn
  ipra_enter [hj, hr] with [h1, hdN, hpref, hc]
    using [subst_entry, subst_mul, subst_size]
  have hj0 := Order.eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_mul]
  let p1 := Syn.shift (Syn.shift p); let N1 := Syn.shift (Syn.shift N)
  let d1 := Syn.shift (Syn.shift d); let P1 := Syn.shift (Syn.shift P)
  let Ma1 := Syn.shift (Syn.shift Ma); let c1 := Syn.shift (Syn.shift c); let r1 : PTm (n + 2) := var 0
  let Δr := lt r1 N1 :: lt (var 1) one :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hL := mul_at (Γ := Δr) N1 P1 c1 h1 hr Order.zero_lt_one
  have hR := mul_at (Γ := Δr) d1 Ma1 c1 h1 hr Order.zero_lt_one
  have hc_pw : Δr ⊢[PRAAx] lt c1 (pw p1 d1) :=
    lt_congr (.eqRefl c1) ((size_eq p1 d1 one).eqTrans (congrAp2 powF (one_mul d1) (.eqRefl p1))) hc
  have htail : Δr ⊢[PRAAx] ap2 (sumF (offB factor)) (monus N1 d1) (pairT d1 (pairT (pairT r1 zero) (args p1 N1 N1 P1 c1))) ≐ zero := by
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [_hl] with [h1, hc_pw] using [subst_lt, subst_pw_local]
    rw [inst2_offB]
    let Δhl := lt (var 0) (monus (Syn.shift N1) (Syn.shift d1)) :: List.map Fm.shift Δr
    have hidx_ge : Δhl ⊢[PRAAx] le (Syn.shift d1) (Syn.shift d1 + var 0) := le_add_right _ _
    have hdig0 := digit_eq_zero_of_lt_pw h1 hidx_ge hc_pw
    have hent0 : Δhl ⊢[PRAAx] entry (Syn.shift p1) (Syn.shift N1) (Syn.shift c1) (Syn.shift d1 + var 0) zero ≐ zero := by
      unfold entry
      ipra_rw [zero_mul, zero_add] using [subst_digit]
      exact hdig0
    refine (congrInst2 factor (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ?_
    exact (factor_at (Syn.shift p1) (Syn.shift N1) (Syn.shift N1) (Syn.shift P1) (Syn.shift c1)
      (Syn.shift r1) zero (Syn.shift d1 + var 0)).eqTrans (mul_eq_zero_of_right hent0)
  have hpref_sum : Δr ⊢[PRAAx]
      ap2 (sumF factor) d1 (pairT (pairT r1 zero) (args p1 N1 N1 P1 c1)) ≐
      ap2 (sumF factor) d1 (pairT (pairT r1 zero) (args p1 N1 d1 Ma1 c1)) := by
    refine sum_congr_bounded factor factor _ _ d1 ?_
    ipra_enter [hl] with [h1, hpref, hr] using [subst_lt, subst_size]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let d2 := Syn.shift d1
    let P2 := Syn.shift P1; let Ma2 := Syn.shift Ma1; let c2 := Syn.shift c1; let r2 := Syn.shift r1
    let l2 : PTm (n + 3) := var 0
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (d := d2) P2 (pw_one_le h1 N2) hl
    have hcol : _ ⊢[PRAAx] colVec p2 N2 P2 l2 ≐ colVec p2 N2 Ma2 l2 :=
      hdp.eqSymm.eqTrans (by unfold colVec; exact congrAp2 remF (congrAp2 quoF hpref (.eqRefl _)) (.eqRefl _))
    have hent_eq : _ ⊢[PRAAx] entry p2 N2 P2 r2 l2 ≐ entry p2 N2 Ma2 r2 l2 :=
      (entry_colVec_eq h1 hr).eqSymm.eqTrans ((entry_congr_mat hcol).eqTrans (entry_colVec_eq h1 hr))
    let Δl2 := lt l2 d2 :: List.map Fm.shift Δr
    have hent_c : Δl2 ⊢[PRAAx] entry p2 N2 c2 l2 zero ≐ entry p2 d2 c2 l2 zero := by
      unfold entry
      have hidx : Δl2 ⊢[PRAAx] zero * N2 + l2 ≐ zero * d2 + l2 :=
        (congrAdd (zero_mul N2) (.eqRefl l2)).eqTrans (congrAdd (zero_mul d2) (.eqRefl l2)).eqSymm
      ipra_rw [hidx] using [subst_digit]
    exact (factor_at p2 N2 N2 P2 c2 r2 zero l2).eqTrans
      ((congrMul hent_eq hent_c).eqTrans (factor_at p2 N2 d2 Ma2 c2 r2 zero l2).eqSymm)
  have hdot : Δr ⊢[PRAAx] dot p1 N1 N1 P1 c1 r1 zero ≐ dot p1 N1 d1 Ma1 c1 r1 zero := by
    unfold dot
    exact (sum_split_of_eq (Γ := Δr) factor (eq_add_of_le hdN)).eqTrans ((congrAdd hpref_sum htail).eqTrans (add_zero _))
  exact hL.eqTrans ((congrAp2 remF hdot (.eqRefl p1)).eqTrans hR.eqSymm)

/-- Helper: multiplying a full matrix `P` by a vector `u < size p N one` whose entries at `k ≥ d`
vanish equals multiplying its `d`-column prefix `Ma = rem P (size p N d)` by `rem u (size p d one)`. -/
private theorem full_mul_eq_prefix_mul {p N d P Ma u : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hdN : Γ ⊢[PRAAx] le d N)
    (hpref : Γ ⊢[PRAAx] rem P (size p N d) ≐ Ma)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift d) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift u) (var 0) zero ≐ zero)) :
    Γ ⊢[PRAAx] mul p N d one Ma (rem u (size p d one)) ≐ mul p N N one P u := by
  let c := rem u (size p d one)
  refine ext h1 (mul_lt N d one Ma c h1) (mul_lt N N one P u h1) ?_
  unfold agree sameColumn
  ipra_enter [hj, hr] with [h1, hdN, hpref, hall]
    using [subst_entry, subst_mul, subst_size]
  have hj0 := Order.eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_mul]
  let p1 := Syn.shift (Syn.shift p); let N1 := Syn.shift (Syn.shift N)
  let d1 := Syn.shift (Syn.shift d); let P1 := Syn.shift (Syn.shift P)
  let Ma1 := Syn.shift (Syn.shift Ma); let u1 := Syn.shift (Syn.shift u)
  let c1 := rem u1 (size p1 d1 one); let r1 : PTm (n + 2) := var 0
  let Δr := lt r1 N1 :: lt (var 1) one :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hL := mul_at (Γ := Δr) d1 Ma1 c1 h1 hr Order.zero_lt_one
  have hR := mul_at (Γ := Δr) N1 P1 u1 h1 hr Order.zero_lt_one
  have htail : Δr ⊢[PRAAx] ap2 (sumF (offB factor)) (monus N1 d1) (pairT d1 (pairT (pairT r1 zero) (args p1 N1 N1 P1 u1))) ≐ zero := by
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hl] with [hdN, hall] using [subst_lt, subst_le, subst_entry]
    rw [inst2_offB]
    have hidx_lt : _ ⊢[PRAAx] lt (Syn.shift d1 + var 0) (Syn.shift N1) :=
      lt_congr (.eqRefl _) (eq_add_of_le hdN).eqSymm (add_lt_add_left_local hl)
    have hq := Prf.allE (Syn.shift d1 + var 0) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, shift_eq_subst, subst_up_shift_raw, subst_inst_shift_raw] at hq
    have hu0 := (hq.impE hidx_lt).impE (le_add_right _ _)
    refine (congrInst2 factor (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ?_
    exact (factor_at (Syn.shift p1) (Syn.shift N1) (Syn.shift N1) (Syn.shift P1) (Syn.shift u1)
      (Syn.shift r1) zero (Syn.shift d1 + var 0)).eqTrans (mul_eq_zero_of_right hu0)
  have hpref_sum : Δr ⊢[PRAAx]
      ap2 (sumF factor) d1 (pairT (pairT r1 zero) (args p1 N1 d1 Ma1 c1)) ≐
      ap2 (sumF factor) d1 (pairT (pairT r1 zero) (args p1 N1 N1 P1 u1)) := by
    refine sum_congr_bounded factor factor _ _ d1 ?_
    ipra_enter [hl] with [h1, hpref, hr] using [subst_lt, subst_size]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let d2 := Syn.shift d1
    let P2 := Syn.shift P1; let Ma2 := Syn.shift Ma1; let u2 := Syn.shift u1
    let c2 := Syn.shift c1; let r2 := Syn.shift r1; let l2 : PTm (n + 3) := var 0
    let Δl2 := lt l2 d2 :: List.map Fm.shift Δr
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (d := d2) P2 (pw_one_le h1 N2) hl
    have hc_eq : Δl2 ⊢[PRAAx] rem u2 (size p2 d2 one) ≐ rem u2 (pw p2 d2) :=
      congrAp2 remF (.eqRefl u2) ((size_eq p2 d2 one).eqTrans (congrAp2 powF (one_mul d2) (.eqRefl p2)))
    have hdp_u := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (d := d2) u2 h1 hl
    have hent_u : Δl2 ⊢[PRAAx] entry p2 d2 c2 l2 zero ≐ entry p2 N2 u2 l2 zero := by
      unfold entry
      have h1u : Δl2 ⊢[PRAAx] digit p2 c2 (zero * d2 + l2) ≐ digit p2 c2 l2 := by
        ipra_rw [zero_mul, zero_add] using [subst_digit]
      have h2u : Δl2 ⊢[PRAAx] digit p2 u2 (zero * N2 + l2) ≐ digit p2 u2 l2 := by
        ipra_rw [zero_mul, zero_add] using [subst_digit]
      have hmid : Δl2 ⊢[PRAAx] digit p2 c2 l2 ≐ digit p2 (rem u2 (pw p2 d2)) l2 := by
        have hc2_eq : Δl2 ⊢[PRAAx] c2 ≐ rem u2 (pw p2 d2) := by
          simpa only [c2, c1, p2, d2, u2, p1, d1, u1, rem, shift_eq_subst, subst_ap2, subst_size, subst_one_local] using hc_eq
        ipra_rw [hc2_eq] using [subst_digit]
      exact h1u.eqTrans (hmid.eqTrans (hdp_u.eqTrans h2u.eqSymm))
    have hcol : Δl2 ⊢[PRAAx] colVec p2 N2 P2 l2 ≐ colVec p2 N2 Ma2 l2 :=
      hdp.eqSymm.eqTrans (congrAp2 remF (congrAp2 quoF hpref (.eqRefl _)) (.eqRefl _))
    have hent_P : Δl2 ⊢[PRAAx] entry p2 N2 Ma2 r2 l2 ≐ entry p2 N2 P2 r2 l2 :=
      (entry_colVec_eq h1 hr).eqSymm.eqTrans
        ((entry_congr_mat hcol.eqSymm).eqTrans (entry_colVec_eq h1 hr))
    exact (factor_at p2 N2 d2 Ma2 c2 r2 zero l2).eqTrans
      ((congrMul hent_P hent_u).eqTrans (factor_at p2 N2 N2 P2 u2 r2 zero l2).eqSymm)
  have hdot : Δr ⊢[PRAAx] dot p1 N1 d1 Ma1 c1 r1 zero ≐ dot p1 N1 N1 P1 u1 r1 zero := by
    unfold dot
    exact hpref_sum.eqTrans (((congrAdd (.eqRefl _) htail).eqTrans (add_zero _)).eqSymm.eqTrans
      (sum_split_of_eq (Γ := Δr) factor (eq_add_of_le hdN)).eqSymm)
  exact hL.eqTrans ((congrAp2 remF hdot (.eqRefl p1)).eqTrans hR.eqSymm)

/-- Helper: membership in `F_a` is equivalent to vanishing of coordinates `k ≥ compSum wF a xF`
in the `flagBasis` coordinate vector `L_F · v`. -/
private theorem flag_mem_iff_coord_zero {F : PTm 2} {p N r zF a v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (ha : Γ ⊢[PRAAx] le a r) (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    let P := sndT (flagBasisIter F p N zF r)
    let L := frameInverse p N N P
    let d := compSum (flagStepWidth F) a (flagData p N zF)
    let u := mul p N N one L v
    (Γ ⊢[PRAAx] neg (inst2 F v (pairT a zF) ≐ zero)) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift d) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift u) (var 0) zero ≐ zero)) := by
  intro P L d u
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hfbs := flagBasis_spec hp hF
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := hfbs.andE₂.andE₁
  have hPL : Γ ⊢[PRAAx] mul p N N N P L ≐ unit p N := basisChange_reverse h2 hbc
  have hspa := flagBasis_spec_at hp hF ha
  have hd_eq : Γ ⊢[PRAAx] fstT (flagBasisIter F p N zF a) ≐ d :=
    hspa.andE₁.eqTrans (compSum_flagStepWidth_eq_dim hp hF ha).eqSymm
  have hMa_lt : Γ ⊢[PRAAx] lt (sndT (flagBasisIter F p N zF a)) (size p N d) :=
    lt_congr (.eqRefl _) (by ipra_rw [hd_eq] using [subst_size]) hspa.andE₂.andE₁
  have hMa_ft : Γ ⊢[PRAAx] frameTest p N d (sndT (flagBasisIter F p N zF a)) ≐ one := by
    have hft := hspa.andE₂.andE₂.andE₁
    ipra_rw [hd_eq] at hft using [subst_frameTest]
    exact hft
  have hMa_sp : Γ ⊢[PRAAx] spansSubspace F p N d (sndT (flagBasisIter F p N zF a)) (pairT a zF) := by
    have hsp := hspa.andE₂.andE₂.andE₂.andE₂.andE₁
    ipra_rw [hd_eq] at hsp using [subst_spansSubspace]
    exact hsp
  have hpref : Γ ⊢[PRAAx] rem P (size p N d) ≐ sndT (flagBasisIter F p N zF a) := by
    have hpr := hspa.andE₂.andE₂.andE₂.andE₂.andE₂
    ipra_rw [hd_eq] at hpr using [subst_size]
    exact hpr
  have hdim_le := subspace_dim_le_of_subset hp (isFlag_subspace hF ha) (isFlag_subspace hF (le_refl r)) (isFlag_le hF ha (le_refl r))
  have hd_le_N : Γ ⊢[PRAAx] le d N :=
    le_congr hd_eq (isFlag_dim_top hp hF) (le_congr hspa.andE₁.eqSymm (.eqRefl _) hdim_le)
  constructor
  · intro hmem
    have hin := (spansSubspace_iff hMa_sp hv).mp hmem
    obtain ⟨c, hc_lt, hMc⟩ := (inFrameSpan_iff_coord h2 hMa_lt hMa_ft hv).mp hin
    have hPc := (prefix_frame_mul_eq h1 hd_le_N hpref hc_lt).eqTrans hMc
    have hc_lt_N : Γ ⊢[PRAAx] lt c (size p N one) :=
      lt_of_lt_of_le hc_lt (le_congr ((size_eq p d one).eqTrans (congrAp2 powF (one_mul d) (.eqRefl p))).eqSymm
        ((size_eq p N one).eqTrans (congrAp2 powF (one_mul N) (.eqRefl p))).eqSymm
        (pw_le_pw_exp h1 hd_le_N))
    have hu_eq_c : Γ ⊢[PRAAx] u ≐ c :=
      (mul_eq p N N one (.eqRefl L) hPc.eqSymm).eqTrans (mul_left_inv_vec h2 h1 hbc.andE₂.andE₂ hc_lt_N)
    have hc_pw : Γ ⊢[PRAAx] lt c (pw p d) :=
      lt_congr (.eqRefl c) ((size_eq p d one).eqTrans (congrAp2 powF (one_mul d) (.eqRefl p))) hc_lt
    ipra_enter [_hk, hdk] with [h1, hu_eq_c, hc_pw]
      using [subst_lt, subst_le, subst_entry, subst_pw_local]
    refine (entry_congr_mat hu_eq_c).eqTrans ?_
    unfold entry
    ipra_rw [zero_mul, zero_add] using [subst_digit]
    exact digit_eq_zero_of_lt_pw h1 hdk hc_pw
  · intro hall
    let c := rem u (size p d one)
    have hsz_pos : Γ ⊢[PRAAx] le one (size p d one) :=
      le_congr (.eqRefl one) ((size_eq p d one).eqTrans (congrAp2 powF (one_mul d) (.eqRefl p))).eqSymm
        (pw_one_le h1 d)
    have hc_lt : Γ ⊢[PRAAx] lt c (size p d one) := rem_lt u (size p d one) hsz_pos
    have hMc : Γ ⊢[PRAAx] mul p N d one (sndT (flagBasisIter F p N zF a)) c ≐ v :=
      (full_mul_eq_prefix_mul h1 hd_le_N hpref hall).eqTrans (mul_left_inv_vec h2 h1 hPL hv)
    exact (spansSubspace_iff hMa_sp hv).mpr ((inFrameSpan_iff_coord h2 hMa_lt hMa_ft hv).mpr ⟨c, hc_lt, hMc⟩)

/-- Boolean row-mask `R_{a,b}(k) = [blockOf wF r xF k < a] · [σ(blockOf wF r xF k) < b]`. -/
private def permMaskBody (wF σ : PTm 2) : PTm 2 :=
  let k := var 0
  let z := var 1
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let r := fstT (sndT z)
  let xF := fstT (sndT (sndT z))
  let zS := sndT (sndT (sndT z))
  let i := blockOf wF r xF k
  sg (monus a i) * sg (monus b (inst2 σ i zS))

private def permMaskData (a b r xF zS : PTm n) : PTm n :=
  pairT (pairT a b) (pairT r (pairT xF zS))

ipra_subst permMaskData

private theorem permMaskBody_at (wF σ : PTm 2) (a b r xF zS k : PTm n) :
    Γ ⊢[PRAAx] inst2 (permMaskBody wF σ) k (permMaskData a b r xF zS) ≐
      sg (monus a (blockOf wF r xF k)) * sg (monus b (inst2 σ (blockOf wF r xF k) zS)) := by
  let z := permMaskData a b r xF zS
  have hz1 : Γ ⊢[PRAAx] fstT z ≐ pairT a b := fst_pair _ _
  have hz2 : Γ ⊢[PRAAx] sndT z ≐ pairT r (pairT xF zS) := snd_pair _ _
  have ha : Γ ⊢[PRAAx] fstT (fstT z) ≐ a := (fst_congr hz1).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] sndT (fstT z) ≐ b := (snd_congr hz1).eqTrans (snd_pair _ _)
  have hr : Γ ⊢[PRAAx] fstT (sndT z) ≐ r := (fst_congr hz2).eqTrans (fst_pair _ _)
  have hz3 : Γ ⊢[PRAAx] sndT (sndT z) ≐ pairT xF zS := (snd_congr hz2).eqTrans (snd_pair _ _)
  have hxF : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ xF := (fst_congr hz3).eqTrans (fst_pair _ _)
  have hzS : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ zS := (snd_congr hz3).eqTrans (snd_pair _ _)
  have hi := congrBlockOf (w := wF) hr hxF (.eqRefl k)
  change Γ ⊢[PRAAx] Syn.subst ![k, z] (permMaskBody wF σ) ≐ _
  simp only [permMaskBody, PTm.subst_mul, PTm.subst_monus, subst_inst2,
    subst_blockOf, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrSg (congrMonus ha hi)) (congrSg (congrMonus hb (congrInst2 σ hi hzS)))

private theorem permMask_isBool (wF σ : PTm 2) (N a b r xF zS : PTm n) :
    Γ ⊢[PRAAx] isBoolRowMask (permMaskBody wF σ) N (permMaskData a b r xF zS) := by
  unfold isBoolRowMask
  ipra_enter [_hk] using [subst_lt, subst_inst2, subst_permMaskData]
  let Δ := lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ
  have hat := permMaskBody_at (Γ := Δ) wF σ (Syn.shift a) (Syn.shift b) (Syn.shift r) (Syn.shift xF) (Syn.shift zS) (var 0 : PTm (n + 1))
  refine .orE (ltB_cases (blockOf wF (Syn.shift r) (Syn.shift xF) (var 0)) (Syn.shift a)) ?_ ?_
  · exact .orI₁ (hat.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · refine .orE (ltB_cases (inst2 σ (blockOf wF (Syn.shift r) (Syn.shift xF) (var 0)) (Syn.shift zS)) (Syn.shift b)) ?_ ?_
    · exact .orI₁ (hat.wk.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0))
    · exact .orI₂ (hat.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)))

/-- Block sum body `i ↦ wF(i) · [i < a] · [σ(i) < b]`. -/
private def permBlockSumBody (wF σ : PTm 2) : PTm 2 :=
  let i := var 0
  let z := var 1
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let xF := fstT (sndT z)
  let zS := sndT (sndT z)
  inst2 wF i xF * sg (monus a i) * sg (monus b (inst2 σ i zS))

private def permBlockSumData (a b xF zS : PTm n) : PTm n :=
  pairT (pairT a b) (pairT xF zS)

ipra_subst permBlockSumData

private theorem permBlockSumBody_at (wF σ : PTm 2) (a b xF zS i : PTm n) :
    Γ ⊢[PRAAx] inst2 (permBlockSumBody wF σ) i (permBlockSumData a b xF zS) ≐
      inst2 wF i xF * sg (monus a i) * sg (monus b (inst2 σ i zS)) := by
  let z := permBlockSumData a b xF zS
  have hz1 : Γ ⊢[PRAAx] fstT z ≐ pairT a b := fst_pair _ _
  have hz2 : Γ ⊢[PRAAx] sndT z ≐ pairT xF zS := snd_pair _ _
  have ha : Γ ⊢[PRAAx] fstT (fstT z) ≐ a := (fst_congr hz1).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] sndT (fstT z) ≐ b := (snd_congr hz1).eqTrans (snd_pair _ _)
  have hxF : Γ ⊢[PRAAx] fstT (sndT z) ≐ xF := (fst_congr hz2).eqTrans (fst_pair _ _)
  have hzS : Γ ⊢[PRAAx] sndT (sndT z) ≐ zS := (snd_congr hz2).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![i, z] (permBlockSumBody wF σ) ≐ _
  simp only [permBlockSumBody, PTm.subst_mul, PTm.subst_monus, subst_inst2,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrMul (congrInst2 wF (.eqRefl i) hxF) (congrSg (congrMonus ha (.eqRefl i))))
    (congrSg (congrMonus hb (congrInst2 σ (.eqRefl i) hzS)))

private theorem permMask_sum_eq_blockSum (wF σ : PTm 2) {N r xF zS a b : PTm n}
    (hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N) :
    Γ ⊢[PRAAx] ap2 (sumF (permMaskBody wF σ)) N (permMaskData a b r xF zS) ≐
      ap2 (sumF (permBlockSumBody wF σ)) r (permBlockSumData a b xF zS) := by
  have hupto : ∀ (t : PTm n), Γ ⊢[PRAAx] le t r ⟶
      ap2 (sumF (permMaskBody wF σ)) (compSum wF t xF) (permMaskData a b r xF zS) ≐
      ap2 (sumF (permBlockSumBody wF σ)) t (permBlockSumData a b xF zS) := fun t => by
    ipra_induct t using [subst_le, subst_ap2, subst_compSum_local, subst_permMaskData, subst_permBlockSumData]
    · refine .impI ?_
      exact (congrAp2 (sumF _) (compSum_zero_eq wF xF) (.eqRefl _)).eqTrans
        ((sum_zero _ _).eqTrans (sum_zero _ _).eqSymm)
    · ipra_step [ih] using [subst_le, subst_ap2, subst_compSum_local, subst_permMaskData, subst_permBlockSumData]
      refine .impI ?_
      let t0 : PTm (n + 1) := var 0
      let r1 := Syn.shift r; let xF1 := Syn.shift xF; let zS1 := Syn.shift zS
      let a1 := Syn.shift a; let b1 := Syn.shift b
      let zM1 := permMaskData a1 b1 r1 xF1 zS1
      let Δt := le (succ t0) r1 ::
        (le t0 r1 ⟶ ap2 (sumF (permMaskBody wF σ)) (compSum wF t0 xF1) zM1 ≐
          ap2 (sumF (permBlockSumBody wF σ)) t0 (permBlockSumData a1 b1 xF1 zS1)) ::
        List.map Fm.shift Γ
      have ht_lt : Δt ⊢[PRAAx] lt t0 r1 := Prf.hyp0
      have hih := ih.wk.impE (le_of_lt ht_lt)
      have hspL := (congrAp2 (sumF (permMaskBody wF σ)) (compSum_succ_eq (Γ := Δt) wF t0 xF1) (.eqRefl zM1)).eqTrans
        (sum_split_of_eq (Γ := Δt) (permMaskBody wF σ) (x := zM1) (.eqRefl (compSum wF t0 xF1 + inst2 wF t0 xF1)))
      have hblk_const : Δt ⊢[PRAAx]
          ap2 (sumF (offB (permMaskBody wF σ))) (inst2 wF t0 xF1) (pairT (compSum wF t0 xF1) zM1) ≐
          inst2 (permBlockSumBody wF σ) t0 (permBlockSumData a1 b1 xF1 zS1) := by
        refine (sum_const_of (offB (permMaskBody wF σ)) (inst2 wF t0 xF1)
          (sg (monus a1 t0) * sg (monus b1 (inst2 σ t0 zS1))) _ ?_).eqTrans ?_
        · dsimp only [zM1]
          ipra_enter [hl] with [ht_lt] using [subst_lt, subst_inst2, subst_pairT, subst_permMaskData, subst_compSum_local]
          let Δl := lt (var 0) (inst2 wF (Syn.shift t0) (Syn.shift xF1)) :: List.map Fm.shift Δt
          have hk_lo : Δl ⊢[PRAAx] le (compSum wF (Syn.shift t0) (Syn.shift xF1))
              (compSum wF (Syn.shift t0) (Syn.shift xF1) + var 0) :=
            le_add_right _ _
          have hk_hi := lt_congr (.eqRefl _) (compSum_succ_eq wF _ _).eqSymm (add_lt_add_left_local hl)
          have hbo := blockOf_eq_of_interval wF ht_lt hk_lo hk_hi
          rw [inst2_offB]
          refine (congrInst2 (permMaskBody wF σ) (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ?_
          change Δl ⊢[PRAAx] inst2 (permMaskBody wF σ) (compSum wF (Syn.shift t0) (Syn.shift xF1) + var 0)
            (permMaskData (Syn.shift a1) (Syn.shift b1) (Syn.shift r1) (Syn.shift xF1) (Syn.shift zS1)) ≐
            sg (monus (Syn.shift a1) (Syn.shift t0)) *
              sg (monus (Syn.shift b1) (inst2 σ (Syn.shift t0) (Syn.shift zS1)))
          exact (permMaskBody_at wF σ (Syn.shift a1) (Syn.shift b1) (Syn.shift r1) (Syn.shift xF1) (Syn.shift zS1)
            (compSum wF (Syn.shift t0) (Syn.shift xF1) + var 0)).eqTrans
            (congrMul (congrSg (congrMonus (.eqRefl _) hbo))
              (congrSg (congrMonus (.eqRefl _) (congrInst2 σ hbo (.eqRefl _)))))
        · exact (mul_assoc _ _ _).eqSymm.eqTrans (permBlockSumBody_at wF σ a1 b1 xF1 zS1 t0).eqSymm
      have hspR := sum_succ (Γ := Δt) (permBlockSumBody wF σ) t0 (permBlockSumData a1 b1 xF1 zS1)
      exact hspL.eqTrans ((congrAdd hih hblk_const).eqTrans hspR.eqSymm)
  exact (congrAp2 (sumF _) hN_F.eqSymm (.eqRefl _)).eqTrans ((hupto r).impE (le_refl r))

private theorem permBlockSum_diff_eq (wF σ : PTm 2) {r xF zS i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) :
    let S := fun a b => ap2 (sumF (permBlockSumBody wF σ)) r (permBlockSumData a b xF zS)
    Γ ⊢[PRAAx] monus (S (succ i) (succ j) + S i j) (S i (succ j) + S (succ i) j) ≐
      inst2 wF i xF * eqb j (inst2 σ i zS) := by
  intro S
  have hrow : ∀ (a b : PTm n), (Γ ⊢[PRAAx] lt a r) →
      (Γ ⊢[PRAAx] S (succ a) b ≐ S a b + inst2 wF a xF * sg (monus b (inst2 σ a zS))) := by
    intro a b ha
    have hsplit : ∀ (aa : PTm n), (Γ ⊢[PRAAx] le aa r) →
        (Γ ⊢[PRAAx] ap2 (sumF (permBlockSumBody wF σ)) r (permBlockSumData aa b xF zS) ≐
          ap2 (sumF (permBlockSumBody wF σ)) aa (permBlockSumData aa b xF zS)) := by
      intro aa haa
      refine (sum_split_of_eq (permBlockSumBody wF σ) (x := permBlockSumData aa b xF zS) (eq_add_of_le haa)).eqTrans ?_
      have htail : Γ ⊢[PRAAx] ap2 (sumF (offB (permBlockSumBody wF σ))) (monus r aa)
          (pairT aa (permBlockSumData aa b xF zS)) ≐ zero := by
        refine sum_zero_of_bounded _ _ _ ?_
        ipra_enter [_hl] using [subst_pairT, subst_permBlockSumData]
        rw [inst2_offB]
        refine (congrInst2 (permBlockSumBody wF σ) (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ?_
        exact (permBlockSumBody_at _ _ _ _ _ _ _).eqTrans
          (mul_eq_zero_of_left (mul_eq_zero_of_right (ltB_at_le (le_add_right _ _))))
      exact (congrAdd (.eqRefl _) htail).eqTrans (add_zero _)
    have heq_pref : ∀ (aa b₀ : PTm n),
        (Γ ⊢[PRAAx] ap2 (sumF (permBlockSumBody wF σ)) aa (permBlockSumData (succ aa) b₀ xF zS) ≐
          ap2 (sumF (permBlockSumBody wF σ)) aa (permBlockSumData aa b₀ xF zS)) := by
      intro aa b₀
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [hl] using [subst_lt, subst_permBlockSumData]
      exact (permBlockSumBody_at _ _ _ _ _ _ _).eqTrans
        ((congrMul (congrMul (.eqRefl _) ((ltB_at_lt (lt_of_lt_of_le hl (le_succ_self _))).eqTrans (ltB_at_lt hl).eqSymm)) (.eqRefl _)).eqTrans
          (permBlockSumBody_at _ _ _ _ _ _ _).eqSymm)
    have hL := (hsplit (succ a) ha).eqTrans (sum_succ (permBlockSumBody wF σ) a (permBlockSumData (succ a) b xF zS))
    have hterm : Γ ⊢[PRAAx] inst2 (permBlockSumBody wF σ) a (permBlockSumData (succ a) b xF zS) ≐
        inst2 wF a xF * sg (monus b (inst2 σ a zS)) :=
      (permBlockSumBody_at _ _ _ _ _ _ _).eqTrans
        (congrMul ((congrMul (.eqRefl _) (ltB_at_lt (le_refl (succ a)))).eqTrans (Common.mul_one_right _)) (.eqRefl _))
    exact hL.eqTrans (congrAdd ((heq_pref a b).eqTrans (hsplit a (le_of_lt ha)).eqSymm) hterm)
  have h1 := hrow i (succ j) hi
  have h2 := hrow i j hi
  have hnum : Γ ⊢[PRAAx] S (succ i) (succ j) + S i j ≐
      (S i (succ j) + S i j) + inst2 wF i xF * sg (monus (succ j) (inst2 σ i zS)) :=
    (congrAdd h1 (.eqRefl (S i j))).eqTrans (by ipra_ring)
  have hden : Γ ⊢[PRAAx] S i (succ j) + S (succ i) j ≐
      (S i (succ j) + S i j) + inst2 wF i xF * sg (monus j (inst2 σ i zS)) :=
    (congrAdd (.eqRefl (S i (succ j))) h2).eqTrans (by ipra_ring)
  have hdiff : Γ ⊢[PRAAx] monus (inst2 wF i xF * sg (monus (succ j) (inst2 σ i zS)))
      (inst2 wF i xF * sg (monus j (inst2 σ i zS))) ≐ inst2 wF i xF * eqb j (inst2 σ i zS) := by
    have hle : Γ ⊢[PRAAx] le (sg (monus j (inst2 σ i zS))) (sg (monus (succ j) (inst2 σ i zS))) := by
      ipra_cases (lt_or_le (inst2 σ i zS) j) as [hlt, hge]
      · exact le_congr (ltB_at_lt hlt).eqSymm (ltB_at_lt (lt_of_lt_of_le hlt (le_succ_self j))).eqSymm (le_refl one)
      · exact le_congr (ltB_at_le hge).eqSymm (.eqRefl _) (zero_le _)
    have hmul_eq : Γ ⊢[PRAAx] inst2 wF i xF * sg (monus (succ j) (inst2 σ i zS)) ≐
        inst2 wF i xF * sg (monus j (inst2 σ i zS)) + inst2 wF i xF * monus (sg (monus (succ j) (inst2 σ i zS))) (sg (monus j (inst2 σ i zS))) :=
      (congrMul (.eqRefl _) (eq_add_of_le hle)).eqTrans (mul_add _ _ _)
    exact (congrMonus hmul_eq (.eqRefl _)).eqTrans
      ((monus_add_self _ _).eqTrans (congrMul (.eqRefl _) (ltB_diff_eqb _ j)))
  have hcancel : ∀ (X A B : PTm n), Γ ⊢[PRAAx] monus (X + A) (X + B) ≐ monus A B := by
    intro X A B
    ipra_cases (lt_or_le B A) as [hBA_lt, hAB]
    · have hBA := le_of_lt hBA_lt
      have h1 := (congrMonus (congrAdd (.eqRefl X) (eq_add_of_le hBA)) (.eqRefl _)).eqTrans
        ((congrMonus (by ipra_ring : _ ⊢[PRAAx] X + (B + monus A B) ≐ (X + B) + monus A B) (.eqRefl _)).eqTrans
          (monus_add_self (X + B) (monus A B)))
      exact h1
    · exact (monus_eq_zero_of_le_local (add_le_add_left X hAB)).eqTrans (monus_eq_zero_of_le_local hAB).eqSymm
  exact (congrMonus hnum hden).eqTrans ((hcancel _ _ _).eqTrans hdiff)

/-- Helper: `L_G · K₀⁻¹ · v = W_inv · (L_F · v)` for `K₀ = permWitness`. -/
private theorem lg_k0inv_vec {F G σ σInv : PTm 2} {p N r zF zG zS zSI v : PTm n}
    (h2 : Γ ⊢[PRAAx] le two p) (h1 : Γ ⊢[PRAAx] le one p)
    (hbcG : Γ ⊢[PRAAx] basisChange p N (sndT (flagBasisIter G p N zG r)) (frameInverse p N N (sndT (flagBasisIter G p N zG r))))
    (hKi : Γ ⊢[PRAAx] frameInverse p N N (permWitness F G σInv p N r zF zG zSI) ≐
      mul p N N N (mul p N N N (sndT (flagBasisIter G p N zG r))
        (blockPermMat (flagStepWidth G) (flagStepWidth F) σ p N r (flagData p N zG) (flagData p N zF) zS))
        (frameInverse p N N (sndT (flagBasisIter F p N zF r)))) :
    Γ ⊢[PRAAx]
      mul p N N one (frameInverse p N N (sndT (flagBasisIter G p N zG r)))
        (mul p N N one (frameInverse p N N (permWitness F G σInv p N r zF zG zSI)) v) ≐
      mul p N N one (blockPermMat (flagStepWidth G) (flagStepWidth F) σ p N r (flagData p N zG) (flagData p N zF) zS)
        (mul p N N one (frameInverse p N N (sndT (flagBasisIter F p N zF r))) v) := by
  let PG := sndT (flagBasisIter G p N zG r); let LG := frameInverse p N N PG
  let PF := sndT (flagBasisIter F p N zF r); let LF := frameInverse p N N PF
  let Wi := blockPermMat (flagStepWidth G) (flagStepWidth F) σ p N r (flagData p N zG) (flagData p N zF) zS
  have t1 := mul_eq p N N one (.eqRefl LG) (mul_eq p N N one hKi (.eqRefl v))
  have t2 := mul_eq p N N one (.eqRefl LG) (mat_mul_assoc N N N one (mul p N N N PG Wi) LF v h1)
  have t3 := mul_eq p N N one (.eqRefl LG) (mat_mul_assoc N N N one PG Wi (mul p N N one LF v) h1)
  have t4 := mul_left_inv_vec h2 h1 hbcG.andE₂.andE₂ (mul_lt N N one Wi (mul p N N one LF v) h1)
  exact t1.eqTrans (t2.eqTrans (t3.eqTrans t4))

/-- 5. `permWitness` lies in `GL_N(𝔽_p)` and induces the exact Kronecker-delta cell table
`cellDim(F_i, (K₀ · G)_j) = w_{F,i} · [j = σ(i)]` for all `i, j < r`. -/
theorem permWitness_isGL_and_dimTable {F G σ σInv : PTm 2} {p N r zF zG zS zSI : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS)))) :
    let K₀ := permWitness F G σInv p N r zF zG zSI
    let A_tbl := cellDimBody (twoFlagDimTable F (transFlag G))
    let zA₀ := twoFlagData p N zF (transFlagData p N K₀ zG)
    Γ ⊢[PRAAx]
      isGL p N K₀ ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
          cellVal A_tbl (var 1) (var 0) (Syn.shift (Syn.shift zA₀)) ≐
            flagStepWidthVal F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift zF)) (var 1) *
              eqb (var 0) (inst2 σ (var 1) (Syn.shift (Syn.shift zS))))) := by
  intro K₀ A_tbl zA₀
  have h2 := hp.andE₁
  let wF := flagStepWidth F; let wG := flagStepWidth G
  let xF := flagData p N zF; let xG := flagData p N zG
  let P_F := sndT (flagBasisIter F p N zF r); let P_G := sndT (flagBasisIter G p N zG r)
  let L_G := frameInverse p N N P_G
  let W := blockPermMat wF wG σInv p N r xF xG zSI
  have hN_F : Γ ⊢[PRAAx] compSum wF r xF ≐ N :=
    (compSum_flagStepWidth_eq_dim hp hF (le_refl r)).eqTrans (isFlag_dim_top hp hF)
  have hN_G : Γ ⊢[PRAAx] compSum wG r xG ≐ N :=
    (compSum_flagStepWidth_eq_dim hp hG (le_refl r)).eqTrans (isFlag_dim_top hp hG)
  have hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS := by
    unfold matchWidths
    dsimp only [wF, wG, xF, xG]
    ipra_enter [hi] with [hmatch_w] using [subst_lt, subst_inst2, subst_flagData]
    have hq := Prf.allE (var 0) hmatch_w
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_flagStepWidthVal, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    simpa only [flagStepWidthVal] using hq.impE hi
  have hWsp := blockPermMat_spec h2 hperm hN_F hN_G hmw
  have hbcF := (flagBasis_spec hp hF).andE₂.andE₁
  have hbcG := (flagBasis_spec hp hG).andE₂.andE₁
  have hPF_gl := isGL_of_left_inv hbcF.andE₁ hbcF.andE₂.andE₁ hbcF.andE₂.andE₂
  have hPG_gl := isGL_of_left_inv hbcG.andE₁ hbcG.andE₂.andE₁ hbcG.andE₂.andE₂
  have hLG_gl := frameInverse_isGL h2 hPG_gl
  have hK₀_gl : Γ ⊢[PRAAx] isGL p N K₀ := isGL_mul h2 (isGL_mul h2 hPF_gl hWsp.andE₁) hLG_gl
  have hdim_eq : ∀ {m : ℕ} {Δ : List (Fm PTm m)}
      (p' N' r' zF' zG' zS' zSI' a b : PTm m),
      (Δ ⊢[PRAAx] prime p') → (Δ ⊢[PRAAx] isFlag F p' N' r' zF') → (Δ ⊢[PRAAx] isFlag G p' N' r' zG') →
      (Δ ⊢[PRAAx] isPermPair σ σInv r' zS' zSI') →
      (Δ ⊢[PRAAx] matchWidths wF wG σ r' (flagData p' N' zF') (flagData p' N' zG') zS') →
      (Δ ⊢[PRAAx] le a r') → (Δ ⊢[PRAAx] le b r') →
      let K₀' := permWitness F G σInv p' N' r' zF' zG' zSI'
      Δ ⊢[PRAAx] cellVal (twoFlagDimTable F (transFlag G)) a b (twoFlagData p' N' zF' (transFlagData p' N' K₀' zG')) ≐
        ap2 (sumF (permBlockSumBody wF σ)) r' (permBlockSumData a b (flagData p' N' zF') zS') := by
    intro m Δ p' N' r' zF' zG' zS' zSI' a b hp' hF' hG' hperm' hmw' ha hb K₀'
    have h2' := hp'.andE₁
    have h1' := le_trans Common.one_le_two h2'
    let xF' := flagData p' N' zF'; let xG' := flagData p' N' zG'
    let P_F' := sndT (flagBasisIter F p' N' zF' r'); let L_F' := frameInverse p' N' N' P_F'
    let P_G' := sndT (flagBasisIter G p' N' zG' r'); let L_G' := frameInverse p' N' N' P_G'
    let W_inv' := blockPermMat wG wF σ p' N' r' xG' xF' zS'
    have hNF' : Δ ⊢[PRAAx] compSum wF r' xF' ≐ N' :=
      (compSum_flagStepWidth_eq_dim hp' hF' (le_refl r')).eqTrans (isFlag_dim_top hp' hF')
    have hNG' : Δ ⊢[PRAAx] compSum wG r' xG' ≐ N' :=
      (compSum_flagStepWidth_eq_dim hp' hG' (le_refl r')).eqTrans (isFlag_dim_top hp' hG')
    have hWsp' := blockPermMat_spec h2' hperm' hNF' hNG' hmw'
    have hbcF' := (flagBasis_spec hp' hF').andE₂.andE₁
    have hbcG' := (flagBasis_spec hp' hG').andE₂.andE₁
    have hPF_gl' := isGL_of_left_inv hbcF'.andE₁ hbcF'.andE₂.andE₁ hbcF'.andE₂.andE₂
    have hPG_gl' := isGL_of_left_inv hbcG'.andE₁ hbcG'.andE₂.andE₁ hbcG'.andE₂.andE₂
    have hLG_gl' := frameInverse_isGL h2' hPG_gl'
    have hK₀_gl' := isGL_mul h2' (isGL_mul h2' hPF_gl' hWsp'.andE₁) hLG_gl'
    have hK₀_inv' : Δ ⊢[PRAAx] frameInverse p' N' N' K₀' ≐ mul p' N' N' N' (mul p' N' N' N' P_G' W_inv') L_F' :=
      (frameInverse_mul h2' (isGL_mul h2' hPF_gl' hWsp'.andE₁) hLG_gl').eqTrans
        ((mul_eq p' N' N' N' (frameInverse_invol h2' hPG_gl')
          ((frameInverse_mul h2' hPF_gl' hWsp'.andE₁).eqTrans (mul_eq p' N' N' N' hWsp'.andE₂.andE₂.andE₁ (.eqRefl L_F')))).eqTrans
          (mat_mul_assoc N' N' N' N' P_G' W_inv' L_F' h1').eqSymm)
    have hK₀G' := transFlag_isFlag hp' hG' hK₀_gl'
    have hI' := interInd_isSubspace (isFlag_subspace hF' ha) (isFlag_subspace hK₀G' hb)
    have hbI := subspaceBasis_spec hp' hI'
    let zI := pairT (pairT a zF') (pairT b (transFlagData p' N' K₀' zG'))
    let zM := permMaskData a b r' xF' zS'
    have hcard_I := subspace_card_eq_pw h2' hbI.andE₂.andE₁ hbI.andE₂.andE₂.andE₁ hbI.andE₂.andE₂.andE₂.andE₂
    have hcard_M := rowMaskVec_card (permMaskBody wF σ) h2' (permMask_isBool wF σ N' a b r' xF' zS')
    have hmem_iff : ∀ {m' : ℕ} {Δ' : List (Fm PTm m')} {v : PTm m'}
        {p'' N'' r'' zF'' zG'' zS'' zSI'' a'' b'' : PTm m'},
        (Δ' ⊢[PRAAx] prime p'') → (Δ' ⊢[PRAAx] isFlag F p'' N'' r'' zF'') → (Δ' ⊢[PRAAx] isFlag G p'' N'' r'' zG'') →
        (Δ' ⊢[PRAAx] isPermPair σ σInv r'' zS'' zSI'') →
        (Δ' ⊢[PRAAx] matchWidths wF wG σ r'' (flagData p'' N'' zF'') (flagData p'' N'' zG'') zS'') →
        (Δ' ⊢[PRAAx] le a'' r'') → (Δ' ⊢[PRAAx] le b'' r'') →
        (Δ' ⊢[PRAAx] frameInverse p'' N'' N'' (permWitness F G σInv p'' N'' r'' zF'' zG'' zSI'') ≐
          mul p'' N'' N'' N'' (mul p'' N'' N'' N'' (sndT (flagBasisIter G p'' N'' zG'' r''))
            (blockPermMat wG wF σ p'' N'' r'' (flagData p'' N'' zG'') (flagData p'' N'' zF'') zS''))
            (frameInverse p'' N'' N'' (sndT (flagBasisIter F p'' N'' zF'' r'')))) →
        (Δ' ⊢[PRAAx] lt v (size p'' N'' one)) →
        let K₀'' := permWitness F G σInv p'' N'' r'' zF'' zG'' zSI''
        let LF'' := frameInverse p'' N'' N'' (sndT (flagBasisIter F p'' N'' zF'' r''))
        (Δ' ⊢[PRAAx] neg (inst2 (interInd F (transFlag G)) v (pairT (pairT a'' zF'') (pairT b'' (transFlagData p'' N'' K₀'' zG''))) ≐ zero)) ↔
        (Δ' ⊢[PRAAx] neg (inst2 (rowMaskVecInd (permMaskBody wF σ)) (mul p'' N'' N'' one LF'' v)
          (rowMaskVecData p'' N'' (permMaskData a'' b'' r'' (flagData p'' N'' zF'') zS'')) ≐ zero)) := by
      intro m' Δ' v p'' N'' r'' zF'' zG'' zS'' zSI'' a'' b'' hp'' hF'' hG'' hperm'' hmw'' ha'' hb'' hKi'' hv'' K₀'' LF''
      have h2'' := hp''.andE₁
      have h1'' := le_trans Common.one_le_two h2''
      have hNF'' : Δ' ⊢[PRAAx] compSum wF r'' (flagData p'' N'' zF'') ≐ N'' :=
        (compSum_flagStepWidth_eq_dim hp'' hF'' (le_refl r'')).eqTrans (isFlag_dim_top hp'' hF'')
      have hNG'' : Δ' ⊢[PRAAx] compSum wG r'' (flagData p'' N'' zG'') ≐ N'' :=
        (compSum_flagStepWidth_eq_dim hp'' hG'' (le_refl r'')).eqTrans (isFlag_dim_top hp'' hG'')
      have hbcG'' := (flagBasis_spec hp'' hG'').andE₂.andE₁
      have hvec := lg_k0inv_vec h2'' h1'' hbcG'' hKi'' (v := v)
      have hF_iff := flag_mem_iff_coord_zero hp'' hF'' ha'' hv''
      have hG_iff := (transFlag_mem_iff (Γ := Δ') (F := G) (p := p'') (N := N'') (H := K₀'') (z := zG'') (k := b'') (v := v)).trans
        (flag_mem_iff_coord_zero hp'' hG'' hb'' (mul_lt N'' N'' one _ v h1''))
      have hrm_iff := rowMaskVecInd_eq_one_iff (Γ := Δ') (permMaskBody wF σ) p'' N''
        (permMaskData a'' b'' r'' (flagData p'' N'' zF'') zS'') (mul p'' N'' N'' one LF'' v)
      have hrm_ne : (Δ' ⊢[PRAAx] neg (inst2 (rowMaskVecInd (permMaskBody wF σ)) (mul p'' N'' N'' one LF'' v)
          (rowMaskVecData p'' N'' (permMaskData a'' b'' r'' (flagData p'' N'' zF'') zS'')) ≐ zero)) ↔
          (Δ' ⊢[PRAAx] inst2 (rowMaskVecInd (permMaskBody wF σ)) (mul p'' N'' N'' one LF'' v)
          (rowMaskVecData p'' N'' (permMaskData a'' b'' r'' (flagData p'' N'' zF'') zS'')) ≐ one) := by
        constructor
        · intro hne
          exact .orE (LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular.rowMaskVecInd_cases _ _ _ _ _)
            (.botE _ (hne.wk.impE Prf.hyp0)) Prf.hyp0
        · intro h1e; exact .impI (one_ne_zero _ (h1e.wk.eqSymm.eqTrans Prf.hyp0))
      rw [interInd_ne_zero_iff F (transFlag G) _ _ _, hrm_ne, hrm_iff]
      have hmw_s := matchWidths_symm hperm'' hmw''
      constructor
      · intro hfg
        have hFc := hF_iff.mp hfg.andE₁
        have hGc := hG_iff.mp hfg.andE₂
        dsimp only [LF'', K₀''] at hFc hGc hvec ⊢
        ipra_enter [hk, hmz] with [h2'', h1'', hperm'', hNF'', hNG'', hmw'', hmw_s, hv'', hFc, hGc, hvec]
          using [subst_lt, subst_le, subst_inst2, subst_entry, subst_mul, subst_permMaskData,
            subst_isPermPair, subst_compSum_local, subst_flagData, subst_matchWidths, subst_permWitness]
        let p3 := Syn.shift p''; let N3 := Syn.shift N''; let r3 := Syn.shift r''
        let zF3 := Syn.shift zF''; let zG3 := Syn.shift zG''
        let zS3 := Syn.shift zS''; let a3 := Syn.shift a''; let b3 := Syn.shift b''
        let k3 : PTm (m' + 1) := var 0
        have hprod0 := (permMaskBody_at wF σ a3 b3 r3 (flagData p3 N3 zF3) zS3 k3).eqSymm.eqTrans hmz
        have hbo := blockOf_lt wF (lt_congr (.eqRefl _) hNF''.eqSymm hk)
        ipra_cases (lt_or_le (blockOf wF r3 (flagData p3 N3 zF3) k3) a3) as [hila, hge_a]
          with [h2'', h1'', hperm'', hNF'', hNG'', hmw'', hmw_s, hv'', hFc, hGc, hvec, hprod0, hbo]
        · have hl1 := ltB_at_lt hila
          have hσ0 : _ ⊢[PRAAx] sg (monus b3 (inst2 σ (blockOf wF r3 (flagData p3 N3 zF3) k3) zS3)) ≐ zero :=
            (one_mul _).eqSymm.eqTrans ((congrMul hl1 (.eqRefl _)).eqSymm.eqTrans hprod0)
          have hge_b := Prf.orE (lt_or_le (inst2 σ (blockOf wF r3 (flagData p3 N3 zF3) k3) zS3) b3)
            (eq_one_zero_bot _ (ltB_at_lt Prf.hyp0) hσ0.wk)
            Prf.hyp0
          let c0 := blockPermColMap wG wF σ r3 (flagData p3 N3 zG3) (flagData p3 N3 zF3) zS3 k3
          have hsp_c := blockPermColMap_spec (isPermPair_symm hperm'') hNG'' hNF'' hmw_s hk.wk
          have hc0_lt := hsp_c.andE₁
          have hbo_c := blockOf_lt wG (lt_congr (.eqRefl _) hNG''.eqSymm hc0_lt)
          have hc0_ge := le_trans (compSum_mono_le_local wG hge_b)
            (le_trans (le_congr (congrCompSum hsp_c.andE₂.andE₁ (.eqRefl (flagData p3 N3 zG3))) (.eqRefl _) (le_refl _)) hbo_c.andE₂.andE₁)
          have hqG := Prf.allE c0 hGc
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, subst_mul,
            subst_compSum_local, subst_flagData, subst_frameInverse, subst_flagBasisIter, subst_sndT,
            subst_permWitness, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, 
            Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hqG
          have hGc0 := (hqG.impE hc0_lt).impE hc0_ge
          have hvec_e := entry_congr_mat (p := p3) (N := N3) (r := c0) (c := zero) hvec
          let LF3 := frameInverse p3 N3 N3 (sndT (flagBasisIter F p3 N3 zF3 r3))
          have hmul_e := entry_mul_blockPermInv_vec h2'' hperm'' hNF'' hNG'' hmw''
            (mul_lt N3 N3 one LF3 (Syn.shift v) h1'') hc0_lt
          have hstep1 := hvec_e.eqSymm.eqTrans hGc0
          have hstep2 := hmul_e.eqSymm.eqTrans hstep1
          exact (congrEntry_row hsp_c.andE₂.andE₂).eqSymm.eqTrans hstep2
        · have hk_ge := le_trans (compSum_mono_le_local wF hge_a) hbo.andE₂.andE₁
          have hqF := Prf.allE k3 hFc
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry, subst_mul,
            subst_compSum_local, subst_flagData, subst_frameInverse, subst_flagBasisIter, subst_sndT,
            ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, 
            Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hqF
          exact (hqF.impE hk.wk).impE hk_ge
      · intro hrm
        have hF_ok : Δ' ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N'') ⟶ le (Syn.shift (compSum wF a'' (flagData p'' N'' zF''))) (var 0) ⟶
            entry (Syn.shift p'') (Syn.shift N'') (Syn.shift (mul p'' N'' N'' one LF'' v)) (var 0) zero ≐ zero) := by
          dsimp only [LF''] at hrm ⊢
          ipra_enter [hk, hge] with [hrm, hNF''] using [subst_lt, subst_le, subst_entry, subst_mul, subst_compSum_local, subst_flagData]
          let p3 := Syn.shift p''; let N3 := Syn.shift N''; let r3 := Syn.shift r''
          let zF3 := Syn.shift zF''; let zS3 := Syn.shift zS''; let a3 := Syn.shift a''; let b3 := Syn.shift b''
          let k3 : PTm (m' + 1) := var 0
          have hbo := blockOf_lt wF (lt_congr (.eqRefl k3) hNF''.eqSymm hk)
          have hige := Prf.orE (lt_or_le (blockOf wF r3 (flagData p3 N3 zF3) k3) a3)
            (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le hbo.wk.andE₂.andE₂ (le_trans (compSum_mono_le_local wF Prf.hyp0) hge.wk))))
            Prf.hyp0
          have hmz := (permMaskBody_at wF σ a3 b3 r3 (flagData p3 N3 zF3) zS3 k3).eqTrans (mul_eq_zero_of_left (ltB_at_le hige))
          have hqrm := Prf.allE k3 hrm
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_permMaskData, subst_entry, subst_mul,
            subst_flagData, subst_frameInverse, subst_flagBasisIter, subst_sndT,
            ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, 
            Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hqrm
          exact (hqrm.impE hk).impE hmz
        have hG_ok : Δ' ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N'') ⟶ le (Syn.shift (compSum wG b'' (flagData p'' N'' zG''))) (var 0) ⟶
            entry (Syn.shift p'') (Syn.shift N'') (Syn.shift (mul p'' N'' N'' one (frameInverse p'' N'' N'' (sndT (flagBasisIter G p'' N'' zG'' r'')))
              (mul p'' N'' N'' one (frameInverse p'' N'' N'' K₀'') v))) (var 0) zero ≐ zero) := by
          dsimp only [K₀'', LF''] at hrm hvec ⊢
          ipra_enter [hc, hge] with [h2'', h1'', hperm'', hNF'', hNG'', hmw'', hv'', hrm, hvec]
            using [subst_lt, subst_le, subst_entry, subst_mul, subst_compSum_local, subst_flagData,
              subst_isPermPair, subst_inst2, subst_matchWidths, subst_permWitness]
          let p3 := Syn.shift p''; let N3 := Syn.shift N''; let r3 := Syn.shift r''
          let zF3 := Syn.shift zF''; let zG3 := Syn.shift zG''; let zS3 := Syn.shift zS''; let zSI3 := Syn.shift zSI''
          let a3 := Syn.shift a''; let b3 := Syn.shift b''; let c3 : PTm (m' + 1) := var 0
          let xF3 := flagData p3 N3 zF3; let xG3 := flagData p3 N3 zG3
          let LF3 := frameInverse p3 N3 N3 (sndT (flagBasisIter F p3 N3 zF3 r3))
          let k3 := blockPermColMap wF wG σInv r3 xF3 xG3 zSI3 c3
          have hsp := blockPermColMap_spec hperm'' hNF'' hNG'' hmw'' hc
          have hboG := blockOf_lt wG (lt_congr (.eqRefl c3) hNG''.eqSymm hc)
          have hjge := Prf.orE (lt_or_le (blockOf wG r3 xG3 c3) b3)
            (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le hboG.wk.andE₂.andE₂ (le_trans (compSum_mono_le_local wG Prf.hyp0) hge.wk))))
            Prf.hyp0
          have hσi : _ ⊢[PRAAx] inst2 σ (blockOf wF r3 xF3 k3) zS3 ≐ blockOf wG r3 xG3 c3 :=
            (congrInst2 σ hsp.andE₂.andE₁ (.eqRefl zS3)).eqTrans (isPermPair_at hperm'' hboG.andE₁).andE₂.andE₂.andE₂
          have hmz := (permMaskBody_at wF σ a3 b3 r3 xF3 zS3 k3).eqTrans
            (mul_eq_zero_of_right (ltB_at_le (le_congr (.eqRefl b3) hσi.eqSymm hjge)))
          have hqrm := Prf.allE k3 hrm
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_permMaskData, subst_entry, subst_mul,
            subst_flagData, subst_frameInverse, subst_flagBasisIter, subst_sndT,
            ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, 
            Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hqrm
          have hu0 := (hqrm.impE hsp.andE₁).impE hmz
          have hvec_e := entry_congr_mat (p := p3) (N := N3) (r := c3) (c := zero) hvec
          have hmul_e := entry_mul_blockPermInv_vec h2'' hperm'' hNF'' hNG'' hmw''
            (mul_lt N3 N3 one LF3 (Syn.shift v) h1'') hc
          exact hvec_e.eqTrans (hmul_e.eqTrans hu0)
        exact .andI (hF_iff.mpr hF_ok) (hG_iff.mpr hG_ok)
    have hrank_eq : Δ ⊢[PRAAx] rank (interInd F (transFlag G)) (size p' N' one) zI ≐
        rank (rowMaskVecInd (permMaskBody wF σ)) (size p' N' one) (rowMaskVecData p' N' zM) := by
      let encBody : PTm 2 := mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) one (fstT (sndT (var 1))) (var 0)
      let decBody : PTm 2 := mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) one (sndT (sndT (var 1))) (var 0)
      let uP := pairT (pairT p' N') (pairT L_F' P_F')
      let vP := pairT (pairT p' N') (pairT L_F' P_F')
      have henc_at : ∀ {m' : ℕ} {Δ' : List (Fm PTm m')} (p'' N'' A'' B'' w'' : PTm m'),
          Δ' ⊢[PRAAx] inst2 encBody w'' (pairT (pairT p'' N'') (pairT A'' B'')) ≐ mul p'' N'' N'' one A'' w'' := by
        intro m' Δ' p'' N'' A'' B'' w''
        let z := pairT (pairT p'' N'') (pairT A'' B'')
        have h1z : Δ' ⊢[PRAAx] fstT z ≐ pairT p'' N'' := fst_pair _ _
        have h2z : Δ' ⊢[PRAAx] sndT z ≐ pairT A'' B'' := snd_pair _ _
        change Δ' ⊢[PRAAx] Syn.subst ![w'', z] encBody ≐ _
        simp only [encBody, subst_mul, subst_fstT, subst_sndT, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        ipra_rw [(fst_congr h1z).eqTrans (fst_pair _ _), (snd_congr h1z).eqTrans (snd_pair _ _),
          (fst_congr h2z).eqTrans (fst_pair _ _)] using [subst_mul]
      have hdec_at : ∀ {m' : ℕ} {Δ' : List (Fm PTm m')} (p'' N'' A'' B'' w'' : PTm m'),
          Δ' ⊢[PRAAx] inst2 decBody w'' (pairT (pairT p'' N'') (pairT A'' B'')) ≐ mul p'' N'' N'' one B'' w'' := by
        intro m' Δ' p'' N'' A'' B'' w''
        let z := pairT (pairT p'' N'') (pairT A'' B'')
        have h1z : Δ' ⊢[PRAAx] fstT z ≐ pairT p'' N'' := fst_pair _ _
        have h2z : Δ' ⊢[PRAAx] sndT z ≐ pairT A'' B'' := snd_pair _ _
        change Δ' ⊢[PRAAx] Syn.subst ![w'', z] decBody ≐ _
        simp only [decBody, subst_mul, subst_fstT, subst_sndT, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        ipra_rw [(fst_congr h1z).eqTrans (fst_pair _ _), (snd_congr h1z).eqTrans (snd_pair _ _),
          (snd_congr h2z).eqTrans (snd_pair _ _)] using [subst_mul]
      refine rank_eq_via (F := encBody) (G := decBody) (u := uP) (v := vP) ?_ ?_
      · unfold retractsVia
        dsimp only [zI, zM, uP, vP, L_F', P_F', K₀', xF', P_G', W_inv', xG'] at hK₀_inv' hbcF' ⊢
        ipra_enter [hv, hm] with [hp', h2', h1', hF', hG', hperm', hmw', ha, hb, hK₀_inv', hbcF']
          using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_rowMaskVecData, subst_permMaskData,
            subst_transFlagData, subst_isPermPair, subst_flagData, subst_matchWidths, subst_permWitness,
            subst_blockPermMat, subst_frameInverse, subst_flagBasisIter, subst_sndT]
        let p2 := Syn.shift p'; let N2 := Syn.shift N'; let zF2 := Syn.shift zF'
        let PF2 := sndT (flagBasisIter F p2 N2 zF2 (Syn.shift r'))
        let LF2 := frameInverse p2 N2 N2 PF2
        refine .andI (lt_congr (henc_at p2 N2 LF2 PF2 (var 0)).eqSymm (.eqRefl _) (mul_lt N2 N2 one LF2 (var 0) h1')) (.andI ?_ ?_)
        · have hok := (hmem_iff hp' hF' hG' hperm' hmw' ha hb hK₀_inv' hv).mp hm
          exact .impI (hok.wk.impE ((congrInst2 _ (henc_at p2 N2 LF2 PF2 (var 0)).wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0))
        · exact (congrInst2 decBody (henc_at p2 N2 LF2 PF2 (var 0)) (.eqRefl _)).eqTrans
            ((hdec_at p2 N2 LF2 PF2 _).eqTrans (mul_left_inv_vec h2' h1' (basisChange_reverse h2' hbcF') hv))
      · unfold retractsVia
        dsimp only [zI, zM, uP, vP, L_F', P_F', K₀', xF', P_G', W_inv', xG'] at hK₀_inv' hbcF' ⊢
        ipra_enter [hu, hm] with [hp', h2', h1', hF', hG', hperm', hmw', ha, hb, hK₀_inv', hbcF']
          using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_rowMaskVecData, subst_permMaskData,
            subst_transFlagData, subst_isPermPair, subst_flagData, subst_matchWidths, subst_permWitness,
            subst_blockPermMat, subst_frameInverse, subst_flagBasisIter, subst_sndT]
        let p2 := Syn.shift p'; let N2 := Syn.shift N'; let zF2 := Syn.shift zF'
        let PF2 := sndT (flagBasisIter F p2 N2 zF2 (Syn.shift r'))
        let LF2 := frameInverse p2 N2 N2 PF2
        refine .andI (lt_congr (hdec_at p2 N2 LF2 PF2 (var 0)).eqSymm (.eqRefl _) (mul_lt N2 N2 one PF2 (var 0) h1')) (.andI ?_ ?_)
        · have hrec := mul_left_inv_vec h2' h1' hbcF'.andE₂.andE₂ hu
          have hlt_j := lt_congr (hdec_at p2 N2 LF2 PF2 (var 0)).eqSymm (.eqRefl _) (mul_lt N2 N2 one PF2 (var 0) h1')
          have hok_u := (hmem_iff hp' hF' hG' hperm' hmw' ha hb hK₀_inv' hlt_j).mpr
            (.impI (hm.wk.impE ((congrInst2 _ ((mul_eq p2 N2 N2 one (.eqRefl LF2) (hdec_at p2 N2 LF2 PF2 (var 0)).wk).eqTrans hrec.wk) (.eqRefl _)).eqSymm.eqTrans Prf.hyp0)))
          exact hok_u
        · exact (congrInst2 encBody (hdec_at p2 N2 LF2 PF2 (var 0)) (.eqRefl _)).eqTrans
            ((henc_at p2 N2 LF2 PF2 _).eqTrans (mul_left_inv_vec h2' h1' hbcF'.andE₂.andE₂ hu))
    have hpw_eq := hcard_I.eqSymm.eqTrans (hrank_eq.eqTrans hcard_M)
    have hsum_eq := (pw_inj h2' hpw_eq).eqTrans (permMask_sum_eq_blockSum wF σ hNF')
    exact (twoFlagDimTable_at F (transFlag G) p' N' zF' (transFlagData p' N' K₀' zG') a b).eqTrans hsum_eq
  refine .andI hK₀_gl ?_
  dsimp only [xF, xG] at hmw
  dsimp only [zA₀, K₀]
  ipra_enter [hi, hj] with [hp, hF, hG, hperm, hmw]
    using [subst_lt, subst_cellVal, subst_flagStepWidthVal, subst_eqb, subst_inst2,
      subst_twoFlagData, subst_transFlagData, subst_isPermPair, subst_flagData, subst_permWitness, subst_matchWidths]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let r2 := Syn.shift (Syn.shift r)
  let zF2 := Syn.shift (Syn.shift zF); let zG2 := Syn.shift (Syn.shift zG)
  let zS2 := Syn.shift (Syn.shift zS); let zSI2 := Syn.shift (Syn.shift zSI)
  let i2 : PTm (n + 2) := var 1; let j2 : PTm (n + 2) := var 0
  have d00 := hdim_eq p2 N2 r2 zF2 zG2 zS2 zSI2 i2 j2 hp hF hG hperm hmw (le_of_lt hi) (le_of_lt hj)
  have d01 := hdim_eq p2 N2 r2 zF2 zG2 zS2 zSI2 i2 (succ j2) hp hF hG hperm hmw (le_of_lt hi) hj
  have d10 := hdim_eq p2 N2 r2 zF2 zG2 zS2 zSI2 (succ i2) j2 hp hF hG hperm hmw hi (le_of_lt hj)
  have d11 := hdim_eq p2 N2 r2 zF2 zG2 zS2 zSI2 (succ i2) (succ j2) hp hF hG hperm hmw hi hj
  let Δij := lt j2 r2 :: lt i2 r2 :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hcd := cellDim_at (Γ := Δij) (twoFlagDimTable F (transFlag G)) i2 j2 (twoFlagData p2 N2 zF2 (transFlagData p2 N2 (permWitness F G σInv p2 N2 r2 zF2 zG2 zSI2) zG2))
  have hdiff := permBlockSum_diff_eq wF σ (r := r2) (xF := flagData p2 N2 zF2) (zS := zS2) (j := j2) hi
  exact hcd.eqTrans ((congrMonus (congrAdd d11 d00) (congrAdd d01 d10)).eqTrans
    (hdiff.eqTrans (congrMul (flagStepWidth_at_eq F p2 N2 zF2 i2) (.eqRefl _))))

/-- 6. When all step widths of `F` are positive, `permWitness` produces an unsplit
two-flag contingency table with exact matching `rowMatch i = σ(i)` for all `i < r`. -/
theorem permWitness_unsplit_and_rowMatch {F G σ σInv : PTm 2} {p N r zF zG zS zSI : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hposF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))))
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS)))) :
    let K₀ := permWitness F G σInv p N r zF zG zSI
    let A_tbl := cellDimBody (twoFlagDimTable F (transFlag G))
    let zA₀ := twoFlagData p N zF (transFlagData p N K₀ zG)
    Γ ⊢[PRAAx]
      unsplitRows A_tbl r r zA₀ ⋏
      unsplitCols A_tbl r r zA₀ ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        rowMatch A_tbl (Syn.shift r) (var 0) (Syn.shift zA₀) ≐ inst2 σ (var 0) (Syn.shift zS)) := by
  intro K₀ A_tbl zA₀
  have hwt := permWitness_isGL_and_dimTable hp hF hG hperm hmatch_w
  have hcell := hwt.andE₂
  have hcell_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)}
      {p' N' r' zF' zG' zS' zSI' i j : PTm m},
      let zA' := twoFlagData p' N' zF' (transFlagData p' N' (permWitness F G σInv p' N' r' zF' zG' zSI') zG')
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r') ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift r')) ⟶
          cellVal A_tbl (var 1) (var 0)
            (twoFlagData (Syn.shift (Syn.shift p')) (Syn.shift (Syn.shift N')) (Syn.shift (Syn.shift zF'))
              (transFlagData (Syn.shift (Syn.shift p')) (Syn.shift (Syn.shift N'))
                (permWitness F G σInv (Syn.shift (Syn.shift p')) (Syn.shift (Syn.shift N')) (Syn.shift (Syn.shift r'))
                  (Syn.shift (Syn.shift zF')) (Syn.shift (Syn.shift zG')) (Syn.shift (Syn.shift zSI')))
                (Syn.shift (Syn.shift zG')))) ≐
            flagStepWidthVal F (Syn.shift (Syn.shift p')) (Syn.shift (Syn.shift N')) (Syn.shift (Syn.shift zF')) (var 1) *
              eqb (var 0) (inst2 σ (var 1) (Syn.shift (Syn.shift zS')))))) →
      (Δ ⊢[PRAAx] lt i r') → (Δ ⊢[PRAAx] lt j r') →
      (Δ ⊢[PRAAx] cellVal A_tbl i j zA' ≐ flagStepWidthVal F p' N' zF' i * eqb j (inst2 σ i zS')) := by
    intro m Δ p' N' r' zF' zG' zS' zSI' i j zA' hc hi hj
    have q1 := Prf.allE i hc
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, PTm.subst_mul, subst_lt, subst_cellVal,
      subst_twoFlagData, subst_transFlagData, subst_permWitness,
      subst_flagStepWidthVal, subst_eqb, subst_inst2, Syn.subst_var, Syn.inst_zero,
      shift_eq_subst, subst_up_shift_raw, subst_inst_shift_raw] at q1
    have q2 := Prf.allE j (q1.impE hi)
    simp only [Fm.subst_imp, Fm.subst_eq, PTm.subst_mul, subst_lt, subst_cellVal,
      subst_twoFlagData, subst_transFlagData, subst_permWitness,
      subst_flagStepWidthVal, subst_eqb, subst_inst2, 
      subst_inst_shift_raw] at q2
    have h1eq : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (1 : Fin (m + 2))) = i := by
      change Syn.subst (Syn.inst j) (Syn.shift (Syn.inst i (0 : Fin (m + 1)))) = i
      rw [Syn.inst_zero]
      exact Syn.subst_inst_shift j i
    have h0eq : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (0 : Fin (m + 2))) = j := by
      change Syn.subst (Syn.inst j) (var 0) = j
      simp [Syn.subst_var, Syn.inst_zero]
    simpa only [h1eq, h0eq] using q2.impE hj
  have hrow_pos_and_off : Γ ⊢[PRAAx] unsplitRows A_tbl r r zA₀ := by
    unfold unsplitRows
    dsimp only [zA₀, K₀]
    ipra_enter [hi] with [hperm, hposF, hcell]
      using [subst_lt, subst_le, subst_rowSum, subst_rowOffDiag, subst_isPermPair, subst_flagStepWidthVal,
        subst_inst2, subst_cellVal, subst_eqb, subst_twoFlagData, subst_transFlagData, subst_permWitness,
        shift_eq_subst, subst_up_shift_raw]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zS1 := Syn.shift zS
    let zA1 := twoFlagData p1 N1 zF1 (transFlagData p1 N1 (permWitness F G σInv p1 N1 r1 zF1 (Syn.shift zG) (Syn.shift zSI)) (Syn.shift zG))
    let i1 : PTm (n + 1) := var 0
    let Δi := lt i1 r1 :: List.map Fm.shift Γ
    have hsi_lt := (isPermPair_at hperm hi).andE₁
    have hsum : Δi ⊢[PRAAx] rowSum A_tbl r1 i1 zA1 ≐ flagStepWidthVal F p1 N1 zF1 i1 := by
      unfold rowSum vecSum
      refine (sum_supported_at A_tbl hsi_lt ?_).eqTrans ?_
      · dsimp only [i1, zA1, r1, p1, N1, zF1, zS1]
        ipra_enter [hj, hne] with [hi, hcell]
          using [subst_lt, Fm.subst_eq, subst_cellVal, subst_inst2, subst_flagStepWidthVal,
            subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
        have hq := hcell_at hcell hi hj
        dsimp only [cellVal] at hq
        exact hq.eqTrans (mul_eq_zero_of_right (eqb_of_ne (Prf.impI (hne.wk.impE Prf.hyp0.eqSymm))))
      · have hq := hcell_at hcell hi hsi_lt
        exact hq.eqTrans ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (Common.mul_one_right _))
    have hpos : Δi ⊢[PRAAx] le one (rowSum A_tbl r1 i1 zA1) := by
      have qF := Prf.allE i1 hposF
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at qF
      exact le_congr (.eqRefl one) hsum.eqSymm (qF.impE hi)
    have hoff : Δi ⊢[PRAAx] rowOffDiag A_tbl r1 i1 zA1 ≐ zero := by
      unfold rowOffDiag vecOffDiag
      refine sum_zero_of_bounded (vecOffDiagBody A_tbl) (pairT i1 zA1) r1 ?_
      dsimp only [i1, zA1, r1, p1, N1, zF1, zS1]
      ipra_enter [hj] with [hi, hcell]
        using [subst_lt, subst_inst2, subst_pairT, subst_flagStepWidthVal,
          subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
      refine (vecOffDiagBody_at A_tbl (var 0) _).eqTrans ?_
      have hq := hcell_at hcell hi hj
      dsimp only [cellVal] at hq
      refine .orE (eq_or_ne (var 0) (inst2 σ (var 1) (Syn.shift (Syn.shift zS)))) ?_ ?_
      · refine mul_eq_zero_of_left (sum_zero_of_bounded A_tbl _ (var 0) ?_)
        let ψ0 := var 0 ≐ inst2 σ (var 1) (Syn.shift (Syn.shift zS))
        let Δor := ψ0 :: lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δi
        have hi2 := hi.wk (ψ := ψ0); have hj2 := hj.wk (ψ := ψ0); have hc2 := hcell.wk (ψ := ψ0)
        have heq2 : Δor ⊢[PRAAx] ψ0 := Prf.hyp0
        ipra_enter [hl] with [hi2, hj2, hc2, heq2]
          using [subst_lt, subst_inst2, subst_pairT, subst_flagStepWidthVal,
            subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
        have hlt_s := lt_congr (.eqRefl _) heq2 hl
        simp only [subst_inst2, Syn.subst_var, shift_eq_subst] at hlt_s
        have hql := hcell_at hc2 hi2 (lt_of_lt_of_le hl (le_of_lt hj2))
        dsimp only [cellVal] at hql
        exact hql.eqTrans (mul_eq_zero_of_right (eqb_of_ne (Prf.impI (lt_irrefl _ _ (lt_congr (.eqRefl (var 0)) Prf.hyp0.eqSymm hlt_s.wk)))))
      · exact mul_eq_zero_of_right (hq.wk.eqTrans (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0)))
    exact .andI hpos hoff
  have hcol_pos_and_off : Γ ⊢[PRAAx] unsplitCols A_tbl r r zA₀ := by
    unfold unsplitCols
    dsimp only [zA₀, K₀]
    ipra_enter [hj] with [hperm, hposF, hcell]
      using [subst_lt, subst_le, subst_colSum, subst_colOffDiag, subst_isPermPair, subst_flagStepWidthVal,
        subst_inst2, subst_cellVal, subst_eqb, subst_twoFlagData, subst_transFlagData, subst_permWitness,
        shift_eq_subst, subst_up_shift_raw]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zS1 := Syn.shift zS; let zSI1 := Syn.shift zSI
    let zA1 := twoFlagData p1 N1 zF1 (transFlagData p1 N1 (permWitness F G σInv p1 N1 r1 zF1 (Syn.shift zG) zSI1) (Syn.shift zG))
    let j1 : PTm (n + 1) := var 0; let i0 := inst2 σInv j1 zSI1
    let Δj := lt j1 r1 :: List.map Fm.shift Γ
    have hpj := isPermPair_at hperm hj
    have hi0_lt := hpj.andE₂.andE₁
    have hσi0 := hpj.andE₂.andE₂.andE₂
    have hsum : Δj ⊢[PRAAx] colSum A_tbl r1 j1 zA1 ≐ flagStepWidthVal F p1 N1 zF1 i0 := by
      unfold colSum vecSum
      refine (sum_supported_at (transposeCell A_tbl) hi0_lt ?_).eqTrans ?_
      · dsimp only [j1, zA1, r1, p1, N1, zF1, zS1, zSI1]
        ipra_enter [hi, hne] with [hperm, hj, hcell]
          using [subst_lt, Fm.subst_eq, subst_cellVal, subst_inst2, subst_isPermPair, subst_flagStepWidthVal,
            subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
        have hq := hcell_at hcell hi hj
        have hne_s := Prf.impI (φ := var 1 ≐ inst2 σ (var 0) (Syn.shift (Syn.shift zS)))
          (hne.wk.impE ((congrInst2 σInv Prf.hyp0 (.eqRefl _)).eqTrans
            (isPermPair_at hperm.wk hi.wk).andE₂.andE₂.andE₁))
        exact (transposeCell_at A_tbl _ _ _).eqTrans (hq.eqTrans (mul_eq_zero_of_right (eqb_of_ne hne_s)))
      · have hq := hcell_at hcell hi0_lt hj
        exact (transposeCell_at A_tbl _ _ _).eqTrans
          (hq.eqTrans ((congrMul (.eqRefl _) (eqb_of_eq hσi0.eqSymm)).eqTrans (Common.mul_one_right _)))
    have hpos : Δj ⊢[PRAAx] le one (colSum A_tbl r1 j1 zA1) := by
      have qF := Prf.allE i0 hposF
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at qF
      exact le_congr (.eqRefl one) hsum.eqSymm (qF.impE hi0_lt)
    have hoff : Δj ⊢[PRAAx] colOffDiag A_tbl r1 j1 zA1 ≐ zero := by
      unfold colOffDiag vecOffDiag
      refine sum_zero_of_bounded (vecOffDiagBody (transposeCell A_tbl)) (pairT j1 zA1) r1 ?_
      dsimp only [j1, zA1, r1, p1, N1, zF1, zS1, zSI1]
      ipra_enter [hi] with [hperm, hj, hcell]
        using [subst_lt, subst_inst2, subst_pairT, subst_isPermPair, subst_flagStepWidthVal,
          subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
      refine (vecOffDiagBody_at (transposeCell A_tbl) (var 0) _).eqTrans ?_
      let ψ0 := var 0 ≐ inst2 σInv (var 1) (Syn.shift (Syn.shift zSI))
      refine .orE (eq_or_ne (var 0) (inst2 σInv (var 1) (Syn.shift (Syn.shift zSI)))) ?_ ?_
      · refine mul_eq_zero_of_left (sum_zero_of_bounded (transposeCell A_tbl) _ (var 0) ?_)
        let Δor := ψ0 :: lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δj
        have hp2 := hperm.wk (ψ := ψ0); have hi2 := hi.wk (ψ := ψ0); have hj2 := hj.wk (ψ := ψ0); have hc2 := hcell.wk (ψ := ψ0)
        have heq2 : Δor ⊢[PRAAx] ψ0 := Prf.hyp0
        ipra_enter [hl] with [hp2, hi2, hj2, hc2, heq2]
          using [subst_lt, subst_inst2, subst_pairT, subst_isPermPair, subst_flagStepWidthVal,
            subst_twoFlagData, subst_transFlagData, subst_permWitness, shift_eq_subst, subst_up_shift_raw]
        have hl_lt := lt_of_lt_of_le hl (le_of_lt hi2)
        have hlt_s := lt_congr (.eqRefl _) heq2 hl
        simp only [subst_inst2, Syn.subst_var, shift_eq_subst] at hlt_s
        have hne_s := Prf.impI (φ := var 2 ≐ inst2 σ (var 0) (Syn.shift (Syn.shift (Syn.shift zS))))
          (lt_irrefl (var 0) Fm.bot (lt_congr (.eqRefl (var 0))
            ((congrInst2 σInv Prf.hyp0 (.eqRefl _)).eqTrans
              (isPermPair_at hp2.wk hl_lt.wk).andE₂.andE₂.andE₁)
            hlt_s.wk))
        have hql := hcell_at hc2 hl_lt hj2
        exact (transposeCell_at A_tbl _ _ _).eqTrans (hql.eqTrans (mul_eq_zero_of_right (eqb_of_ne hne_s)))
      · have hne_s : neg (var 0 ≐ inst2 σInv (var 1) (Syn.shift (Syn.shift zSI))) :: lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δj ⊢[PRAAx]
            neg (var 1 ≐ inst2 σ (var 0) (Syn.shift (Syn.shift zS))) := by
          refine .impI ?_
          let ψ1 := neg (var 0 ≐ inst2 σInv (var 1) (Syn.shift (Syn.shift zSI)))
          let ψ2 := var 1 ≐ inst2 σ (var 0) (Syn.shift (Syn.shift zS))
          have hp_i := isPermPair_at ((hperm.wk (ψ := ψ1)).wk (ψ := ψ2)) ((hi.wk (ψ := ψ1)).wk (ψ := ψ2))
          have hinv_eq := (congrInst2 σInv Prf.hyp0 (.eqRefl (Syn.shift (Syn.shift zSI)))).eqTrans hp_i.andE₂.andE₂.andE₁
          exact Prf.hyp1.impE hinv_eq.eqSymm
        have hq := hcell_at hcell hi hj
        exact mul_eq_zero_of_right ((transposeCell_at A_tbl _ _ _).eqTrans (hq.wk.eqTrans (mul_eq_zero_of_right (eqb_of_ne hne_s))))
    exact .andI hpos hoff
  have hrm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rowMatch A_tbl (Syn.shift r) (var 0) (Syn.shift zA₀) ≐ inst2 σ (var 0) (Syn.shift zS)) := by
    have hrow1 := hrow_pos_and_off
    dsimp only [zA₀, K₀] at hrow1 ⊢
    ipra_enter [hi] with [hperm, hposF, hcell, hrow1]
      using [subst_lt, subst_rowMatch, subst_inst2, subst_isPermPair, subst_flagStepWidthVal,
        subst_cellVal, subst_eqb, subst_twoFlagData, subst_transFlagData, subst_permWitness,
        shift_eq_subst, subst_up_shift_raw]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let zS1 := Syn.shift zS
    let zA1 := twoFlagData p1 N1 (Syn.shift zF) (transFlagData p1 N1 (permWitness F G σInv p1 N1 r1 (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI)) (Syn.shift zG))
    let i1 : PTm (n + 1) := var 0
    let Δi := lt i1 r1 :: List.map Fm.shift Γ
    have hri := unsplitRows_at A_tbl hrow1 hi
    have huniq := unique_nonempty_cell_of_unsplit A_tbl hri.andE₁ hri.andE₂
    have hj0_lt := huniq.andE₁
    have hne_zero : Δi ⊢[PRAAx] neg (cellVal A_tbl i1 (rowMatch A_tbl r1 i1 zA1) zA1 ≐ zero) := by
      have hp1 := le_congr (.eqRefl one) huniq.andE₂.andE₁.eqSymm hri.andE₁
      dsimp only [rowMatch, cellVal]
      exact .impI (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) Prf.hyp0 hp1.wk))
    have hq := hcell_at hcell hi hj0_lt
    dsimp only [rowMatch, cellVal] at hne_zero hq ⊢
    refine .orE (eq_or_ne (rowMatch A_tbl r1 i1 zA1) (inst2 σ i1 zS1)) Prf.hyp0 ?_
    exact .botE _ (hne_zero.wk.impE (hq.wk.eqTrans (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))))
  exact .andI hrow_pos_and_off (.andI hcol_pos_and_off hrm)

/-! ## Section 3 — Bruhat double-coset characterization, fiber cardinality & stabilizer sum -/

private theorem rank_ne_zero_iff_exB (f : PTm 2) (M x : PTm n) :
    (Γ ⊢[PRAAx] neg (rank f M x ≐ zero)) ↔ (Γ ⊢[PRAAx] exB f M x ≐ one) := by
  constructor
  · intro hne
    refine .orE (ex_cases f M x) ?_ Prf.hyp0
    have h0 : (exB f M x ≐ zero) :: Γ ⊢[PRAAx] rank f M x ≐ zero := by
      refine sum_zero_of_bounded (sgB f) x M ?_
      have hzero : (exB f M x ≐ zero) :: Γ ⊢[PRAAx] exB f M x ≐ zero := Prf.hyp0
      ipra_enter [hi] using [subst_lt, subst_inst2]
      have hzero' : lt (var 0) (Syn.shift M) :: List.map Fm.shift ((exB f M x ≐ zero) :: Γ) ⊢[PRAAx]
          exB f (Syn.shift M) (Syn.shift x) ≐ zero := by
        simpa only [Fm.shift, Fm.subst_eq, shift_eq_subst, exB,
          LeanProofs.IPRA.Foundations.BoundedReflection.allB,
          PTm.subst_monus, subst_ap2, subst_one_local,
          ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hzero.shift.wk
      rw [inst2_sgB]
      have hi' : lt (var 0) (Syn.shift M) :: List.map Fm.shift ((exB f M x ≐ zero) :: Γ) ⊢[PRAAx]
          lt (var 0) (Syn.shift M) := Prf.hyp0
      simpa only [List.map_cons, Fm.shift, Fm.subst_eq, exB,
        LeanProofs.IPRA.Foundations.BoundedReflection.allB,
        PTm.subst_monus, subst_ap2, subst_one_local,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, shift_eq_subst] using
        (congrSg (ex_none f hzero' hi')).eqTrans sg_zero
    exact .botE _ (hne.wk.impE h0)
  · intro hex
    have hw := ex_elim f hex
    let i := wit f M x
    have hi : Γ ⊢[PRAAx] lt i M := hw.andE₁
    have hfi : Γ ⊢[PRAAx] neg (inst2 f i x ≐ zero) := hw.andE₂
    have hsg1 : Γ ⊢[PRAAx] inst2 (sgB f) i x ≐ one := by
      rw [inst2_sgB]
      exact sg_of_ne hfi
    have hsp := (sum_split_of_eq (sgB f) (eq_add_of_le hi)).eqTrans
      (congrAdd (sum_succ (sgB f) i x) (.eqRefl _))
    have hge1 : Γ ⊢[PRAAx] le one (rank f M x) := by
      refine le_congr (.eqRefl one) hsp.eqSymm ?_
      have hle_i : Γ ⊢[PRAAx] le one (ap2 (sumF (sgB f)) i x + inst2 (sgB f) i x) :=
        le_congr (.eqRefl one) (congrAdd (.eqRefl _) hsg1).eqSymm
          (le_add_left one (ap2 (sumF (sgB f)) i x))
      exact le_trans hle_i (le_add_right _ _)
    exact .impI (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) Prf.hyp0 hge1.wk))

private def swapInnerBody (f : PTm 2) : PTm 2 :=
  -- arg 0 = i, arg 1 = pairT j z
  inst2 f (pairT (var 0) (fstT (var 1))) (sndT (var 1))

private def swapOuterBody (f : PTm 2) : PTm 2 :=
  -- arg 0 = j, arg 1 = pairT M1 z
  ap2 (sumF (swapInnerBody f)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private def swapRowBody (f : PTm 2) : PTm 2 :=
  -- arg 0 = j, arg 1 = pairT i z
  inst2 f (pairT (fstT (var 1)) (var 0)) (sndT (var 1))

private def swapRowSumBody (f : PTm 2) : PTm 2 :=
  -- arg 0 = i, arg 1 = pairT M2 z
  ap2 (sumF (swapRowBody f)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem swapInnerBody_at (f : PTm 2) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (swapInnerBody f) i (pairT j z) ≐ inst2 f (pairT i j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT j z] (swapInnerBody f) ≐ _
  simp only [swapInnerBody, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrPair (.eqRefl i) (fst_pair j z)) (snd_pair j z)

private theorem swapOuterBody_at (f : PTm 2) (j M₁ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (swapOuterBody f) j (pairT M₁ z) ≐
      ap2 (sumF (swapInnerBody f)) M₁ (pairT j z) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT M₁ z] (swapOuterBody f) ≐ _
  simp only [swapOuterBody, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (sumF (swapInnerBody f)) (fst_pair M₁ z) (congrPair (.eqRefl j) (snd_pair M₁ z))

private theorem swapRowBody_at (f : PTm 2) (j i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (swapRowBody f) j (pairT i z) ≐ inst2 f (pairT i j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT i z] (swapRowBody f) ≐ _
  simp only [swapRowBody, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrPair (fst_pair i z) (.eqRefl j)) (snd_pair i z)

private theorem swapRowSumBody_at (f : PTm 2) (i M₂ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (swapRowSumBody f) i (pairT M₂ z) ≐
      ap2 (sumF (swapRowBody f)) M₂ (pairT i z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT M₂ z] (swapRowSumBody f) ≐ _
  simp only [swapRowSumBody, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (sumF (swapRowBody f)) (fst_pair M₂ z) (congrPair (.eqRefl i) (snd_pair M₂ z))

private theorem sum_add_two_params (g h : PTm 2) (M x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF g) M x + ap2 (sumF h) M y ≐
      ap2 (sumF (inst2 g (var 0) (fstT (var 1)) + inst2 h (var 0) (sndT (var 1)))) M (pairT x y) := by
  ipra_induct M using [PTm.subst_add, subst_ap2, subst_pairT]
  · exact ((congrAdd (sum_zero g x) (sum_zero h y)).eqTrans (add_zero zero)).eqTrans
      (sum_zero (inst2 g (var 0) (fstT (var 1)) + inst2 h (var 0) (sndT (var 1))) (pairT x y)).eqSymm
  · ipra_step [ih] using [PTm.subst_add, subst_ap2, subst_pairT]
    let m0 : PTm (n + 1) := var 0; let x1 := Syn.shift x; let y1 := Syn.shift y
    let sB : PTm 2 := inst2 g (var 0) (fstT (var 1)) + inst2 h (var 0) (sndT (var 1))
    let Δs := (ap2 (sumF g) m0 x1 + ap2 (sumF h) m0 y1 ≐ ap2 (sumF sB) m0 (pairT x1 y1)) :: List.map Fm.shift Γ
    have hstep : Δs ⊢[PRAAx] inst2 sB m0 (pairT x1 y1) ≐ inst2 g m0 x1 + inst2 h m0 y1 := by
      change Δs ⊢[PRAAx] Syn.subst ![m0, pairT x1 y1] sB ≐ _
      simp only [sB, PTm.subst_add, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrAdd (congrInst2 g (.eqRefl m0) (fst_pair x1 y1)) (congrInst2 h (.eqRefl m0) (snd_pair x1 y1))
    have hL := congrAdd (sum_succ (Γ := Δs) g m0 x1) (sum_succ (Γ := Δs) h m0 y1)
    have hR := sum_succ (Γ := Δs) sB m0 (pairT x1 y1)
    refine hL.eqTrans ?_
    exact (by ipra_ring : Δs ⊢[PRAAx]
        (ap2 (sumF g) m0 x1 + inst2 g m0 x1) + (ap2 (sumF h) m0 y1 + inst2 h m0 y1) ≐
        (ap2 (sumF g) m0 x1 + ap2 (sumF h) m0 y1) + (inst2 g m0 x1 + inst2 h m0 y1)).eqTrans
      ((congrAdd ih hstep.eqSymm).eqTrans hR.eqSymm)

/-- Swap two finite natural-number sums. -/
private theorem nat_sum_swap (f : PTm 2) (M₁ M₂ z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (swapRowSumBody f)) M₁ (pairT M₂ z) ≐
      ap2 (sumF (swapOuterBody f)) M₂ (pairT M₁ z) := by
  ipra_induct M₁ using [subst_ap2, subst_pairT]
  · refine (sum_zero (swapRowSumBody f) (pairT M₂ z)).eqTrans ?_
    refine (sum_zero_of_bounded (swapOuterBody f) (pairT zero z) M₂ ?_).eqSymm
    ipra_enter [_hj] using [subst_pairT]
    exact (swapOuterBody_at f (var 0) zero (Syn.shift z)).eqTrans (sum_zero _ _)
  · ipra_step [ih] using [subst_ap2, subst_pairT]
    let m0 : PTm (n + 1) := var 0; let M2s := Syn.shift M₂; let zs := Syn.shift z
    let Δs := (ap2 (sumF (swapRowSumBody f)) m0 (pairT M2s zs) ≐
      ap2 (sumF (swapOuterBody f)) M2s (pairT m0 zs)) :: List.map Fm.shift Γ
    have hL := (sum_succ (Γ := Δs) (swapRowSumBody f) m0 (pairT M2s zs)).eqTrans
      (congrAdd ih (swapRowSumBody_at f m0 M2s zs))
    let sB : PTm 2 := inst2 (swapOuterBody f) (var 0) (fstT (var 1)) +
      inst2 (swapRowBody f) (var 0) (sndT (var 1))
    have hmid := sum_add_two_params (Γ := Δs) (swapOuterBody f) (swapRowBody f) M2s (pairT m0 zs) (pairT m0 zs)
    have hcongr : Δs ⊢[PRAAx] ap2 (sumF sB) M2s (pairT (pairT m0 zs) (pairT m0 zs)) ≐
        ap2 (sumF (swapOuterBody f)) M2s (pairT (succ m0) zs) := by
      refine sum_congr_bounded sB (swapOuterBody f) _ _ M2s ?_
      ipra_enter [_hj] using [subst_pairT]
      let j1 : PTm (n + 2) := var 0; let m1 := Syn.shift m0; let z1 := Syn.shift zs
      let Δj := lt j1 (Syn.shift M2s) :: List.map Fm.shift Δs
      have hs1 : Δj ⊢[PRAAx] inst2 sB j1 (pairT (pairT m1 z1) (pairT m1 z1)) ≐
          inst2 (swapOuterBody f) j1 (pairT m1 z1) + inst2 (swapRowBody f) j1 (pairT m1 z1) := by
        change Δj ⊢[PRAAx] Syn.subst ![j1, pairT (pairT m1 z1) (pairT m1 z1)] sB ≐ _
        simp only [sB, PTm.subst_add, subst_inst2, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrAdd (congrInst2 (swapOuterBody f) (.eqRefl j1) (fst_pair _ _))
          (congrInst2 (swapRowBody f) (.eqRefl j1) (snd_pair _ _))
      have hterm2 := (sum_succ (Γ := Δj) (swapInnerBody f) m1 (pairT j1 z1)).eqSymm.eqTrans
        (swapOuterBody_at (Γ := Δj) f j1 (succ m1) z1).eqSymm
      exact hs1.eqTrans ((congrAdd (swapOuterBody_at (Γ := Δj) f j1 m1 z1) (swapRowBody_at (Γ := Δj) f j1 m1 z1)).eqTrans
        ((congrAdd (.eqRefl _) (swapInnerBody_at (Γ := Δj) f m1 j1 z1).eqSymm).eqTrans hterm2))
    exact hL.eqTrans (hmid.eqTrans hcongr)

private theorem sum_const_mul_local (g : PTm 2) (M x C : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (inst2 g (var 0) (fstT (var 1)) * sndT (var 1))) M (pairT x C) ≐
      ap2 (sumF g) M x * C := by
  ipra_induct M using [PTm.subst_mul, subst_ap2, subst_pairT]
  · exact (sum_zero (inst2 g (var 0) (fstT (var 1)) * sndT (var 1)) (pairT x C)).eqTrans
      ((congrMul (sum_zero g x) (.eqRefl C)).eqTrans (zero_mul C)).eqSymm
  · ipra_step [ih] using [PTm.subst_mul, subst_ap2, subst_pairT]
    let m0 : PTm (n + 1) := var 0; let x1 := Syn.shift x; let C1 := Syn.shift C
    let sB : PTm 2 := inst2 g (var 0) (fstT (var 1)) * sndT (var 1)
    let Δs := (ap2 (sumF sB) m0 (pairT x1 C1) ≐ ap2 (sumF g) m0 x1 * C1) :: List.map Fm.shift Γ
    have hstep : Δs ⊢[PRAAx] inst2 sB m0 (pairT x1 C1) ≐ inst2 g m0 x1 * C1 := by
      change Δs ⊢[PRAAx] Syn.subst ![m0, pairT x1 C1] sB ≐ _
      simp only [sB, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrMul (congrInst2 g (.eqRefl m0) (fst_pair x1 C1)) (snd_pair x1 C1)
    exact (sum_succ sB m0 (pairT x1 C1)).eqTrans
      ((congrAdd ih hstep).eqTrans ((add_mul _ _ C1).eqSymm.eqTrans (congrMul (sum_succ g m0 x1).eqSymm (.eqRefl C1))))

/-- If `A ∈ GL_N(𝔽_p)` sends every column `c < dim(F_k)` of `flagBasis F` into `F_k`
for all `k ≤ r`, then `A` preserves the flag `F`. -/
private theorem preservesFlag_of_basis_cols {F : PTm 2} {p N r zF A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (_hA : Γ ⊢[PRAAx] isGL p N A)
    (hcols_all : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (fstT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (Syn.shift (Syn.shift zF)) (var 1))) ⟶
        neg (inst2 F (colVec (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift A))
            (sndT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift r)))))
          (var 0)) (pairT (var 1) (Syn.shift (Syn.shift zF))) ≐ zero)))) :
    Γ ⊢[PRAAx] preservesFlag F p N r A zF := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  unfold preservesFlag
  ipra_enter [hk] with [hp, h2, h1, hF, hcols_all]
    using [subst_le, subst_preservesSubspace, subst_pairT, subst_isFlag, subst_isGL]
  let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
  let zF1 := Syn.shift zF; let A1 := Syn.shift A; let k1 : PTm (n + 1) := var 0
  let dk := fstT (flagBasisIter F p1 N1 zF1 k1)
  let Mk := sndT (flagBasisIter F p1 N1 zF1 k1)
  let PF1 := sndT (flagBasisIter F p1 N1 zF1 r1)
  have hsp := flagBasis_spec_at hp hF hk
  have hW := isFlag_subspace hF hk
  have hpref := hsp.andE₂.andE₂.andE₂.andE₂.andE₂
  have hcols_k : le k1 r1 :: List.map Fm.shift Γ ⊢[PRAAx]
      colsInSubspace F p1 N1 dk (mul p1 N1 N1 dk A1 Mk) (pairT k1 zF1) := by
    unfold colsInSubspace
    dsimp only [dk, Mk, PF1]
    ipra_enter [hc] with [hp, hF, h1, hpref, hk, hcols_all]
      using [subst_lt, subst_colVec_local, subst_mul, subst_inst2, subst_pairT,
        subst_flagBasisIter, subst_fstT, subst_sndT, subst_isFlag, subst_le]
    let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1
    let zF2 := Syn.shift zF1; let A2 := Syn.shift A1; let k2 := Syn.shift k1; let c2 : PTm (n + 2) := var 0
    let dk2 := fstT (flagBasisIter F p2 N2 zF2 k2)
    let Mk2 := sndT (flagBasisIter F p2 N2 zF2 k2)
    let PF2 := sndT (flagBasisIter F p2 N2 zF2 r2)
    let Δ2 := lt c2 dk2 :: le (Syn.shift k1) (Syn.shift r1) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hc' : Δ2 ⊢[PRAAx] lt c2 dk2 := Prf.hyp0
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (j := c2) (d := dk2) PF2 (pw_one_le h1 N2) hc'
    have hcol_M : Δ2 ⊢[PRAAx] colVec p2 N2 PF2 c2 ≐ colVec p2 N2 Mk2 c2 :=
      hdp.eqSymm.eqTrans (by unfold colVec; exact congrAp2 remF (congrAp2 quoF hpref (.eqRefl _)) (.eqRefl _))
    have hd_le_N : Δ2 ⊢[PRAAx] le dk2 N2 :=
      le_congr (flagBasis_spec_at hp hF hk).andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp (isFlag_subspace hF hk) (isFlag_subspace hF (le_refl r2)) (isFlag_le hF hk (le_refl r2)))
    have hcol_eq : Δ2 ⊢[PRAAx] colVec p2 N2 (mul p2 N2 N2 dk2 A2 Mk2) c2 ≐
        colVec p2 N2 (mul p2 N2 N2 N2 A2 PF2) c2 :=
      (colVec_mul_eq h1 hc).eqTrans
        ((mul_eq p2 N2 N2 one (.eqRefl A2) hcol_M.eqSymm).eqTrans
          (colVec_mul_eq h1 (lt_of_lt_of_le hc hd_le_N)).eqSymm)
    have q1 := Prf.allE k2 hcols_all
    simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt,
      subst_fstT, subst_sndT, subst_flagBasisIter, subst_colVec_local, subst_mul, subst_inst2, subst_pairT,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at q1
    have q2 := Prf.allE c2 (q1.impE hk)
    simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
      subst_fstT, subst_sndT, subst_flagBasisIter, subst_colVec_local, subst_mul, subst_inst2, subst_pairT,
      ConciseIPRA.PTm.subst_zero, 
      subst_inst_shift_raw] at q2
    have h1eq : Syn.subst (Syn.inst c2) (Syn.up (Syn.inst k2) (1 : Fin (n + 4))) = k2 := by
      change Syn.subst (Syn.inst c2) (Syn.shift (Syn.inst k2 (0 : Fin (n + 3)))) = k2
      rw [Syn.inst_zero]; exact Syn.subst_inst_shift c2 k2
    have h0eq : Syn.subst (Syn.inst c2) (Syn.up (Syn.inst k2) (0 : Fin (n + 4))) = c2 := by
      change Syn.subst (Syn.inst c2) (var 0) = c2
      simp [Syn.subst_var, Syn.inst_zero]
    simp only [h1eq, h0eq] at q2
    have hne := q2.impE hc
    exact .impI (hne.wk.impE ((congrInst2 F hcol_eq.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0))
  exact preservesSubspace_of_cols h2 hW hsp.andE₂.andE₁ hsp.andE₂.andE₂.andE₁
    hsp.andE₂.andE₂.andE₂.andE₂.andE₁ hcols_k

private theorem preservesFlag_congr_mat {F : PTm 2} {p N r A₁ A₂ zF : PTm n}
    (h : Γ ⊢[PRAAx] A₁ ≐ A₂) (hp : Γ ⊢[PRAAx] preservesFlag F p N r A₁ zF) :
    Γ ⊢[PRAAx] preservesFlag F p N r A₂ zF := by
  unfold preservesFlag
  ipra_enter [hk] with [h, hp] using [subst_le, subst_preservesSubspace, subst_pairT]
  ipra_rw [h.eqSymm] using [subst_preservesSubspace]
  exact preservesFlag_at hp hk

private theorem inFrameSpan_of_col_local {p N k M c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hf : Γ ⊢[PRAAx] frameTest p N k M ≐ one) (hc : Γ ⊢[PRAAx] lt c k) :
    Γ ⊢[PRAAx] inFrameSpan p N k M (colVec p N M c) := by
  have h1 := le_trans Common.one_le_two hp
  let ec := colVec p k (unit p k) c
  have hmul : Γ ⊢[PRAAx] mul p N k one M ec ≐ colVec p N M c := by
    refine (colVec_mul_eq_rect (p := p) (N := N) (d := k) (k := k) h1 hc).eqSymm.eqTrans ?_
    unfold colVec
    exact congrAp2 remF (congrAp2 quoF (mul_unit hp hm) (.eqRefl _)) (.eqRefl _)
  exact (inFrameSpan_iff_coord hp hm hf (colVec_lt p N M c h1)).mpr ⟨ec, colVec_lt p k (unit p k) c h1, hmul⟩

/-- Transfer `unsplitRows`, `unsplitCols`, and `rowMatch` between two tables whose cells
agree on `{0, …, r − 1} × {0, …, r − 1}`. -/
private theorem unsplit_and_rowMatch_congr (A₁ A₂ : PTm 2) {r z₁ z₂ : PTm n}
    (hEq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift z₁)) ≐
          cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift z₂)))))
    (hrows : Γ ⊢[PRAAx] unsplitRows A₁ r r z₁)
    (hcols : Γ ⊢[PRAAx] unsplitCols A₁ r r z₁) :
    Γ ⊢[PRAAx]
      unsplitRows A₂ r r z₂ ⋏
      unsplitCols A₂ r r z₂ ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        rowMatch A₂ (Syn.shift r) (var 0) (Syn.shift z₂) ≐
          rowMatch A₁ (Syn.shift r) (var 0) (Syn.shift z₁)) := by
  have hcell_eq : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {r' z₁' z₂' i j : PTm m},
      (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r') ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift r')) ⟶
          cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift z₁')) ≐
            cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift z₂'))))) →
      (Δ ⊢[PRAAx] lt i r') → (Δ ⊢[PRAAx] lt j r') →
      (Δ ⊢[PRAAx] cellVal A₁ i j z₁' ≐ cellVal A₂ i j z₂') := by
    intro m Δ r' z₁' z₂' i j hc hi hj
    have q1 := Prf.allE i hc
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_cellVal,
      Syn.subst_var, Syn.inst_zero, shift_eq_subst, subst_up_shift_raw, subst_inst_shift_raw] at q1
    have q2 := Prf.allE j (q1.impE hi)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cellVal,
      subst_inst_shift_raw] at q2
    have h1eq : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (1 : Fin (m + 2))) = i := by
      change Syn.subst (Syn.inst j) (Syn.shift (Syn.inst i (0 : Fin (m + 1)))) = i
      rw [Syn.inst_zero]; exact Syn.subst_inst_shift j i
    have h0eq : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (0 : Fin (m + 2))) = j := by
      change Syn.subst (Syn.inst j) (var 0) = j
      simp [Syn.subst_var, Syn.inst_zero]
    simpa only [h1eq, h0eq] using q2.impE hj
  have hr2 : Γ ⊢[PRAAx] unsplitRows A₂ r r z₂ := by
    unfold unsplitRows
    ipra_enter [hi] with [hEq, hrows] using [subst_lt, subst_le, subst_rowSum, subst_rowOffDiag]
    let r1 := Syn.shift r; let z1 := Syn.shift z₁; let z2 := Syn.shift z₂; let i1 : PTm (n + 1) := var 0
    have hri := unsplitRows_at A₁ hrows hi
    let Δi := lt i1 r1 :: List.map Fm.shift Γ
    have hrs_eq : Δi ⊢[PRAAx] rowSum A₁ r1 i1 z1 ≐ rowSum A₂ r1 i1 z2 := by
      unfold rowSum vecSum
      refine sum_congr_bounded A₁ A₂ _ _ r1 ?_
      ipra_enter [hj] with [hEq, hi] using [subst_lt, subst_pairT]
      let Δr2 := lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δi
      have hEq' : Δr2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift r))) ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁)))) ≐
              cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂)))))) := by
        simpa only [Δr2, shift_eq_subst, subst_up_shift_raw] using hEq
      exact hcell_eq hEq' hi hj
    have hro_eq : Δi ⊢[PRAAx] rowOffDiag A₁ r1 i1 z1 ≐ rowOffDiag A₂ r1 i1 z2 := by
      unfold rowOffDiag vecOffDiag
      refine sum_congr_bounded (vecOffDiagBody A₁) (vecOffDiagBody A₂) _ _ r1 ?_
      ipra_enter [hj] with [hEq, hi] using [subst_lt, subst_pairT]
      let Δr2 := lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δi
      have hEq' : Δr2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift r))) ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁)))) ≐
              cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂)))))) := by
        simpa only [Δr2, shift_eq_subst, subst_up_shift_raw] using hEq
      have hp_eq : Δr2 ⊢[PRAAx] vecSum A₁ (var 0) (pairT (Syn.shift i1) (Syn.shift z1)) ≐
          vecSum A₂ (var 0) (pairT (Syn.shift i1) (Syn.shift z2)) := by
        unfold vecSum
        refine sum_congr_bounded A₁ A₂ _ _ (var 0) ?_
        ipra_enter [hl] with [hEq', hi, hj] using [subst_lt, subst_pairT]
        let Δr3 := lt (var 0) (var 1) :: List.map Fm.shift Δr2
        have hEq'' : Δr3 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift r))))) ⟶
              cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁))))) ≐
                cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂))))))) := by
          simpa only [List.map_cons, Δr3, Δr2, Δi, r1, i1, Syn.subst_var, shift_eq_subst, subst_up_shift_raw] using hEq'
        exact hcell_eq hEq'' hi (lt_of_lt_of_le hl (le_of_lt hj))
      have hc_eq := hcell_eq hEq' hi hj
      exact (vecOffDiagBody_at A₁ (var 0) _).eqTrans
        ((congrMul hp_eq hc_eq).eqTrans (vecOffDiagBody_at A₂ (var 0) _).eqSymm)
    exact .andI (le_congr (.eqRefl one) hrs_eq hri.andE₁) (hro_eq.eqSymm.eqTrans hri.andE₂)
  have hc2 : Γ ⊢[PRAAx] unsplitCols A₂ r r z₂ := by
    unfold unsplitCols
    ipra_enter [hj] with [hEq, hcols] using [subst_lt, subst_le, subst_colSum, subst_colOffDiag]
    let r1 := Syn.shift r; let z1 := Syn.shift z₁; let z2 := Syn.shift z₂; let j1 : PTm (n + 1) := var 0
    have hcj := unsplitCols_at A₁ hcols hj
    let Δj := lt j1 r1 :: List.map Fm.shift Γ
    have hcs_eq : Δj ⊢[PRAAx] colSum A₁ r1 j1 z1 ≐ colSum A₂ r1 j1 z2 := by
      unfold colSum vecSum
      refine sum_congr_bounded (transposeCell A₁) (transposeCell A₂) _ _ r1 ?_
      ipra_enter [hi] with [hEq, hj] using [subst_lt, subst_pairT]
      let Δc2 := lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δj
      have hEq' : Δc2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift r))) ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁)))) ≐
              cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂)))))) := by
        simpa only [Δc2, shift_eq_subst, subst_up_shift_raw] using hEq
      exact (transposeCell_at A₁ _ _ _).eqTrans ((hcell_eq hEq' hi hj).eqTrans (transposeCell_at A₂ _ _ _).eqSymm)
    have hco_eq : Δj ⊢[PRAAx] colOffDiag A₁ r1 j1 z1 ≐ colOffDiag A₂ r1 j1 z2 := by
      unfold colOffDiag vecOffDiag
      refine sum_congr_bounded (vecOffDiagBody (transposeCell A₁)) (vecOffDiagBody (transposeCell A₂)) _ _ r1 ?_
      ipra_enter [hi] with [hEq, hj] using [subst_lt, subst_pairT]
      let Δc2 := lt (var 0) (Syn.shift r1) :: List.map Fm.shift Δj
      have hEq' : Δc2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift r))) ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁)))) ≐
              cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂)))))) := by
        simpa only [Δc2, shift_eq_subst, subst_up_shift_raw] using hEq
      have hp_eq : Δc2 ⊢[PRAAx] vecSum (transposeCell A₁) (var 0) (pairT (Syn.shift j1) (Syn.shift z1)) ≐
          vecSum (transposeCell A₂) (var 0) (pairT (Syn.shift j1) (Syn.shift z2)) := by
        unfold vecSum
        refine sum_congr_bounded (transposeCell A₁) (transposeCell A₂) _ _ (var 0) ?_
        ipra_enter [hl] with [hEq', hi, hj] using [subst_lt, subst_pairT]
        let Δc3 := lt (var 0) (var 1) :: List.map Fm.shift Δc2
        have hEq'' : Δc3 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r)))) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift r))))) ⟶
              cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₁))))) ≐
                cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift z₂))))))) := by
          simpa only [List.map_cons, Δc3, Δc2, Δj, r1, j1, Syn.subst_var, shift_eq_subst, subst_up_shift_raw] using hEq'
        exact (transposeCell_at A₁ _ _ _).eqTrans
          ((hcell_eq hEq'' (lt_of_lt_of_le hl (le_of_lt hi)) hj).eqTrans (transposeCell_at A₂ _ _ _).eqSymm)
      have hce := (transposeCell_at A₁ _ _ _).eqTrans ((hcell_eq hEq' hi hj).eqTrans (transposeCell_at A₂ _ _ _).eqSymm)
      exact (vecOffDiagBody_at (transposeCell A₁) (var 0) _).eqTrans
        ((congrMul hp_eq hce).eqTrans (vecOffDiagBody_at (transposeCell A₂) (var 0) _).eqSymm)
    exact .andI (le_congr (.eqRefl one) hcs_eq hcj.andE₁) (hco_eq.eqSymm.eqTrans hcj.andE₂)
  have hrm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rowMatch A₂ (Syn.shift r) (var 0) (Syn.shift z₂) ≐ rowMatch A₁ (Syn.shift r) (var 0) (Syn.shift z₁)) := by
    ipra_enter [hi] with [hEq, hrows, hr2] using [subst_lt, subst_rowMatch]
    let r1 := Syn.shift r; let z1 := Syn.shift z₁; let z2 := Syn.shift z₂; let i1 : PTm (n + 1) := var 0
    let Δm := lt i1 r1 :: List.map Fm.shift Γ
    have hEq' : Δm ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift r))) ⟶
          cellVal A₁ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift z₁))) ≐
            cellVal A₂ (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift z₂))))) := by
      simpa only [Δm, r1, z1, z2, i1, shift_eq_subst, subst_up_shift_raw] using hEq
    have hr1i := unsplitRows_at A₁ hrows hi
    have hr2i := unsplitRows_at A₂ hr2 hi
    have hu1 := unique_nonempty_cell_of_unsplit A₁ hr1i.andE₁ hr1i.andE₂
    have hu2 := unique_nonempty_cell_of_unsplit A₂ hr2i.andE₁ hr2i.andE₂
    have j2_lt := hu2.andE₁
    have hce := hcell_eq hEq' hi j2_lt
    have hpos2 : Δm ⊢[PRAAx] le one (cellVal A₂ i1 (rowMatch A₂ r1 i1 z2) z2) :=
      le_congr (.eqRefl one) hu2.andE₂.andE₁.eqSymm hr2i.andE₁
    have hpos1 : Δm ⊢[PRAAx] le one (cellVal A₁ i1 (rowMatch A₂ r1 i1 z2) z1) :=
      le_congr (.eqRefl one) hce.eqSymm hpos2
    refine .orE (eq_or_ne (rowMatch A₂ r1 i1 z2) (rowMatch A₁ r1 i1 z1)) Prf.hyp0 ?_
    have hall := Prf.allE (rowMatch A₂ r1 i1 z2) hu1.andE₂.andE₂
    simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, 
      subst_inst2, subst_pairT, 
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, shift_eq_subst, subst_inst_shift_raw] at hall
    have h0 := (hall.wk.impE j2_lt.wk).impE Prf.hyp0
    have hpos1' : neg (rowMatch A₂ r1 i1 z2 ≐ rowMatch A₁ r1 i1 z1) :: Δm ⊢[PRAAx]
        le one (inst2 A₁ (rowMatch A₂ r1 i1 z2) (pairT i1 z1)) := by
      simpa only [cellVal, subst_inst2, subst_pairT, shift_eq_subst, subst_inst_shift_raw] using hpos1.wk
    exact .botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) h0 hpos1'))
  exact .andI hr2 (.andI hc2 hrm)

/-- Packed parameter for the Bruhat double-coset fiber
`{ U ∈ Stab(F) | K₀⁻¹ · U⁻¹ · K ∈ Stab(G) }`. -/
def doubleCosetFiberData (p N r zF zG K₀ K : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r zF)) (pairT zG (pairT K₀ K))

@[simp] theorem subst_doubleCosetFiberData {k m : ℕ} (σ : Fin k → PTm m) (p N r zF zG K₀ K : PTm k) :
    Syn.subst σ (doubleCosetFiberData p N r zF zG K₀ K) =
      doubleCosetFiberData (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ zF) (Syn.subst σ zG) (Syn.subst σ K₀) (Syn.subst σ K) := by
  simp only [doubleCosetFiberData, subst_pairT]

/-- Indicator body for `U ∈ Stab(F) ∧ K₀⁻¹ · U⁻¹ · K ∈ Stab(G)`. -/
def doubleCosetFiberBody (F G : PTm 2) : PTm 2 :=
  let U := var 0
  let z := var 1
  let p := fstT (fstT (fstT z))
  let N := sndT (fstT (fstT z))
  let r := fstT (sndT (fstT z))
  let zF := sndT (sndT (fstT z))
  let zG := fstT (sndT z)
  let K₀ := fstT (sndT (sndT z))
  let K := sndT (sndT (sndT z))
  let V := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K)
  inst2 (flagStabInd F) U (flagStabData p N r zF) *
    inst2 (flagStabInd G) V (flagStabData p N r zG)

/-- Cardinality of the Bruhat double-coset fiber `{ U ∈ Stab(F) | K₀⁻¹ · U⁻¹ · K ∈ Stab(G) }`. -/
def doubleCosetFiber (F G : PTm 2) (p N r zF zG K₀ K : PTm n) : PTm n :=
  rank (doubleCosetFiberBody F G) (size p N N) (doubleCosetFiberData p N r zF zG K₀ K)

@[simp] theorem subst_doubleCosetFiber {k m : ℕ} (σ : Fin k → PTm m) (F G : PTm 2) (p N r zF zG K₀ K : PTm k) :
    Syn.subst σ (doubleCosetFiber F G p N r zF zG K₀ K) =
      doubleCosetFiber F G (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ zF) (Syn.subst σ zG) (Syn.subst σ K₀) (Syn.subst σ K) := by
  simp only [doubleCosetFiber, rank, subst_ap2, subst_size, subst_doubleCosetFiberData]

private theorem doubleCosetFiberBody_at (F G : PTm 2) (p N r zF zG K₀ K U : PTm n) :
    Γ ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐
      inst2 (flagStabInd F) U (flagStabData p N r zF) *
        inst2 (flagStabInd G) (mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K))
          (flagStabData p N r zG) := by
  let z := doubleCosetFiberData p N r zF zG K₀ K
  have h1 : Γ ⊢[PRAAx] fstT z ≐ pairT (pairT p N) (pairT r zF) := fst_pair _ _
  have h2 : Γ ⊢[PRAAx] sndT z ≐ pairT zG (pairT K₀ K) := snd_pair _ _
  have h11 : Γ ⊢[PRAAx] fstT (fstT z) ≐ pairT p N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h12 : Γ ⊢[PRAAx] sndT (fstT z) ≐ pairT r zF := (snd_congr h1).eqTrans (snd_pair _ _)
  have h22 : Γ ⊢[PRAAx] sndT (sndT z) ≐ pairT K₀ K := (snd_congr h2).eqTrans (snd_pair _ _)
  have ep := (fst_congr h11).eqTrans (fst_pair _ _)
  have eN := (snd_congr h11).eqTrans (snd_pair _ _)
  have er := (fst_congr h12).eqTrans (fst_pair _ _)
  have ezF := (snd_congr h12).eqTrans (snd_pair _ _)
  have ezG := (fst_congr h2).eqTrans (fst_pair _ _)
  have eK₀ := (fst_congr h22).eqTrans (fst_pair _ _)
  have eK := (snd_congr h22).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![U, z] (doubleCosetFiberBody F G) ≐ _
  simp only [doubleCosetFiberBody, PTm.subst_mul, subst_inst2, subst_flagStabData,
    subst_mul, subst_frameInverse, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [ep, eN, er, ezF, ezG, eK₀, eK] using [subst_inst2, subst_flagStabData, subst_mul, subst_frameInverse]

private theorem doubleCosetFiberBody_cases (F G : PTm 2) (p N r zF zG K₀ K U : PTm n) :
    Γ ⊢[PRAAx] (inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐ zero) ⋎
      (inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐ one) := by
  have hat := doubleCosetFiberBody_at (Γ := Γ) F G p N r zF zG K₀ K U
  refine .orE (flagStabInd_cases F p N r zF U) ?_ ?_
  · exact .orI₁ (hat.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · have hG := flagStabInd_cases (Γ := (inst2 (flagStabInd F) U (flagStabData p N r zF) ≐ one) :: Γ) G p N r zG
      (mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K))
    refine .orE hG ?_ ?_
    · exact .orI₁ (hat.wk.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0))
    · exact .orI₂ (hat.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)))

private theorem doubleCosetFiberBody_eq_one_iff {F G : PTm 2} {p N r zF zG K₀ K U : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hK₀ : Γ ⊢[PRAAx] isGL p N K₀) (hK : Γ ⊢[PRAAx] isGL p N K)
    (hU_lt : Γ ⊢[PRAAx] lt U (size p N N)) :
    let V := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K)
    (Γ ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐ one) ↔
      (Γ ⊢[PRAAx] isGL p N U ⋏ preservesFlag F p N r U zF ⋏ preservesFlag G p N r V zG) := by
  intro V
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hat := doubleCosetFiberBody_at (Γ := Γ) F G p N r zF zG K₀ K U
  constructor
  · intro h1e
    have hprod1 := hat.eqSymm.eqTrans h1e
    have hF1 : Γ ⊢[PRAAx] inst2 (flagStabInd F) U (flagStabData p N r zF) ≐ one := by
      refine .orE (flagStabInd_cases F p N r zF U) ?_ Prf.hyp0
      exact .botE _ (one_ne_zero Fm.bot (hprod1.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0)))
    have hG1 : Γ ⊢[PRAAx] inst2 (flagStabInd G) V (flagStabData p N r zG) ≐ one := by
      refine .orE (flagStabInd_cases G p N r zG V) ?_ Prf.hyp0
      exact .botE _ (one_ne_zero Fm.bot (hprod1.wk.eqSymm.eqTrans (mul_eq_zero_of_right Prf.hyp0)))
    have hFU := (flagStabInd_eq_one_iff hp hF hU_lt).mp hF1
    have hV_lt := mul_lt N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K) h1
    have hGV := (flagStabInd_eq_one_iff hp hG hV_lt).mp hG1
    exact .andI hFU.andE₁ (.andI hFU.andE₂ hGV.andE₂)
  · intro h
    have hFU : Γ ⊢[PRAAx] inst2 (flagStabInd F) U (flagStabData p N r zF) ≐ one :=
      (flagStabInd_eq_one_iff hp hF hU_lt).mpr (.andI h.andE₁ h.andE₂.andE₁)
    have hV_gl : Γ ⊢[PRAAx] isGL p N V :=
      isGL_mul h2 (frameInverse_isGL h2 hK₀) (isGL_mul h2 (frameInverse_isGL h2 h.andE₁) hK)
    have hGV : Γ ⊢[PRAAx] inst2 (flagStabInd G) V (flagStabData p N r zG) ≐ one :=
      (flagStabInd_eq_one_iff hp hG hV_gl.andE₁).mpr (.andI hV_gl h.andE₂.andE₂)
    exact hat.eqTrans ((congrMul hFU hGV).eqTrans (one_mul one))

private theorem colVec_congr_mat {p N M₁ M₂ j : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] colVec p N M₁ j ≐ colVec p N M₂ j :=
  congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)

private theorem colVec_VinvPG_chain {wF wG σ σInv : PTm 2} {p N r xF xG zS zSI K Vinv PG B cG : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (h2 : Γ ⊢[PRAAx] le two p)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hNF : Γ ⊢[PRAAx] compSum wF r xF ≐ N) (hNG : Γ ⊢[PRAAx] compSum wG r xG ≐ N)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS)
    (hcG : Γ ⊢[PRAAx] lt cG N)
    (hVinvPG : Γ ⊢[PRAAx] mul p N N N Vinv PG ≐
      mul p N N N (frameInverse p N N K) (mul p N N N B (blockPermMat wF wG σInv p N r xF xG zSI))) :
    Γ ⊢[PRAAx] colVec p N (mul p N N N Vinv PG) cG ≐
      mul p N N one (frameInverse p N N K)
        (colVec p N B (blockPermColMap wF wG σInv r xF xG zSI cG)) :=
  (colVec_congr_mat hVinvPG).eqTrans
    ((colVec_mul_eq h1 hcG).eqTrans
      (mul_eq p N N one (.eqRefl _) (colVec_mul_blockPerm h2 hperm hNF hNG hmw hcG)))

private theorem cellVal_doubleCoset_all {F G : PTm 2} {p N r zF zG K₀ U V K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hU_gl : Γ ⊢[PRAAx] isGL p N U) (hK₀_gl : Γ ⊢[PRAAx] isGL p N K₀)
    (hV_gl : Γ ⊢[PRAAx] isGL p N V) (_hK : Γ ⊢[PRAAx] isGL p N K)
    (hU_F : Γ ⊢[PRAAx] preservesFlag F p N r U zF)
    (hV_G : Γ ⊢[PRAAx] preservesFlag G p N r V zG)
    (hUKV : Γ ⊢[PRAAx] mul p N N N (mul p N N N U K₀) V ≐ K) :
    let A_tbl := cellDimBody (twoFlagDimTable F (transFlag G))
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        cellVal A_tbl (var 1) (var 0) (Syn.shift (Syn.shift (twoFlagData p N zF (transFlagData p N K₀ zG)))) ≐
          cellVal A_tbl (var 1) (var 0) (Syn.shift (Syn.shift (twoFlagData p N zF (transFlagData p N K zG)))))) := by
  intro A_tbl
  ipra_enter [hi, hj] with [hp, hF, hG, hU_gl, hK₀_gl, hV_gl, hU_F, hV_G, hUKV]
    using [subst_lt, subst_cellVal, subst_twoFlagData, subst_transFlagData, subst_isFlag, subst_isGL, subst_preservesFlag, subst_mul]
  have hcd := transFlag_cellDim_doubleCoset_eq hp hF hG hU_gl hU_F hK₀_gl hV_gl hV_G hi hj
  exact hcd.eqSymm.eqTrans
    (congrInst2 (cellDimBody (twoFlagDimTable F (transFlag G))) (.eqRefl (var 0))
      (congrPairT (.eqRefl (var 1))
        (congrPairT (.eqRefl _) (congrPairT (.eqRefl _)
          (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT hUKV (.eqRefl _))))))))

/-- 7. **Bruhat double-coset characterization of unsplit matched pairs**:
for `K ∈ GL_N(𝔽_p)` and positive-step flags `(F, G)` with `w_{F,i} = w_{G, σ(i)}`, the
two-flag contingency table of `(F, K · G)` is unsplit with matching `rowMatch i = σ(i)`
if and only if `K` lies in the double coset `Stab(F) · K₀ · Stab(G)`. -/
theorem doubleCoset_iff_unsplit_match {F G σ σInv : PTm 2} {p N r zF zG zS zSI K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hposF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))))
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS))))
    (hK : Γ ⊢[PRAAx] isGL p N K) :
    let K₀ := permWitness F G σInv p N r zF zG zSI
    let A_tbl := cellDimBody (twoFlagDimTable F (transFlag G))
    let zA := twoFlagData p N zF (transFlagData p N K zG)
    (Γ ⊢[PRAAx]
      unsplitRows A_tbl r r zA ⋏
      unsplitCols A_tbl r r zA ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        rowMatch A_tbl (Syn.shift r) (var 0) (Syn.shift zA) ≐ inst2 σ (var 0) (Syn.shift zS))) ↔
    (Γ ⊢[PRAAx] neg (doubleCosetFiber F G p N r zF zG K₀ K ≐ zero)) := by
  intro K₀ A_tbl zA
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hK₀_gl := (permWitness_isGL_and_dimTable hp hF hG hperm hmatch_w).andE₁
  have hw0 := permWitness_unsplit_and_rowMatch hp hF hG hperm hposF hmatch_w
  constructor
  · intro hunsp
    refine (rank_ne_zero_iff_exB _ _ _).mpr ?_
    refine .orE (zero_or_succ r) ?_ ?_
    · -- r = 0 ⇒ N = 0 ⇒ size p N N = 1, U = unit p N works trivially
      let Δ0 := (r ≐ zero) :: Γ
      have hr0 : Δ0 ⊢[PRAAx] r ≐ zero := Prf.hyp0
      have hF0 : Δ0 ⊢[PRAAx] isFlag F p N zero zF := by
        have h : Δ0 ⊢[PRAAx] isFlag F p N r zF := hF.wk
        ipra_rw [hr0] at h using [subst_isFlag]; exact h
      have hN0 : Δ0 ⊢[PRAAx] N ≐ zero := by
        refine .orE (zero_or_succ N) Prf.hyp0 ?_
        let ΔN := (N ≐ succ (pred N)) :: Δ0
        have hpw : ΔN ⊢[PRAAx] le p (pw p N) := by
          have hpN : ΔN ⊢[PRAAx] pw p N ≐ pw p (succ (pred N)) := congrAp2 powF Prf.hyp0 (.eqRefl p)
          have hmul : ΔN ⊢[PRAAx] pw p (succ (pred N)) ≐ pw p (pred N) * p := pw_succ p (pred N)
          have hle : ΔN ⊢[PRAAx] le (one * p) (pw p (pred N) * p) := mul_le_mul_right p (pw_one_le h1.wk.wk (pred N))
          exact le_congr (one_mul p) (hpN.eqTrans hmul).eqSymm hle
        have hsz1 : ΔN ⊢[PRAAx] size p N one ≐ pw p N := by
          unfold size
          exact (congrAp2 powF (.eqRefl one) (.eqRefl _)).eqTrans (pw_one (pw p N))
        have hsz : ΔN ⊢[PRAAx] le two (size p N one) := le_congr (.eqRefl two) hsz1.eqSymm (le_trans h2.wk.wk hpw)
        exact .botE _ (one_ne_zero Fm.bot (isFlag_zero hF0.wk hsz (isFlag_top hF0.wk hsz)))
      have hsz1 : Δ0 ⊢[PRAAx] size p N N ≐ one := by
        ipra_rw [hN0] using [subst_size]; exact pw_zero _
      have hU_lt := unit_lt (Γ := Δ0) N (h1.wk (ψ := r ≐ zero))
      have hU_gl := isGL_unit (Γ := Δ0) p N (h2.wk (ψ := r ≐ zero))
      have hPF0 : Δ0 ⊢[PRAAx] preservesFlag F p N r (unit p N) zF := by
        unfold preservesFlag
        ipra_enter [hk] with [h2.wk] using [subst_le, subst_preservesSubspace, subst_pairT, subst_unit]
        exact preservesSubspace_unit h2.wk
      let V0 := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N (unit p N)) K)
      have hV0_gl := isGL_mul h2.wk (frameInverse_isGL h2.wk hK₀_gl.wk)
        (isGL_mul h2.wk (frameInverse_isGL h2.wk hU_gl) hK.wk)
      have hV0_eq : Δ0 ⊢[PRAAx] V0 ≐ unit p N :=
        (Order.eq_zero_of_lt_one (lt_congr (.eqRefl V0) hsz1 hV0_gl.andE₁)).eqTrans
          (Order.eq_zero_of_lt_one (lt_congr (.eqRefl (unit p N)) hsz1 hU_lt)).eqSymm
      have hPG0 : Δ0 ⊢[PRAAx] preservesFlag G p N r V0 zG := by
        unfold preservesFlag
        ipra_enter [hk] with [h2.wk, hV0_eq] using [subst_le, subst_preservesSubspace, subst_pairT]
        ipra_rw [hV0_eq] using [subst_preservesSubspace]
        exact preservesSubspace_unit h2.wk
      have hf1 := (doubleCosetFiberBody_eq_one_iff hp.wk hF.wk hG.wk hK₀_gl.wk hK.wk hU_lt).mpr
        (.andI hU_gl (.andI hPF0 hPG0))
      exact ex_intro (doubleCosetFiberBody F G) (Prf.impI (one_ne_zero Fm.bot (hf1.wk.eqSymm.eqTrans Prf.hyp0))) hU_lt
    · -- r ≥ 1: take B := twoFlagBasis F (K · G), U := B · L_F
      let Δs := (r ≐ succ (pred r)) :: Γ
      have hr_pos : Δs ⊢[PRAAx] le one r :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred r)))
      have hp' := hp.wk (ψ := r ≐ succ (pred r))
      have hF' := hF.wk (ψ := r ≐ succ (pred r))
      have hG' := hG.wk (ψ := r ≐ succ (pred r))
      have hperm' := hperm.wk (ψ := r ≐ succ (pred r))
      have hK' := hK.wk (ψ := r ≐ succ (pred r))
      have hK₀' := hK₀_gl.wk (ψ := r ≐ succ (pred r))
      have hmatch' := hmatch_w.wk (ψ := r ≐ succ (pred r))
      have h2' := h2.wk (ψ := r ≐ succ (pred r))
      have h1' := h1.wk (ψ := r ≐ succ (pred r))
      have hunsp' := hunsp.wk (ψ := r ≐ succ (pred r))
      have hKG' := transFlag_isFlag hp' hG' hK'
      let wF := flagStepWidth F; let wG := flagStepWidth G
      let xF := flagData p N zF; let xG := flagData p N zG
      let zKG := transFlagData p N K zG
      let PF := sndT (flagBasisIter F p N zF r); let LF := frameInverse p N N PF
      let PG := sndT (flagBasisIter G p N zG r); let LG := frameInverse p N N PG
      let W := blockPermMat wF wG σInv p N r xF xG zSI
      let B := twoFlagBasis F (transFlag G) p N r r zF zKG
      have hNF : Δs ⊢[PRAAx] compSum wF r xF ≐ N :=
        (compSum_flagStepWidth_eq_dim hp' hF' (le_refl r)).eqTrans (isFlag_dim_top hp' hF')
      have hNG : Δs ⊢[PRAAx] compSum wG r xG ≐ N :=
        (compSum_flagStepWidth_eq_dim hp' hG' (le_refl r)).eqTrans (isFlag_dim_top hp' hG')
      have hmw' : Δs ⊢[PRAAx] matchWidths wF wG σ r xF xG zS := by
        unfold matchWidths
        dsimp only [wF, wG, xF, xG]
        ipra_enter [hi] with [hmatch'] using [subst_lt, subst_inst2, subst_flagData]
        have hq := Prf.allE (var 0) hmatch'
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_flagStepWidthVal, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
        simpa only [flagStepWidthVal] using hq.impE hi
      have hWsp := blockPermMat_spec h2' hperm' hNF hNG hmw'
      have hbcF := (flagBasis_spec hp' hF').andE₂.andE₁
      have hbcG := (flagBasis_spec hp' hG').andE₂.andE₁
      have hPF_gl := isGL_of_left_inv hbcF.andE₁ hbcF.andE₂.andE₁ hbcF.andE₂.andE₂
      have hPG_gl := isGL_of_left_inv hbcG.andE₁ hbcG.andE₂.andE₁ hbcG.andE₂.andE₂
      have hLF_gl := frameInverse_isGL h2' hPF_gl
      have hBsp := twoFlagBasis_spec hp' hF' hKG'
      have hBbc := hBsp.andE₂.andE₁
      have hB_gl := isGL_of_left_inv hBbc.andE₁ hBbc.andE₂.andE₁ hBbc.andE₂.andE₂
      let U := mul p N N N B LF
      have hU_gl : Δs ⊢[PRAAx] isGL p N U := isGL_mul h2' hB_gl hLF_gl
      have hUPF : Δs ⊢[PRAAx] mul p N N N U PF ≐ B :=
        mul_right_inv_mat h2' h1' hbcF.andE₂.andE₂ hB_gl.andE₁
      have hU_pres : Δs ⊢[PRAAx] preservesFlag F p N r U zF := by
        refine preservesFlag_of_basis_cols hp' hF' hU_gl ?_
        dsimp only [U, B, LF, PF, zKG] at hUPF ⊢
        ipra_enter [hk] with [hp', h2', hF', hKG', h1', hUPF]
          using [subst_le, subst_lt, subst_fstT, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis,
            subst_transFlagData, subst_frameInverse, subst_isFlag,
            subst_colVec_local, subst_mul, subst_inst2, subst_pairT]
        ipra_enter [hc] with [hp', h2', hF', hKG', h1', hUPF, hk]
          using [subst_lt, subst_fstT, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis,
            subst_transFlagData, subst_frameInverse, subst_isFlag,
            subst_colVec_local, subst_mul, subst_inst2, subst_pairT]
        let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let r2 := Syn.shift (Syn.shift r)
        let zF2 := Syn.shift (Syn.shift zF); let zKG2 := transFlagData p2 N2 (Syn.shift (Syn.shift K)) (Syn.shift (Syn.shift zG))
        let k2 : PTm (n + 2) := var 1; let c2 : PTm (n + 2) := var 0
        let Δ2 := lt c2 (fstT (flagBasisIter F p2 N2 zF2 k2)) ::
          le k2 r2 :: List.map (Fm.shift ∘ Fm.shift) Δs
        have hrp := twoFlagBasis_row_prefix_spans hp' hF' hKG' hk
        have hfsp := flagBasis_spec_at hp' hF' hk
        have hd_eq : Δ2 ⊢[PRAAx] fstT (flagBasisIter F p2 N2 zF2 k2) ≐
            fstT (twoFlagBasisIter F (transFlag G) p2 N2 r2 zF2 zKG2 (k2 * r2)) :=
          hfsp.andE₁.eqTrans hrp.andE₁.eqSymm
        have hc_d := lt_congr (.eqRefl c2) hd_eq (Prf.hyp0 : Δ2 ⊢[PRAAx] lt c2 _)
        have hcol_eq : Δ2 ⊢[PRAAx] colVec p2 N2 (mul p2 N2 N2 N2 (mul p2 N2 N2 N2
            (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) (frameInverse p2 N2 N2 (sndT (flagBasisIter F p2 N2 zF2 r2))))
            (sndT (flagBasisIter F p2 N2 zF2 r2))) c2 ≐
            colVec p2 N2 (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) c2 := by
          unfold colVec; exact congrAp2 remF (congrAp2 quoF hUPF (.eqRefl _)) (.eqRefl _)
        have hcol_pref : Δ2 ⊢[PRAAx] colVec p2 N2 (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) c2 ≐
            colVec p2 N2 (sndT (twoFlagBasisIter F (transFlag G) p2 N2 r2 zF2 zKG2 (k2 * r2))) c2 := by
          have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
            (j := c2) (d := fstT (twoFlagBasisIter F (transFlag G) p2 N2 r2 zF2 zKG2 (k2 * r2)))
            (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) (pw_one_le h1' N2) hc_d
          exact hdp.eqSymm.eqTrans (by unfold colVec; exact congrAp2 remF (congrAp2 quoF hrp.andE₂.andE₂.andE₂.andE₂ (.eqRefl _)) (.eqRefl _))
        have hin := (spansSubspace_iff hrp.andE₂.andE₂.andE₂.andE₁ (colVec_lt p2 N2 _ c2 h1')).mpr
          (inFrameSpan_of_col_local h2' hrp.andE₂.andE₁ hrp.andE₂.andE₂.andE₁ hc_d)
        exact .impI (hin.wk.impE ((congrInst2 F (hcol_eq.wk.eqTrans hcol_pref.wk).eqSymm (.eqRefl _)).eqTrans Prf.hyp0))
      -- V_inv := K⁻¹ · U · K₀ = K⁻¹ · B · W · L_G preserves G
      let Vinv := mul p N N N (frameInverse p N N K) (mul p N N N U K₀)
      have hVinv_gl : Δs ⊢[PRAAx] isGL p N Vinv :=
        isGL_mul h2' (frameInverse_isGL h2' hK') (isGL_mul h2' hU_gl hK₀')
      have hVinvPG : Δs ⊢[PRAAx] mul p N N N Vinv PG ≐ mul p N N N (frameInverse p N N K) (mul p N N N B W) := by
        have ht1 : Δs ⊢[PRAAx] mul p N N N U K₀ ≐ mul p N N N (mul p N N N B W) LG := by
          dsimp only [U, K₀, PF, LF, PG, LG, W]
          have ha1 := mat_mul_assoc N N N N B LF (mul p N N N (mul p N N N PF W) LG) h1'
          have ha3 := mul_left_inv_mat h2' h1' hbcF.andE₂.andE₂
            (mul_lt N N N W LG h1')
          have ha4 := mat_mul_assoc N N N N PF W LG h1'
          have ha34 := (mul_eq p N N N (.eqRefl LF) ha4).eqTrans ha3
          exact ha1.eqTrans ((mul_eq p N N N (.eqRefl B) ha34).eqTrans
            (mat_mul_assoc N N N N B W LG h1').eqSymm)
        have ht2 := mul_eq p N N N (.eqRefl (frameInverse p N N K)) ht1
        have ht3 := (mat_mul_assoc N N N N (frameInverse p N N K) (mul p N N N B W) LG h1').eqSymm
        have ht4 := mul_right_inv_mat h2' h1' hbcG.andE₂.andE₂
          (mul_lt N N N (frameInverse p N N K) (mul p N N N B W) h1')
        exact (mul_eq p N N N ht2 (.eqRefl PG)).eqTrans
          ((mul_eq p N N N ht3 (.eqRefl PG)).eqTrans ht4)
      have hVinv_pres : Δs ⊢[PRAAx] preservesFlag G p N r Vinv zG := by
        refine preservesFlag_of_basis_cols hp' hG' hVinv_gl ?_
        dsimp only [Vinv, PG, B, W, zKG] at hVinvPG ⊢
        ipra_enter [hb] with [hp', hF', hG', hKG', hperm', h1', h2', hNF, hNG, hmw', hK', hr_pos, hunsp', hVinvPG]
          using [subst_le, subst_lt, subst_fstT, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis,
            subst_transFlagData, subst_frameInverse, subst_blockPermMat, subst_isFlag, subst_isGL,
            subst_isPermPair, subst_matchWidths, compSum, subst_ap2, subst_flagData,
            subst_colVec_local, subst_mul, subst_inst2, subst_pairT]
        ipra_enter [hcG] with [hp', hF', hG', hKG', hperm', h1', h2', hNF, hNG, hmw', hK', hr_pos, hunsp', hVinvPG, hb]
          using [subst_lt, subst_fstT, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis,
            subst_transFlagData, subst_frameInverse, subst_blockPermMat, subst_isFlag, subst_isGL,
            subst_isPermPair, subst_matchWidths, compSum, subst_ap2, subst_flagData,
            subst_colVec_local, subst_mul, subst_inst2, subst_pairT]
        let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let r2 := Syn.shift (Syn.shift r)
        let zF2 := Syn.shift (Syn.shift zF); let zG2 := Syn.shift (Syn.shift zG)
        let zS2 := Syn.shift (Syn.shift zS); let zSI2 := Syn.shift (Syn.shift zSI)
        let K2 := Syn.shift (Syn.shift K); let zKG2 := transFlagData p2 N2 K2 zG2
        let xF2 := flagData p2 N2 zF2; let xG2 := flagData p2 N2 zG2
        let b2 : PTm (n + 2) := var 1; let cG2 : PTm (n + 2) := var 0
        let Δ2 := lt cG2 (fstT (flagBasisIter G p2 N2 zG2 b2)) :: le b2 r2 :: List.map (Fm.shift ∘ Fm.shift) Δs
        dsimp only [xF, xG] at hNF hNG hmw'
        simp only [subst_flagData] at hNF hNG hmw'
        have hcG_N : Δ2 ⊢[PRAAx] lt cG2 N2 := by
          have hNG' : Δ2 ⊢[PRAAx] compSum (flagStepWidth G) r2 xG2 ≐ N2 := hNG
          have hmono := compSum_mono_le_local (flagStepWidth G) (x := xG2) hb
          exact lt_of_lt_of_le hcG (le_congr ((flagBasis_spec_at hp' hG' hb).andE₁.eqTrans (compSum_flagStepWidth_eq_dim hp' hG' hb).eqSymm).eqSymm hNG' hmono)
        have hboG := blockOf_lt wG (lt_congr (.eqRefl cG2) hNG.eqSymm hcG_N)
        let j2 := blockOf wG r2 xG2 cG2
        have hj_lt_b : Δ2 ⊢[PRAAx] lt j2 b2 := by
          refine .orE (lt_or_le j2 b2) Prf.hyp0 ?_
          let Δ2b := le b2 j2 :: Δ2
          have hbj : Δ2b ⊢[PRAAx] le b2 j2 := Prf.hyp0
          have hge_d : Δ2b ⊢[PRAAx] le (compSum wG b2 xG2) cG2 :=
            le_trans (compSum_mono_le_local wG hbj) hboG.wk.andE₂.andE₁
          have hlt_d : Δ2b ⊢[PRAAx] lt cG2 (compSum wG b2 xG2) :=
            lt_congr (.eqRefl cG2)
              ((flagBasis_spec_at hp'.wk hG'.wk hb.wk).andE₁.eqTrans (compSum_flagStepWidth_eq_dim hp'.wk hG'.wk hb.wk).eqSymm) hcG.wk
          exact .botE _ (lt_irrefl cG2 Fm.bot (lt_of_lt_of_le hlt_d hge_d))
        have hj_lt_r := lt_of_lt_of_le hj_lt_b hb
        have hpj := isPermPair_at hperm' hj_lt_r
        let i2 := inst2 σInv j2 zSI2
        have hi_lt_r := hpj.andE₂.andE₁
        have hσi := hpj.andE₂.andE₂.andE₂
        let c2 := blockPermColMap wF wG σInv r2 xF2 xG2 zSI2 cG2
        have hsp_c := blockPermColMap_spec hperm' hNF hNG hmw' hcG_N
        have hc_lt_N := hsp_c.andE₁
        have hboF_eq : Δ2 ⊢[PRAAx] blockOf wF r2 xF2 c2 ≐ i2 := hsp_c.andE₂.andE₁
        have hboF := blockOf_lt wF (lt_congr (.eqRefl c2) hNF.eqSymm hc_lt_N)
        have hci_lo : Δ2 ⊢[PRAAx] le (compSum wF i2 xF2) c2 :=
          le_congr (congrCompSum hboF_eq (.eqRefl xF2)) (.eqRefl c2) hboF.andE₂.andE₁
        have hci_hi : Δ2 ⊢[PRAAx] lt c2 (compSum wF i2 xF2 + inst2 wF i2 xF2) :=
          lt_congr (.eqRefl c2) (congrAdd (congrCompSum hboF_eq (.eqRefl xF2)) (congrInst2 wF hboF_eq (.eqRefl xF2)))
            (lt_congr (.eqRefl c2) (compSum_succ_eq wF _ xF2) hboF.andE₂.andE₂)
        have hr_rm := Prf.allE i2 hunsp'.andE₂.andE₂
        dsimp only [zA, zKG] at hr_rm
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rowMatch, subst_inst2,
          subst_twoFlagData, subst_transFlagData, Syn.subst_var, Syn.inst_zero,
          subst_up_shift_raw, subst_inst_shift_raw] at hr_rm
        have hrm_eq : Δ2 ⊢[PRAAx] rowMatch A_tbl r2 i2 (twoFlagData p2 N2 zF2 zKG2) ≐ j2 :=
          (hr_rm.impE hi_lt_r).eqTrans hσi
        dsimp only [A_tbl, zA, zKG] at hunsp'
        simp only [subst_twoFlagData, subst_transFlagData] at hunsp'
        have hint := unsplit_row_col_interval_eq hp' hF' hKG' hr_pos hunsp'.andE₁ hunsp'.andE₂.andE₁ hi_lt_r
        have haF_eq : Δ2 ⊢[PRAAx] rowSplitPre A_tbl i2 r2 (twoFlagData p2 N2 zF2 zKG2) ≐ compSum wF i2 xF2 :=
          (compSum_twoFlag_eq_iter hp' hF' hKG' hr_pos (Common.mul_le_mul (le_of_lt hi_lt_r) (le_refl r2))).eqTrans
            ((twoFlagBasis_row_prefix_spans hp' hF' hKG' (le_of_lt hi_lt_r)).andE₁.eqTrans
              (compSum_flagStepWidth_eq_dim hp' hF' (le_of_lt hi_lt_r)).eqSymm)
        have hcol_idx := Prf.allE c2 hint.andE₂.andE₂.andE₂
        simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, PTm.subst_add, subst_lt, subst_le,
          rem, subst_ap2, subst_colCellIdx, Syn.subst_var, Syn.inst_zero,
          shift_eq_subst, subst_inst_shift_raw] at hcol_idx
        have hrem_j : Δ2 ⊢[PRAAx] rem (colCellIdx F (transFlag G) p2 N2 r2 r2 zF2 zKG2 c2) r2 ≐ j2 :=
          ((hcol_idx.impE hc_lt_N).andE₂.impE
            (.andI (le_congr haF_eq.eqSymm (.eqRefl c2) hci_lo)
              (lt_congr (.eqRefl c2) (congrAdd haF_eq.eqSymm (flagStepWidth_at_eq F p2 N2 zF2 i2).eqSymm) hci_hi))).eqTrans hrm_eq
        have hcspec := colCellIdx_spec hp' hF' hKG' hc_lt_N
        have hmem_j1 := ((interInd_ne_zero_iff F (transFlag G) _ _ _).mp hcspec.andE₂.andE₂.andE₂).andE₂
        let vc := colVec p2 N2 (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) c2
        have hmem_j1' : Δ2 ⊢[PRAAx] neg (inst2 (transFlag G) vc (pairT (succ j2) zKG2) ≐ zero) := by
          have heq := congrInst2 (transFlag G) (.eqRefl vc) (congrPairT (congrSucc hrem_j) (.eqRefl zKG2))
          exact .impI (hmem_j1.wk.impE (heq.wk.eqTrans Prf.hyp0))
        have hmem_b : Δ2 ⊢[PRAAx] neg (inst2 (transFlag G) vc (pairT b2 zKG2) ≐ zero) := by
          have hs := Prf.allE vc (isFlag_le hKG' hj_lt_b hb)
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
            PTm.subst_zero, Syn.subst_var, Syn.inst_zero, shift_eq_subst, subst_inst_shift_raw] at hs
          exact (hs.impE (colVec_lt p2 N2 (twoFlagBasis F (transFlag G) p2 N2 r2 r2 zF2 zKG2) c2 h1')).impE hmem_j1'
        have hmem_G := (transFlag_mem_iff (Γ := Δ2) (F := G) (p := p2) (N := N2) (H := K2) (z := zG2) (k := b2)
          (v := vc)).mp hmem_b
        dsimp only [xF, xG] at hVinvPG
        simp only [subst_flagData] at hVinvPG
        have hcol_VPG := colVec_VinvPG_chain h1' h2' hperm' hNF hNG hmw' hcG_N hVinvPG
        exact .impI (hmem_G.wk.impE ((congrInst2 G hcol_VPG.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0))
      -- V := Vinv⁻¹ = K₀⁻¹ · U⁻¹ · K preserves G
      let V := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K)
      have hV_eq_inv : Δs ⊢[PRAAx] frameInverse p N N Vinv ≐ V := by
        dsimp only [Vinv, V]
        have hUK₀ := isGL_mul h2' hU_gl hK₀'
        have hKf := frameInverse_isGL h2' hK'
        have h1i := frameInverse_mul h2' hKf hUK₀
        have h2i := frameInverse_mul h2' hU_gl hK₀'
        have h3i := frameInverse_invol h2' hK'
        exact h1i.eqTrans ((mul_eq p N N N h2i h3i).eqTrans
          (mat_mul_assoc N N N N (frameInverse p N N K₀) (frameInverse p N N U) K h1'))
      have hV_pres : Δs ⊢[PRAAx] preservesFlag G p N r V zG := by
        have hinv := flag_stabilizer_inv hp' hG' hVinv_gl hVinv_pres
        unfold preservesFlag
        ipra_enter [hk] with [hinv, hV_eq_inv] using [subst_le, subst_preservesSubspace, subst_pairT]
        ipra_rw [hV_eq_inv.eqSymm] using [subst_preservesSubspace]
        exact preservesFlag_at hinv hk
      have hf1 := (doubleCosetFiberBody_eq_one_iff hp' hF' hG' hK₀' hK' hU_gl.andE₁).mpr
        (.andI hU_gl (.andI hU_pres hV_pres))
      exact ex_intro (doubleCosetFiberBody F G) (Prf.impI (one_ne_zero Fm.bot (hf1.wk.eqSymm.eqTrans Prf.hyp0))) hU_gl.andE₁
  · intro hne
    have hex := (rank_ne_zero_iff_exB _ _ _).mp hne
    have hw := ex_elim (doubleCosetFiberBody F G) hex
    let U := wit (doubleCosetFiberBody F G) (size p N N) (doubleCosetFiberData p N r zF zG K₀ K)
    have hU_lt := hw.andE₁
    have h1e : Γ ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐ one := by
      refine .orE (doubleCosetFiberBody_cases F G p N r zF zG K₀ K U) ?_ Prf.hyp0
      exact .botE _ (hw.andE₂.wk.impE Prf.hyp0)
    have hmem := (doubleCosetFiberBody_eq_one_iff hp hF hG hK₀_gl hK hU_lt).mp h1e
    have hU_gl := hmem.andE₁
    have hU_F := hmem.andE₂.andE₁
    let V := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K)
    have hV_G := hmem.andE₂.andE₂
    have hV_gl := isGL_mul h2 (frameInverse_isGL h2 hK₀_gl) (isGL_mul h2 (frameInverse_isGL h2 hU_gl) hK)
    have hUKV : Γ ⊢[PRAAx] mul p N N N (mul p N N N U K₀) V ≐ K := by
      dsimp only [V]
      have ha1 := (mat_mul_assoc N N N N (mul p N N N U K₀) (frameInverse p N N K₀)
        (mul p N N N (frameInverse p N N U) K) h1).eqSymm
      have ha2 := mul_right_inv_mat h2 h1 (basisChange_reverse h2 (isGL_basisChange hK₀_gl)) hU_gl.andE₁
      have ha3 := mul_left_inv_mat h2 h1 (basisChange_reverse h2 (isGL_basisChange hU_gl)) hK.andE₁
      exact ha1.eqTrans ((mul_eq p N N N ha2 (.eqRefl (mul p N N N (frameInverse p N N U) K))).eqTrans ha3)
    have hcell_eq := cellVal_doubleCoset_all hp hF hG hU_gl hK₀_gl hV_gl hK hU_F hV_G hUKV
    have htr := unsplit_and_rowMatch_congr A_tbl A_tbl hcell_eq hw0.andE₁ hw0.andE₂.andE₁
    refine .andI htr.andE₁ (.andI htr.andE₂.andE₁ ?_)
    ipra_enter [hi] with [htr.andE₂.andE₂, hw0.andE₂.andE₂] using [subst_lt, subst_rowMatch, subst_inst2, subst_twoFlagData, subst_transFlagData, subst_permWitness]
    have q1 := Prf.allE (var 0) htr.andE₂.andE₂
    have q2 := Prf.allE (var 0) hw0.andE₂.andE₂
    dsimp only [A_tbl, K₀] at q1
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rowMatch, subst_inst2,
      subst_twoFlagData, subst_transFlagData, subst_permWitness,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at q1 q2
    dsimp only [A_tbl, zA]
    simp only [subst_twoFlagData, subst_transFlagData]
    exact (q1.impE hi).eqTrans (q2.impE hi)

private theorem doubleCoset_fiber_card_of_witness {F G : PTm 2} {p N r zF zG K₀ K U₀ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hK₀ : Γ ⊢[PRAAx] isGL p N K₀) (hK : Γ ⊢[PRAAx] isGL p N K)
    (hU₀_gl : Γ ⊢[PRAAx] isGL p N U₀)
    (hU₀_F : Γ ⊢[PRAAx] preservesFlag F p N r U₀ zF)
    (hV₀_G : Γ ⊢[PRAAx] preservesFlag G p N r
      (mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U₀) K)) zG) :
    Γ ⊢[PRAAx] doubleCosetFiber F G p N r zF zG K₀ K ≐
      rank (twoFlagJointStabInd F (transFlag G)) (size p N N)
        (twoFlagJointStabData p N r r zF (transFlagData p N K zG)) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  have hU₀inv_gl := frameInverse_isGL h2 hU₀_gl
  have hU₀inv_F := flag_stabilizer_inv hp hF hU₀_gl hU₀_F
  have hKG := transFlag_isFlag hp hG hK
  let encB : PTm 2 := mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))
  let decB : PTm 2 := mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))
  let uP := pairT (pairT p N) (frameInverse p N N U₀)
  let vP := pairT (pairT p N) U₀
  have hmul_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' A' X' : PTm m),
      Δ ⊢[PRAAx] inst2 encB X' (pairT (pairT p' N') A') ≐ mul p' N' N' N' X' A' := by
    intro m Δ p' N' A' X'
    let z := pairT (pairT p' N') A'
    have h1z : Δ ⊢[PRAAx] fstT z ≐ pairT p' N' := fst_pair _ _
    have h2z : Δ ⊢[PRAAx] sndT z ≐ A' := snd_pair _ _
    change Δ ⊢[PRAAx] Syn.subst ![X', z] encB ≐ _
    simp only [encB, subst_mul, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [(fst_congr h1z).eqTrans (fst_pair _ _), (snd_congr h1z).eqTrans (snd_pair _ _), h2z] using [subst_mul]
  refine rank_eq_via (F := encB) (G := decB) (u := uP) (v := vP) ?_ ?_
  · unfold retractsVia
    dsimp only [uP, vP]
    ipra_enter [hU_lt, hne_U] with [hp, h2, h1, hF, hG, hK₀, hK, hKG, hU₀_gl, hU₀_F, hV₀_G, hU₀inv_gl, hU₀inv_F]
      using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_doubleCosetFiberData, subst_twoFlagJointStabData,
        subst_transFlagData, subst_isFlag, subst_isGL, subst_preservesFlag, subst_frameInverse, subst_mul]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let K₀1 := Syn.shift K₀; let K1 := Syn.shift K
    let U1 : PTm (n + 1) := var 0; let U01 := Syn.shift U₀; let U0i1 := frameInverse p1 N1 N1 U01
    let X1 := mul p1 N1 N1 N1 U1 U0i1
    let ΔU := neg (inst2 (doubleCosetFiberBody F G) U1 (doubleCosetFiberData p1 N1 r1 zF1 zG1 K₀1 K1) ≐ zero) ::
      lt U1 (size p1 N1 N1) :: List.map Fm.shift Γ
    have hU1 : ΔU ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U1 (doubleCosetFiberData p1 N1 r1 zF1 zG1 K₀1 K1) ≐ one :=
      .orE (doubleCosetFiberBody_cases F G p1 N1 r1 zF1 zG1 K₀1 K1 U1) (.botE _ (hne_U.wk.impE Prf.hyp0)) Prf.hyp0
    have hmU := (doubleCosetFiberBody_eq_one_iff hp hF hG hK₀ hK hU_lt).mp hU1
    have hX_gl := isGL_mul h2 hmU.andE₁ hU₀inv_gl
    have hX_F := flag_stabilizer_mul hp hF hmU.andE₂.andE₁ hU₀inv_F
    -- X = (U · K₀ · V₀) · ... ⇒ K⁻¹ · X · K = V⁻¹ · V₀ ∈ Stab(G)
    have hconj_eq : ΔU ⊢[PRAAx] conjugate p1 N1 (frameInverse p1 N1 N1 K1) K1 X1 ≐
        mul p1 N1 N1 N1 (frameInverse p1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U1) K1)))
          (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U01) K1)) := by
      let V1 := mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U1) K1)
      have hV1inv : ΔU ⊢[PRAAx] frameInverse p1 N1 N1 V1 ≐
          mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) (mul p1 N1 N1 N1 U1 K₀1) := by
        have hUK := isGL_mul h2 (frameInverse_isGL h2 hmU.andE₁) hK
        have h1i := frameInverse_mul h2 (frameInverse_isGL h2 hK₀) hUK
        have h2i := frameInverse_mul h2 (frameInverse_isGL h2 hmU.andE₁) hK
        exact h1i.eqTrans ((mul_eq p1 N1 N1 N1 h2i (frameInverse_invol h2 hK₀)).eqTrans
          ((mul_eq p1 N1 N1 N1 (mul_eq p1 N1 N1 N1 (.eqRefl _) (frameInverse_invol h2 hmU.andE₁)) (.eqRefl K₀1)).eqTrans
            (mat_mul_assoc N1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1 K₀1 h1)))
      unfold conjugate
      have hL : ΔU ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) X1) K1 ≐
          mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1) (mul p1 N1 N1 N1 U0i1 K1) :=
        (mul_eq p1 N1 N1 N1 (mat_mul_assoc N1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1 U0i1 h1).eqSymm (.eqRefl K1)).eqTrans
          (mat_mul_assoc N1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1) U0i1 K1 h1)
      have hR : ΔU ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) (mul p1 N1 N1 N1 U1 K₀1))
          (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)) ≐
          mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1) (mul p1 N1 N1 N1 U0i1 K1) := by
        have ha := mat_mul_assoc N1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1 K₀1 h1
        have hb := mul_right_inv_mat h2 h1 (basisChange_reverse h2 (isGL_basisChange hK₀))
          (mul_lt N1 N1 N1 (frameInverse p1 N1 N1 K1) U1 h1)
        have hc := (mat_mul_assoc N1 N1 N1 N1
          (mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) U1) K₀1)
          (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1) h1).eqSymm
        exact (mul_eq p1 N1 N1 N1 ha.eqSymm (.eqRefl (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)))).eqTrans
          (hc.eqTrans (mul_eq p1 N1 N1 N1 hb (.eqRefl (mul p1 N1 N1 N1 U0i1 K1))))
      have hV1r : ΔU ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K1) (mul p1 N1 N1 N1 U1 K₀1))
          (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)) ≐
          mul p1 N1 N1 N1 (frameInverse p1 N1 N1 V1)
            (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)) :=
        mul_eq p1 N1 N1 N1 hV1inv.eqSymm (.eqRefl (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)))
      exact hL.eqTrans (hR.eqSymm.eqTrans hV1r)
    let V1 := mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U1) K1)
    let V0 := mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1)
    have hV1_gl : ΔU ⊢[PRAAx] isGL p1 N1 V1 :=
      isGL_mul h2 (frameInverse_isGL h2 hK₀) (isGL_mul h2 (frameInverse_isGL h2 hmU.andE₁) hK)
    have hV1inv_G : ΔU ⊢[PRAAx] preservesFlag G p1 N1 r1 (frameInverse p1 N1 N1 V1) zG1 :=
      flag_stabilizer_inv hp hG hV1_gl hmU.andE₂.andE₂
    have hconj_G : ΔU ⊢[PRAAx] preservesFlag G p1 N1 r1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 V1) V0) zG1 :=
      flag_stabilizer_mul hp hG hV1inv_G hV₀_G
    have hconj_eq' : ΔU ⊢[PRAAx] mul p1 N1 N1 N1 (frameInverse p1 N1 N1 V1) V0 ≐
        conjugate p1 N1 (frameInverse p1 N1 N1 K1) K1 X1 := hconj_eq.eqSymm
    have hX_KG : ΔU ⊢[PRAAx] preservesFlag (transFlag G) p1 N1 r1 X1 (transFlagData p1 N1 K1 zG1) :=
      (transFlag_preserves_iff hp hG hK hX_gl.andE₁).mpr
        (preservesFlag_congr_mat (A₁ := mul p1 N1 N1 N1 (frameInverse p1 N1 N1 V1) V0)
          (A₂ := conjugate p1 N1 (frameInverse p1 N1 N1 K1) K1 X1) hconj_eq' hconj_G)
    have hjt1 : ΔU ⊢[PRAAx] inst2 (twoFlagJointStabInd F (transFlag G)) X1
        (twoFlagJointStabData p1 N1 r1 r1 zF1 (transFlagData p1 N1 K1 zG1)) ≐ one :=
      (twoFlagJointStabInd_eq_one_iff hp hF hKG hX_gl.andE₁).mpr (.andI hX_gl (.andI hX_F hX_KG))
    have he := hmul_at (Δ := ΔU) p1 N1 U0i1 U1
    refine .andI (lt_congr he.eqSymm (.eqRefl _) hX_gl.andE₁) (.andI ?_ ?_)
    · exact .impI (one_ne_zero Fm.bot (hjt1.wk.eqSymm.eqTrans ((congrInst2 _ he.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)))
    · exact (congrInst2 decB he (.eqRefl _)).eqTrans
        ((hmul_at (Δ := ΔU) p1 N1 U01 X1).eqTrans (mul_right_inv_mat h2 h1 (frameInverse_spec hU₀_gl.andE₂).andE₂ hU_lt))
  · unfold retractsVia
    dsimp only [uP, vP]
    ipra_enter [hX_lt, hne_X] with [hp, h2, h1, hF, hG, hK₀, hK, hKG, hU₀_gl, hU₀_F, hV₀_G]
      using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_doubleCosetFiberData, subst_twoFlagJointStabData,
        subst_transFlagData, subst_isFlag, subst_isGL, subst_preservesFlag, subst_frameInverse, subst_mul]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let K₀1 := Syn.shift K₀; let K1 := Syn.shift K
    let X1 : PTm (n + 1) := var 0; let U01 := Syn.shift U₀; let U0i1 := frameInverse p1 N1 N1 U01
    let U1 := mul p1 N1 N1 N1 X1 U01
    let ΔX := neg (inst2 (twoFlagJointStabInd F (transFlag G)) X1
        (twoFlagJointStabData p1 N1 r1 r1 zF1 (transFlagData p1 N1 K1 zG1)) ≐ zero) ::
      lt X1 (size p1 N1 N1) :: List.map Fm.shift Γ
    have hjt1 : ΔX ⊢[PRAAx] inst2 (twoFlagJointStabInd F (transFlag G)) X1
        (twoFlagJointStabData p1 N1 r1 r1 zF1 (transFlagData p1 N1 K1 zG1)) ≐ one :=
      .orE (twoFlagJointStabInd_cases F (transFlag G) p1 N1 r1 r1 zF1 (transFlagData p1 N1 K1 zG1) X1)
        (.botE _ (hne_X.wk.impE Prf.hyp0)) Prf.hyp0
    have hX := (twoFlagJointStabInd_eq_one_iff hp hF hKG hX_lt).mp hjt1
    have hU_gl := isGL_mul h2 hX.andE₁ hU₀_gl
    have hU_F := flag_stabilizer_mul hp hF hX.andE₂.andE₁ hU₀_F
    have hV_eq : ΔX ⊢[PRAAx] mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U1) K1) ≐
        mul p1 N1 N1 N1 (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 U0i1 K1))
          (conjugate p1 N1 (frameInverse p1 N1 N1 K1) K1 (frameInverse p1 N1 N1 X1)) := by
      unfold conjugate
      let K0i := frameInverse p1 N1 N1 K₀1
      let K1i := frameInverse p1 N1 N1 K1
      let X1i := frameInverse p1 N1 N1 X1
      have hUi : ΔX ⊢[PRAAx] frameInverse p1 N1 N1 U1 ≐ mul p1 N1 N1 N1 U0i1 X1i :=
        frameInverse_mul h2 hX.andE₁ hU₀_gl
      have h1e := mul_eq p1 N1 N1 N1 (.eqRefl K0i) (mul_eq p1 N1 N1 N1 hUi (.eqRefl K1))
      have h2e := mul_eq p1 N1 N1 N1 (.eqRefl K0i) (mat_mul_assoc N1 N1 N1 N1 U0i1 X1i K1 h1)
      have h3e := (mat_mul_assoc N1 N1 N1 N1 K0i U0i1 (mul p1 N1 N1 N1 X1i K1) h1).eqSymm
      have hKKi : ΔX ⊢[PRAAx] mul p1 N1 N1 N1 K1 (mul p1 N1 N1 N1 K1i X1i) ≐ X1i :=
        mul_left_inv_mat h2 h1 (basisChange_reverse h2 (isGL_basisChange hK)) (frameInverse_isGL h2 hX.andE₁).andE₁
      have hmidR : ΔX ⊢[PRAAx] mul p1 N1 N1 N1 K1 (mul p1 N1 N1 N1 (mul p1 N1 N1 N1 K1i X1i) K1) ≐
          mul p1 N1 N1 N1 X1i K1 :=
        (mat_mul_assoc N1 N1 N1 N1 K1 (mul p1 N1 N1 N1 K1i X1i) K1 h1).eqSymm.eqTrans
          (mul_eq p1 N1 N1 N1 hKKi (.eqRefl K1))
      have hRa := mat_mul_assoc N1 N1 N1 N1 (mul p1 N1 N1 N1 K0i U0i1) K1
        (mul p1 N1 N1 N1 (mul p1 N1 N1 N1 K1i X1i) K1) h1
      have hR := hRa.eqTrans (mul_eq p1 N1 N1 N1 (.eqRefl (mul p1 N1 N1 N1 K0i U0i1)) hmidR)
      have hR2 := mul_eq p1 N1 N1 N1 (mat_mul_assoc N1 N1 N1 N1 K0i U0i1 K1 h1)
        (.eqRefl (mul p1 N1 N1 N1 (mul p1 N1 N1 N1 K1i X1i) K1))
      exact h1e.eqTrans (h2e.eqTrans (h3e.eqTrans (hR.eqSymm.eqTrans hR2)))
    have hXinv_KG := flag_stabilizer_inv hp hKG hX.andE₁ hX.andE₂.andE₂
    have hconj_G := (transFlag_preserves_iff hp hG hK (frameInverse_isGL h2 hX.andE₁).andE₁).mp hXinv_KG
    have hV_G : ΔX ⊢[PRAAx] preservesFlag G p1 N1 r1
        (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 U1) K1)) zG1 :=
      preservesFlag_congr_mat hV_eq.eqSymm (flag_stabilizer_mul hp hG hV₀_G hconj_G)
    have hf1 := (doubleCosetFiberBody_eq_one_iff hp hF hG hK₀ hK hU_gl.andE₁).mpr (.andI hU_gl (.andI hU_F hV_G))
    have hd := hmul_at (Δ := ΔX) p1 N1 U01 X1
    refine .andI (lt_congr hd.eqSymm (.eqRefl _) hU_gl.andE₁) (.andI ?_ ?_)
    · exact .impI (one_ne_zero Fm.bot (hf1.wk.eqSymm.eqTrans ((congrInst2 _ hd.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)))
    · exact (congrInst2 encB hd (.eqRefl _)).eqTrans
        ((hmul_at (Δ := ΔX) p1 N1 U0i1 U1).eqTrans (mul_right_inv_mat h2 h1 (basisChange_reverse h2 (isGL_basisChange hU₀_gl)) hX_lt))

/-- 8. Every nonempty Bruhat double-coset fiber has the same cardinality as the
joint stabilizer `Stab(F) ∩ Stab(K · G)`. -/
theorem doubleCoset_fiber_card {F G : PTm 2} {p N r zF zG K₀ K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hK₀ : Γ ⊢[PRAAx] isGL p N K₀) (hK : Γ ⊢[PRAAx] isGL p N K)
    (hne : Γ ⊢[PRAAx] neg (doubleCosetFiber F G p N r zF zG K₀ K ≐ zero)) :
    Γ ⊢[PRAAx] doubleCosetFiber F G p N r zF zG K₀ K ≐
      rank (twoFlagJointStabInd F (transFlag G)) (size p N N)
        (twoFlagJointStabData p N r r zF (transFlagData p N K zG)) := by
  have hex := (rank_ne_zero_iff_exB _ _ _).mp hne
  have hw := ex_elim (doubleCosetFiberBody F G) hex
  let U₀ := wit (doubleCosetFiberBody F G) (size p N N) (doubleCosetFiberData p N r zF zG K₀ K)
  have h1e : Γ ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U₀ (doubleCosetFiberData p N r zF zG K₀ K) ≐ one := by
    refine .orE (doubleCosetFiberBody_cases F G p N r zF zG K₀ K U₀) ?_ Prf.hyp0
    exact .botE _ (hw.andE₂.wk.impE Prf.hyp0)
  have hmem0 := (doubleCosetFiberBody_eq_one_iff hp hF hG hK₀ hK hw.andE₁).mp h1e
  exact doubleCoset_fiber_card_of_witness hp hF hG hK₀ hK hmem0.andE₁ hmem0.andE₂.andE₁ hmem0.andE₂.andE₂

/-- Sum body for `K ↦ doubleCosetFiber F G p N r zF zG K₀ K`. -/
def doubleCosetFiberSumData (p N r zF zG K₀ : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r zF)) (pairT zG K₀)

@[simp] theorem subst_doubleCosetFiberSumData {k m : ℕ} (σ : Fin k → PTm m) (p N r zF zG K₀ : PTm k) :
    Syn.subst σ (doubleCosetFiberSumData p N r zF zG K₀) =
      doubleCosetFiberSumData (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ zF) (Syn.subst σ zG) (Syn.subst σ K₀) := by
  simp only [doubleCosetFiberSumData, subst_pairT]

def doubleCosetFiberSumBody (F G : PTm 2) : PTm 2 :=
  let K := var 0
  let z := var 1
  let p := fstT (fstT (fstT z))
  let N := sndT (fstT (fstT z))
  let r := fstT (sndT (fstT z))
  let zF := sndT (sndT (fstT z))
  let zG := fstT (sndT z)
  let K₀ := sndT (sndT z)
  doubleCosetFiber F G p N r zF zG K₀ K

private theorem doubleCosetFiberSumBody_at (F G : PTm 2) (p N r zF zG K₀ K : PTm n) :
    Γ ⊢[PRAAx] inst2 (doubleCosetFiberSumBody F G) K (doubleCosetFiberSumData p N r zF zG K₀) ≐
      doubleCosetFiber F G p N r zF zG K₀ K := by
  let z := doubleCosetFiberSumData p N r zF zG K₀
  have h1 : Γ ⊢[PRAAx] fstT z ≐ pairT (pairT p N) (pairT r zF) := fst_pair _ _
  have h2 : Γ ⊢[PRAAx] sndT z ≐ pairT zG K₀ := snd_pair _ _
  have h11 : Γ ⊢[PRAAx] fstT (fstT z) ≐ pairT p N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h12 : Γ ⊢[PRAAx] sndT (fstT z) ≐ pairT r zF := (snd_congr h1).eqTrans (snd_pair _ _)
  have ep := (fst_congr h11).eqTrans (fst_pair _ _)
  have eN := (snd_congr h11).eqTrans (snd_pair _ _)
  have er := (fst_congr h12).eqTrans (fst_pair _ _)
  have ezF := (snd_congr h12).eqTrans (snd_pair _ _)
  have ezG := (fst_congr h2).eqTrans (fst_pair _ _)
  have eK₀ := (snd_congr h2).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![K, z] (doubleCosetFiberSumBody F G) ≐ _
  simp only [doubleCosetFiberSumBody, subst_doubleCosetFiber, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [ep, eN, er, ezF, ezG, eK₀] using [subst_doubleCosetFiber]

/-- 9. **Double-coset stabilizer sum identity**:
`∑_{K < |M_N(𝔽_p)|} |{ U ∈ Stab(F) | K₀⁻¹ U⁻¹ K ∈ Stab(G) }| = |Stab(F)| · |Stab(G)|`. -/
theorem doubleCoset_stab_sum_eq {F G : PTm 2} {p N r zF zG K₀ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (_hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hK₀ : Γ ⊢[PRAAx] isGL p N K₀) :
    Γ ⊢[PRAAx] ap2 (sumF (doubleCosetFiberSumBody F G)) (size p N N)
        (doubleCosetFiberSumData p N r zF zG K₀) ≐
      rank (flagStabInd F) (size p N N) (flagStabData p N r zF) *
        rank (flagStabInd G) (size p N N) (flagStabData p N r zG) := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  let M := size p N N
  let pairB : PTm 2 :=
    inst2 (sgB (doubleCosetFiberBody F G)) (sndT (var 0))
      (doubleCosetFiberData (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
        (fstT (sndT (var 1))) (sndT (sndT (var 1))) (fstT (var 0)))
  let zD := doubleCosetFiberSumData p N r zF zG K₀
  have hL : Γ ⊢[PRAAx] ap2 (sumF (doubleCosetFiberSumBody F G)) M zD ≐
      ap2 (sumF (swapRowSumBody pairB)) M (pairT M zD) := by
    refine sum_congr_bounded (doubleCosetFiberSumBody F G) (swapRowSumBody pairB) _ _ M ?_
    dsimp only [M, zD]
    ipra_enter [_hK] using [subst_lt, subst_size, subst_pairT, subst_doubleCosetFiberSumData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let K₀1 := Syn.shift K₀
    let K1 : PTm (n + 1) := var 0; let zD1 := doubleCosetFiberSumData p1 N1 r1 zF1 zG1 K₀1
    let ΔK := lt K1 (size p1 N1 N1) :: List.map Fm.shift Γ
    have h1r : ΔK ⊢[PRAAx] inst2 (doubleCosetFiberSumBody F G) K1 zD1 ≐
        rank (doubleCosetFiberBody F G) (size p1 N1 N1) (doubleCosetFiberData p1 N1 r1 zF1 zG1 K₀1 K1) :=
      doubleCosetFiberSumBody_at F G p1 N1 r1 zF1 zG1 K₀1 K1
    have h2r := swapRowSumBody_at (Γ := ΔK) pairB K1 (size p1 N1 N1) zD1
    have hcongr : ΔK ⊢[PRAAx] rank (doubleCosetFiberBody F G) (size p1 N1 N1)
        (doubleCosetFiberData p1 N1 r1 zF1 zG1 K₀1 K1) ≐
        ap2 (sumF (swapRowBody pairB)) (size p1 N1 N1) (pairT K1 zD1) := by
      refine sum_congr_bounded (sgB (doubleCosetFiberBody F G)) (swapRowBody pairB) _ _ (size p1 N1 N1) ?_
      ipra_enter [_hU] using [subst_lt, subst_size, subst_pairT, subst_doubleCosetFiberData, subst_doubleCosetFiberSumData]
      let U2 : PTm (n + 2) := var 0; let K2 := Syn.shift K1; let zD2 := Syn.shift zD1
      let ΔKU := lt U2 (size (Syn.shift p1) (Syn.shift N1) (Syn.shift N1)) :: List.map Fm.shift ΔK
      have ha := swapRowBody_at (Γ := ΔKU) pairB U2 K2 zD2
      have hzD2_eq : zD2 = doubleCosetFiberSumData (Syn.shift p1) (Syn.shift N1) (Syn.shift r1)
          (Syn.shift zF1) (Syn.shift zG1) (Syn.shift K₀1) := by
        dsimp only [zD2, zD1]; simp only [shift_eq_subst, subst_doubleCosetFiberSumData]
      have h1z : ΔKU ⊢[PRAAx] fstT zD2 ≐ pairT (pairT (Syn.shift p1) (Syn.shift N1)) (pairT (Syn.shift r1) (Syn.shift zF1)) := by
        rw [hzD2_eq]; exact fst_pair _ _
      have h2z : ΔKU ⊢[PRAAx] sndT zD2 ≐ pairT (Syn.shift zG1) (Syn.shift K₀1) := by
        rw [hzD2_eq]; exact snd_pair _ _
      have h11 : ΔKU ⊢[PRAAx] fstT (fstT zD2) ≐ pairT (Syn.shift p1) (Syn.shift N1) := (fst_congr h1z).eqTrans (fst_pair _ _)
      have h12 : ΔKU ⊢[PRAAx] sndT (fstT zD2) ≐ pairT (Syn.shift r1) (Syn.shift zF1) := (snd_congr h1z).eqTrans (snd_pair _ _)
      have hb : ΔKU ⊢[PRAAx] inst2 pairB (pairT K2 U2) zD2 ≐
          inst2 (sgB (doubleCosetFiberBody F G)) U2
            (doubleCosetFiberData (Syn.shift p1) (Syn.shift N1) (Syn.shift r1) (Syn.shift zF1) (Syn.shift zG1) (Syn.shift K₀1) K2) := by
        change ΔKU ⊢[PRAAx] Syn.subst ![pairT K2 U2, zD2] pairB ≐ _
        simp only [pairB, subst_inst2, subst_doubleCosetFiberData, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        ipra_rw [fst_pair K2 U2, snd_pair K2 U2,
          (fst_congr h11).eqTrans (fst_pair _ _), (snd_congr h11).eqTrans (snd_pair _ _),
          (fst_congr h12).eqTrans (fst_pair _ _), (snd_congr h12).eqTrans (snd_pair _ _),
          (fst_congr h2z).eqTrans (fst_pair _ _), (snd_congr h2z).eqTrans (snd_pair _ _)]
          using [subst_inst2, subst_doubleCosetFiberData]
      exact (ha.eqTrans hb).eqSymm
    exact h1r.eqTrans (hcongr.eqTrans h2r.eqSymm)
  have hswap := nat_sum_swap (Γ := Γ) pairB M M zD
  let Gcard := rank (flagStabInd G) M (flagStabData p N r zG)
  have houter : Γ ⊢[PRAAx] ap2 (sumF (swapOuterBody pairB)) M (pairT M zD) ≐
      ap2 (sumF (inst2 (flagStabInd F) (var 0) (fstT (var 1)) * sndT (var 1))) M
        (pairT (flagStabData p N r zF) Gcard) := by
    refine sum_congr_bounded (swapOuterBody pairB) _ _ _ M ?_
    dsimp only [M, zD, Gcard]
    ipra_enter [hU_lt] with [hp, h2, h1, hF, hK₀]
      using [subst_lt, subst_size, subst_pairT, subst_doubleCosetFiberSumData, subst_flagStabData, rank, subst_ap2]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let K₀1 := Syn.shift K₀
    let U1 : PTm (n + 1) := var 0; let M1 := size p1 N1 N1
    let zD1 := doubleCosetFiberSumData p1 N1 r1 zF1 zG1 K₀1
    let Gc1 := rank (flagStabInd G) M1 (flagStabData p1 N1 r1 zG1)
    let ΔU := lt U1 M1 :: List.map Fm.shift Γ
    have hRHS : ΔU ⊢[PRAAx] inst2 (inst2 (flagStabInd F) (var 0) (fstT (var 1)) * sndT (var 1)) U1
        (pairT (flagStabData p1 N1 r1 zF1) Gc1) ≐
        inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) * Gc1 := by
      change ΔU ⊢[PRAAx] Syn.subst ![U1, pairT (flagStabData p1 N1 r1 zF1) Gc1] _ ≐ _
      simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrMul (congrInst2 (flagStabInd F) (.eqRefl U1) (fst_pair _ _)) (snd_pair _ _)
    have hLHS := swapOuterBody_at (Γ := ΔU) pairB U1 M1 zD1
    have hinner_eval : ΔU ⊢[PRAAx] ap2 (sumF (swapInnerBody pairB)) M1 (pairT U1 zD1) ≐
        inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) * Gc1 := by
      refine .orE (flagStabInd_cases F p1 N1 r1 zF1 U1) ?_ ?_
      · let ΔU0 := (inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) ≐ zero) :: ΔU
        have hF0 : ΔU0 ⊢[PRAAx] inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) ≐ zero := Prf.hyp0
        have h0 : ΔU0 ⊢[PRAAx] ap2 (sumF (swapInnerBody pairB)) M1 (pairT U1 zD1) ≐ zero := by
          refine sum_zero_of_bounded (swapInnerBody pairB) (pairT U1 zD1) M1 ?_
          ipra_enter [_hK] with [hF0] using [subst_lt, subst_size, subst_pairT, subst_doubleCosetFiberSumData, subst_flagStabData, subst_inst2]
          let K2 : PTm (n + 2) := var 0; let U2 := Syn.shift U1; let zD2 := Syn.shift zD1
          let ΔUK := lt K2 (Syn.shift M1) :: List.map Fm.shift ΔU0
          have hzD2_eq : zD2 = doubleCosetFiberSumData (Syn.shift p1) (Syn.shift N1) (Syn.shift r1)
              (Syn.shift zF1) (Syn.shift zG1) (Syn.shift K₀1) := by
            dsimp only [zD2, zD1]; simp only [shift_eq_subst, subst_doubleCosetFiberSumData]
          have h1z : ΔUK ⊢[PRAAx] fstT zD2 ≐ pairT (pairT (Syn.shift p1) (Syn.shift N1)) (pairT (Syn.shift r1) (Syn.shift zF1)) := by
            rw [hzD2_eq]; exact fst_pair _ _
          have h2z : ΔUK ⊢[PRAAx] sndT zD2 ≐ pairT (Syn.shift zG1) (Syn.shift K₀1) := by
            rw [hzD2_eq]; exact snd_pair _ _
          have h11 : ΔUK ⊢[PRAAx] fstT (fstT zD2) ≐ pairT (Syn.shift p1) (Syn.shift N1) := (fst_congr h1z).eqTrans (fst_pair _ _)
          have h12 : ΔUK ⊢[PRAAx] sndT (fstT zD2) ≐ pairT (Syn.shift r1) (Syn.shift zF1) := (snd_congr h1z).eqTrans (snd_pair _ _)
          have hb : ΔUK ⊢[PRAAx] inst2 pairB (pairT K2 U2) zD2 ≐
              inst2 (sgB (doubleCosetFiberBody F G)) U2
                (doubleCosetFiberData (Syn.shift p1) (Syn.shift N1) (Syn.shift r1) (Syn.shift zF1) (Syn.shift zG1) (Syn.shift K₀1) K2) := by
            change ΔUK ⊢[PRAAx] Syn.subst ![pairT K2 U2, zD2] pairB ≐ _
            simp only [pairB, subst_inst2, subst_doubleCosetFiberData, subst_fstT, subst_sndT,
              Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
            ipra_rw [fst_pair K2 U2, snd_pair K2 U2,
              (fst_congr h11).eqTrans (fst_pair _ _), (snd_congr h11).eqTrans (snd_pair _ _),
              (fst_congr h12).eqTrans (fst_pair _ _), (snd_congr h12).eqTrans (snd_pair _ _),
              (fst_congr h2z).eqTrans (fst_pair _ _), (snd_congr h2z).eqTrans (snd_pair _ _)]
              using [subst_inst2, subst_doubleCosetFiberData]
          have hf0 := (doubleCosetFiberBody_at (Γ := ΔUK) F G
            (Syn.shift p1) (Syn.shift N1) (Syn.shift r1) (Syn.shift zF1) (Syn.shift zG1) (Syn.shift K₀1) K2 U2).eqTrans
            (mul_eq_zero_of_left hF0)
          exact (swapInnerBody_at (Γ := ΔUK) pairB K2 U2 zD2).eqTrans (hb.eqTrans (by rw [inst2_sgB]; exact (congrSg hf0).eqTrans sg_zero))
        exact h0.eqTrans ((congrMul hF0 (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
      · let ΔU1 := (inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) ≐ one) :: ΔU
        have hF1 : ΔU1 ⊢[PRAAx] inst2 (flagStabInd F) U1 (flagStabData p1 N1 r1 zF1) ≐ one := Prf.hyp0
        have hU_gl := ((flagStabInd_eq_one_iff hp.wk hF.wk hU_lt.wk).mp hF1).andE₁
        let UK₀ := mul p1 N1 N1 N1 U1 K₀1
        let UK₀i := mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (frameInverse p1 N1 N1 U1)
        have hUK₀_gl := isGL_mul h2.wk hU_gl hK₀.wk
        have hUK₀i_eq : ΔU1 ⊢[PRAAx] frameInverse p1 N1 N1 UK₀ ≐ UK₀i :=
          frameInverse_mul h2.wk hU_gl hK₀.wk
        let testV : PTm 2 := inst2 (flagStabInd G)
          (mul (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (sndT (var 1)) (var 0))
          (flagStabData (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))))
        have htestV_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' r' zG' A' X' : PTm m),
            Δ ⊢[PRAAx] inst2 testV X' (pairT (pairT (pairT p' N') (pairT r' zG')) A') ≐
              inst2 (flagStabInd G) (mul p' N' N' N' A' X') (flagStabData p' N' r' zG') := by
          intro m Δ p' N' r' zG' A' X'
          let w := pairT (pairT (pairT p' N') (pairT r' zG')) A'
          have hw1 : Δ ⊢[PRAAx] fstT w ≐ pairT (pairT p' N') (pairT r' zG') := fst_pair _ _
          have hw11 : Δ ⊢[PRAAx] fstT (fstT w) ≐ pairT p' N' := (fst_congr hw1).eqTrans (fst_pair _ _)
          have hw12 : Δ ⊢[PRAAx] sndT (fstT w) ≐ pairT r' zG' := (snd_congr hw1).eqTrans (snd_pair _ _)
          change Δ ⊢[PRAAx] Syn.subst ![X', w] testV ≐ _
          simp only [testV, subst_inst2, subst_mul, subst_flagStabData, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          have ep := (fst_congr hw11).eqTrans (fst_pair _ _)
          have eN := (snd_congr hw11).eqTrans (snd_pair _ _)
          have er := (fst_congr hw12).eqTrans (fst_pair _ _)
          have ezG := (snd_congr hw12).eqTrans (snd_pair _ _)
          have eA : Δ ⊢[PRAAx] sndT w ≐ A' := snd_pair _ _
          exact congrInst2 (flagStabInd G)
            (by ipra_rw [ep, eN, eA] using [subst_mul, subst_fstT, subst_sndT])
            (by ipra_rw [ep, eN, er, ezG] using [subst_flagStabData, subst_fstT, subst_sndT])
        have hswap_eq : ΔU1 ⊢[PRAAx] ap2 (sumF (swapInnerBody pairB)) M1 (pairT U1 zD1) ≐ Gc1 := by
          have hcongr_in : ΔU1 ⊢[PRAAx] ap2 (sumF (swapInnerBody pairB)) M1 (pairT U1 zD1) ≐
              rank testV M1 (pairT (pairT (pairT p1 N1) (pairT r1 zG1)) UK₀i) := by
            refine sum_congr_bounded (swapInnerBody pairB) _ _ _ M1 ?_
            ipra_enter [_hK] with [h1.wk, hF1] using [subst_lt, subst_size, subst_pairT, subst_doubleCosetFiberSumData, subst_flagStabData, subst_inst2]
            let K2 : PTm (n + 2) := var 0; let U2 := Syn.shift U1; let zD2 := Syn.shift zD1
            let p2 := Syn.shift p1; let N2 := Syn.shift N1; let r2 := Syn.shift r1; let zG2 := Syn.shift zG1
            let ΔUK := lt K2 (Syn.shift M1) :: List.map Fm.shift ΔU1
            have hzD2_eq : zD2 = doubleCosetFiberSumData p2 N2 r2 (Syn.shift zF1) zG2 (Syn.shift K₀1) := by
              dsimp only [zD2, zD1, p2, N2, r2, zG2]; simp only [shift_eq_subst, subst_doubleCosetFiberSumData]
            have h1z : ΔUK ⊢[PRAAx] fstT zD2 ≐ pairT (pairT p2 N2) (pairT r2 (Syn.shift zF1)) := by
              rw [hzD2_eq]; exact fst_pair _ _
            have h2z : ΔUK ⊢[PRAAx] sndT zD2 ≐ pairT zG2 (Syn.shift K₀1) := by
              rw [hzD2_eq]; exact snd_pair _ _
            have h11 : ΔUK ⊢[PRAAx] fstT (fstT zD2) ≐ pairT p2 N2 := (fst_congr h1z).eqTrans (fst_pair _ _)
            have h12 : ΔUK ⊢[PRAAx] sndT (fstT zD2) ≐ pairT r2 (Syn.shift zF1) := (snd_congr h1z).eqTrans (snd_pair _ _)
            have hb : ΔUK ⊢[PRAAx] inst2 pairB (pairT K2 U2) zD2 ≐
                inst2 (sgB (doubleCosetFiberBody F G)) U2
                  (doubleCosetFiberData p2 N2 r2 (Syn.shift zF1) zG2 (Syn.shift K₀1) K2) := by
              change ΔUK ⊢[PRAAx] Syn.subst ![pairT K2 U2, zD2] pairB ≐ _
              simp only [pairB, subst_inst2, subst_doubleCosetFiberData, subst_fstT, subst_sndT,
                Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
              ipra_rw [fst_pair K2 U2, snd_pair K2 U2,
                (fst_congr h11).eqTrans (fst_pair _ _), (snd_congr h11).eqTrans (snd_pair _ _),
                (fst_congr h12).eqTrans (fst_pair _ _), (snd_congr h12).eqTrans (snd_pair _ _),
                (fst_congr h2z).eqTrans (fst_pair _ _), (snd_congr h2z).eqTrans (snd_pair _ _)]
                using [subst_inst2, subst_doubleCosetFiberData, subst_fstT, subst_sndT]
            have hf1 := (doubleCosetFiberBody_at (Γ := ΔUK) F G p2 N2 r2 (Syn.shift zF1) zG2 (Syn.shift K₀1) K2 U2).eqTrans
              ((congrMul hF1 (.eqRefl _)).eqTrans (one_mul _))
            have hassoc := (mat_mul_assoc N2 N2 N2 N2 (frameInverse p2 N2 N2 (Syn.shift K₀1))
              (frameInverse p2 N2 N2 U2) K2 h1.wk).eqSymm
            have hL1 := (swapInnerBody_at (Γ := ΔUK) pairB K2 U2 zD2).eqTrans (hb.eqTrans (by
              rw [inst2_sgB]; exact congrSg (hf1.eqTrans (congrInst2 (flagStabInd G) hassoc (.eqRefl _)))))
            have hUK₀i_s : Syn.shift UK₀i =
                mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (Syn.shift K₀1)) (frameInverse p2 N2 N2 U2) := by
              dsimp only [UK₀i, p2, N2, U2]; simp only [shift_eq_subst, subst_mul, subst_frameInverse]
            have hR1 : ΔUK ⊢[PRAAx] inst2 (sgB testV) K2 (pairT (pairT (pairT p2 N2) (pairT r2 zG2)) (Syn.shift UK₀i)) ≐
                sg (inst2 (flagStabInd G) (mul p2 N2 N2 N2 (Syn.shift UK₀i) K2) (flagStabData p2 N2 r2 zG2)) := by
              rw [inst2_sgB]; exact congrSg (htestV_at p2 N2 r2 zG2 (Syn.shift UK₀i) K2)
            have hmid : ΔUK ⊢[PRAAx]
                sg (inst2 (flagStabInd G) (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (Syn.shift K₀1)) (frameInverse p2 N2 N2 U2)) K2) (flagStabData p2 N2 r2 zG2)) ≐
                sg (inst2 (flagStabInd G) (mul p2 N2 N2 N2 (Syn.shift UK₀i) K2) (flagStabData p2 N2 r2 zG2)) := by
              rw [hUK₀i_s]; exact .eqRefl _
            exact hL1.eqTrans (hmid.eqTrans hR1.eqSymm)
          let encK : PTm 2 := mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)
          have hencK_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' A' X' : PTm m),
              Δ ⊢[PRAAx] inst2 encK X' (pairT (pairT p' N') A') ≐ mul p' N' N' N' A' X' := by
            intro m Δ p' N' A' X'
            let w := pairT (pairT p' N') A'
            have h1w : Δ ⊢[PRAAx] fstT w ≐ pairT p' N' := fst_pair _ _
            have ep := (fst_congr h1w).eqTrans (fst_pair _ _)
            have eN := (snd_congr h1w).eqTrans (snd_pair _ _)
            have eA : Δ ⊢[PRAAx] sndT w ≐ A' := snd_pair _ _
            change Δ ⊢[PRAAx] Syn.subst ![X', w] encK ≐ _
            simp only [encK, subst_mul, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
            ipra_rw [ep, eN, eA] using [subst_mul, subst_fstT, subst_sndT]
          have hbij : ΔU1 ⊢[PRAAx] rank testV M1 (pairT (pairT (pairT p1 N1) (pairT r1 zG1)) UK₀i) ≐ Gc1 := by
            dsimp only [Gc1, UK₀, UK₀i] at hUK₀_gl hUK₀i_eq ⊢
            refine rank_eq_via (F := encK) (G := encK)
              (u := pairT (pairT p1 N1) (mul p1 N1 N1 N1 (frameInverse p1 N1 N1 K₀1) (frameInverse p1 N1 N1 U1)))
              (v := pairT (pairT p1 N1) (mul p1 N1 N1 N1 U1 K₀1)) ?_ ?_
            · unfold retractsVia
              ipra_enter [hK_lt, hne_K] with [h2.wk, h1.wk, hUK₀_gl, hUK₀i_eq]
                using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_flagStabData, subst_mul, subst_frameInverse, subst_isGL]
              let p2 := Syn.shift p1; let N2 := Syn.shift N1; let K2 : PTm (n + 2) := var 0
              let UK₀2 := mul p2 N2 N2 N2 (Syn.shift U1) (Syn.shift K₀1)
              let UK₀i2 := mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (Syn.shift K₀1)) (frameInverse p2 N2 N2 (Syn.shift U1))
              let ΔK2 := neg (inst2 testV K2
                (pairT (pairT (pairT p2 N2) (pairT (Syn.shift r1) (Syn.shift zG1))) UK₀i2) ≐ zero) ::
                lt K2 (Syn.shift M1) :: List.map Fm.shift ΔU1
              have hK_lt' : ΔK2 ⊢[PRAAx] lt K2 (size p2 N2 N2) := by
                have hk0 : ΔK2 ⊢[PRAAx] lt K2 (Syn.shift M1) := hK_lt
                dsimp only [M1, p2, N2, p1, N1] at hk0 ⊢
                rw [shift_eq_subst, subst_size] at hk0
                exact hk0
              have he := hencK_at (Δ := ΔK2) p2 N2 UK₀i2 K2
              have hR := htestV_at (Δ := ΔK2) p2 N2 (Syn.shift r1) (Syn.shift zG1) UK₀i2 K2
              have hml : ΔK2 ⊢[PRAAx] lt (mul p2 N2 N2 N2 UK₀i2 K2) (Syn.shift M1) := by
                have hm := mul_lt (Γ := ΔK2) N2 N2 N2 UK₀i2 K2 h1.wk
                have hsz : Syn.shift M1 = size p2 N2 N2 := by
                  dsimp only [M1, p2, N2]; rw [shift_eq_subst, subst_size]; rfl
                rw [hsz]; exact hm
              refine .andI (lt_congr he.eqSymm (.eqRefl _) hml) (.andI ?_ ?_)
              · exact .impI (hne_K.wk.impE (hR.wk.eqTrans ((congrInst2 (flagStabInd G) he.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)))
              · exact (congrInst2 encK he (.eqRefl _)).eqTrans
                  ((hencK_at (Δ := ΔK2) p2 N2 UK₀2 _).eqTrans (mul_left_inv_mat h2.wk h1.wk
                    ((mul_eq p2 N2 N2 N2 (.eqRefl _) hUK₀i_eq.eqSymm).eqTrans (basisChange_reverse h2.wk (isGL_basisChange hUK₀_gl))) hK_lt'))
            · unfold retractsVia
              ipra_enter [hV_lt, hne_V] with [h2.wk, h1.wk, hUK₀_gl, hUK₀i_eq]
                using [subst_lt, subst_size, subst_inst2, subst_pairT, subst_flagStabData, subst_mul, subst_frameInverse, subst_isGL]
              let p2 := Syn.shift p1; let N2 := Syn.shift N1; let V2 : PTm (n + 2) := var 0
              let UK₀2 := mul p2 N2 N2 N2 (Syn.shift U1) (Syn.shift K₀1)
              let UK₀i2 := mul p2 N2 N2 N2 (frameInverse p2 N2 N2 (Syn.shift K₀1)) (frameInverse p2 N2 N2 (Syn.shift U1))
              let ΔV2 := neg (inst2 (flagStabInd G) V2 (flagStabData p2 N2 (Syn.shift r1) (Syn.shift zG1)) ≐ zero) ::
                lt V2 (Syn.shift M1) :: List.map Fm.shift ΔU1
              have hV_lt' : ΔV2 ⊢[PRAAx] lt V2 (size p2 N2 N2) := by
                have hv0 : ΔV2 ⊢[PRAAx] lt V2 (Syn.shift M1) := hV_lt
                dsimp only [M1, p2, N2, p1, N1] at hv0 ⊢
                rw [shift_eq_subst, subst_size] at hv0
                exact hv0
              have hrec := mul_left_inv_mat h2.wk h1.wk
                ((mul_eq p2 N2 N2 N2 hUK₀i_eq.eqSymm (.eqRefl _)).eqTrans (frameInverse_spec hUK₀_gl.andE₂).andE₂) hV_lt'
              have he := hencK_at (Δ := ΔV2) p2 N2 UK₀2 V2
              have hR := htestV_at (Δ := ΔV2) p2 N2 (Syn.shift r1) (Syn.shift zG1) UK₀i2 (inst2 encK V2 (pairT (pairT p2 N2) UK₀2))
              have hml : ΔV2 ⊢[PRAAx] lt (mul p2 N2 N2 N2 UK₀2 V2) (Syn.shift M1) := by
                have hm := mul_lt (Γ := ΔV2) N2 N2 N2 UK₀2 V2 h1.wk
                have hsz : Syn.shift M1 = size p2 N2 N2 := by
                  dsimp only [M1, p2, N2]; rw [shift_eq_subst, subst_size]; rfl
                rw [hsz]; exact hm
              refine .andI (lt_congr he.eqSymm (.eqRefl _) hml) (.andI ?_ ?_)
              · exact .impI (hne_V.wk.impE ((congrInst2 (flagStabInd G) ((mul_eq p2 N2 N2 N2 (.eqRefl _) he.wk).eqTrans hrec.wk) (.eqRefl _)).eqSymm.eqTrans (hR.wk.eqSymm.eqTrans Prf.hyp0)))
              · exact (congrInst2 encK he (.eqRefl _)).eqTrans
                  ((hencK_at (Δ := ΔV2) p2 N2 UK₀i2 _).eqTrans hrec)
          exact hcongr_in.eqTrans hbij
        exact hswap_eq.eqTrans ((congrMul hF1 (.eqRefl Gc1)).eqTrans (one_mul Gc1)).eqSymm
    exact hLHS.eqTrans (hinner_eval.eqTrans hRHS.eqSymm)
  have hF_rank : Γ ⊢[PRAAx] ap2 (sumF (flagStabInd F)) M (flagStabData p N r zF) ≐
      rank (flagStabInd F) M (flagStabData p N r zF) := by
    refine sum_congr_bounded (flagStabInd F) (sgB (flagStabInd F)) _ _ M ?_
    ipra_enter [_hU] using [subst_lt, subst_size, subst_flagStabData]
    rw [inst2_sgB]
    refine .orE (flagStabInd_cases F (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (var 0)) ?_ ?_
    · exact Prf.hyp0.eqTrans ((congrSg Prf.hyp0).eqTrans sg_zero).eqSymm
    · exact Prf.hyp0.eqTrans ((congrSg Prf.hyp0).eqTrans (sg_succ zero)).eqSymm
  exact hL.eqTrans (hswap.eqTrans (houter.eqTrans
    ((sum_const_mul_local (Γ := Γ) (flagStabInd F) M (flagStabData p N r zF) Gcard).eqTrans
      (congrMul hF_rank (.eqRefl Gcard)))))

/-! ## Section 4 — Parabolic stabilizer permutation invariance, permuted-order pairing & pointwise order-independence (4 theorems) -/

private theorem zt_eq_ofNat_iff_eq {a b : PTm n}
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b)) : Γ ⊢[PRAAx] a ≐ b := by
  exact (add_zero a).eqSymm.eqTrans (h.eqTrans (add_zero b))

private theorem zt_ofNat_eq_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) :=
  zt_ofNat_congr h

private theorem valid_congr_args {p p' d d' H H' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hd : Γ ⊢[PRAAx] d ≐ d') (hH : Γ ⊢[PRAAx] H ≐ H')
    (hv : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] valid p' d' H' := by
  ipra_rw [hp, hd, hH] at hv using [subst_valid]
  exact hv

private theorem zb_sum_ofNat_eq (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.ofNat f).sum N x) (ZT.ofNat (ap2 (sumF f) N x)) := by
  apply ZT.derive
  rw [ZB.toZ_sum_ofNat, ZT.toZ_ofNat]

private theorem isPermPair_to_bounded {σ σInv : PTm 2} {r zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI) :
    Γ ⊢[PRAAx] boundedInto σ r r zS ⋏ boundedInto σInv r r zSI ⋏
      boundedLeftInv σ σInv r zS zSI ⋏ boundedLeftInv σInv σ r zSI zS := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · unfold boundedInto
    ipra_enter [hi] with [hperm] using [subst_lt, subst_inst2, subst_isPermPair]
    exact (isPermPair_at hperm hi).andE₁
  · unfold boundedInto
    ipra_enter [hi] with [hperm] using [subst_lt, subst_inst2, subst_isPermPair]
    exact (isPermPair_at hperm hi).andE₂.andE₁
  · unfold boundedLeftInv
    ipra_enter [hi] with [hperm] using [subst_lt, subst_inst2, subst_isPermPair]
    exact (isPermPair_at hperm hi).andE₂.andE₂.andE₁
  · unfold boundedLeftInv
    ipra_enter [hi] with [hperm] using [subst_lt, subst_inst2, subst_isPermPair]
    exact (isPermPair_at hperm hi).andE₂.andE₂.andE₂

private theorem isPermPair_to_embeds {σ σInv : PTm 2} {r zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI) :
    Γ ⊢[PRAAx] embeds (fstB σ) (sndB σInv) r r (pairT zS zSI) := by
  unfold embeds
  ipra_enter [hi] with [hperm] using [subst_lt, subst_inst2, subst_pairT, subst_isPermPair]
  have hp := isPermPair_at hperm hi
  have hf : lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ ⊢[PRAAx]
      inst2 (fstB σ) (var 0) (pairT (Syn.shift zS) (Syn.shift zSI)) ≐
      inst2 σ (var 0) (Syn.shift zS) := by
    rw [inst2_fstB]; exact congrInst2 σ (.eqRefl _) (fst_pair _ _)
  have hg : lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ ⊢[PRAAx]
      inst2 (sndB σInv)
        (inst2 (fstB σ) (var 0) (pairT (Syn.shift zS) (Syn.shift zSI)))
        (pairT (Syn.shift zS) (Syn.shift zSI)) ≐
      inst2 σInv (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zSI) := by
    rw [inst2_sndB]; exact congrInst2 σInv hf (snd_pair _ _)
  exact .andI (lt_congr hf.eqSymm (.eqRefl _) hp.andE₁) (hg.eqTrans hp.andE₂.andE₂.andE₁)

private theorem natProd_reindex_bij {f g σ σInv : PTm 2} {r xf xg zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmatch : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 f (var 0) (Syn.shift xf) ≐ inst2 g (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift xg))) :
    Γ ⊢[PRAAx] ap2 (prodF f) r xf ≐ ap2 (prodF g) r xg := by
  have hb := isPermPair_to_bounded hperm
  let gf : PTm 2 := inst2 g (inst2 σ (var 0) (fstT (var 1))) (sndT (var 1))
  have hcomp_eq : compZB (ZB.ofNat g) σ = ZB.ofNat gf := by
    dsimp only [compZB, ZB.ofNat, gf]
    congr 1
    change Syn.subst ![inst2 σ (var 0) (fstT (var 1)), sndT (var 1)] (zero : PTm 2) = zero
    simp only [PTm.subst_zero]
  have hzr := zprod_reindex_bij (ZB.ofNat g) σ σInv (xf := xg)
    hb.andE₁ hb.andE₂.andE₁ hb.andE₂.andE₂.andE₁ hb.andE₂.andE₂.andE₂
  rw [hcomp_eq] at hzr
  have hL := zprod_ofNat_eq_prod (Γ := Γ) gf r (pairT zS xg)
  have hR := zprod_ofNat_eq_prod (Γ := Γ) g r xg
  have hpg : Γ ⊢[PRAAx] ap2 (prodF gf) r (pairT zS xg) ≐ ap2 (prodF g) r xg :=
    zt_eq_ofNat_iff_eq (zt_eq_trans (zt_eq_symm hL) (zt_eq_trans hzr hR))
  refine (prod_congr_bounded f gf xf (pairT zS xg) r ?_).eqTrans hpg
  ipra_enter [hi] with [hmatch] using [subst_lt, subst_inst2, subst_pairT]
  have hm := Prf.allE (var 0) hmatch
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw] at hm
  have hgf_at : lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ ⊢[PRAAx]
      inst2 gf (var 0) (pairT (Syn.shift zS) (Syn.shift xg)) ≐
      inst2 g (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift xg) := by
    change _ ⊢[PRAAx] Syn.subst ![var 0, pairT (Syn.shift zS) (Syn.shift xg)] gf ≐ _
    simp only [gf, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrInst2 g (congrInst2 σ (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)
  exact (hm.impE hi).eqTrans hgf_at.eqSymm

private theorem natSum_reindex_bij {f g σ σInv : PTm 2} {r xf xg zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmatch : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 f (var 0) (Syn.shift xf) ≐ inst2 g (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift xg))) :
    Γ ⊢[PRAAx] ap2 (sumF f) r xf ≐ ap2 (sumF g) r xg := by
  have hss := signed_sum (f := ZB.ofNat f) (g := ZB.ofNat g) (x := xf) (y := xg) (isPermPair_to_embeds hperm) (by
    ipra_enter [hi] with [hmatch] using [subst_lt, subst_inst2, subst_pairT, ZT.subst_eq, ZB.subst_val]
    have hm := Prf.allE (var 0) hmatch
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hm
    have hf1 : lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ ⊢[PRAAx]
        inst2 (fstB σ) (var 0) (pairT (Syn.shift zS) (Syn.shift zSI)) ≐
        inst2 σ (var 0) (Syn.shift zS) := by
      rw [inst2_fstB]; exact congrInst2 σ (.eqRefl _) (fst_pair _ _)
    apply ZT.derive
    have hvf : ∀ (h : PTm 2) (i y : PTm (n + 1)),
        ZT.toZ (lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ) ((ZB.ofNat h).val i y) =
          ZT.toZ (lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ) (ZT.ofNat (inst2 h i y)) := by
      intro h i y; simp only [ZB.val, ZB.ofNat, ZT.ofNat, ZT.toZ, inst2, PTm.subst_zero]
    dsimp only [Syn.shift] at hvf hf1 ⊢
    rw [hvf, hvf, ZT.toZ_ofNat, ZT.toZ_ofNat,
      natEq ((hm.impE hi).eqTrans (congrInst2 g hf1.eqSymm (.eqRefl _)))] )
  exact zt_eq_ofNat_iff_eq
    (zt_eq_trans (zt_eq_symm (zb_sum_ofNat_eq f r xf)) (zt_eq_trans hss (zb_sum_ofNat_eq g r xg)))

private theorem compProdStaircase_one_le (w : PTm 2) {Q r x : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (compProdStaircase w Q r x) := by
  unfold compProdStaircase
  refine prod_one_le_bounded (compStairBody w) (pairT Q x) r ?_
  ipra_enter [_hi] with [hQ] using [subst_lt, subst_le, subst_pairT]
  exact le_congr (.eqRefl one) (compStairBody_at w (Syn.shift Q) (Syn.shift x) (var 0)).eqSymm
    (square (Syn.shift Q) _ hQ).andE₁

private theorem clearFactor_congr_width {wF wG : PTm 2} {p xF xG i j : PTm n}
    (hw : Γ ⊢[PRAAx] inst2 wF i xF ≐ inst2 wG j xG) :
    Γ ⊢[PRAAx] inst2 (clearFactor wF) i (pairT p xF) ≐ inst2 (clearFactor wG) j (pairT p xG) := by
  refine .orE (zero_or_succ (inst2 wF i xF)) ?_ ?_
  · have h0F : (inst2 wF i xF ≐ zero) :: Γ ⊢[PRAAx] inst2 wF i xF ≐ zero := Prf.hyp0
    have h0G := hw.wk.eqSymm.eqTrans h0F
    exact (clearFactor_at_zero wF h0F).eqTrans (clearFactor_at_zero wG h0G).eqSymm
  · let Δs := (inst2 wF i xF ≐ succ (pred (inst2 wF i xF))) :: Γ
    have h1F : Δs ⊢[PRAAx] le one (inst2 wF i xF) :=
      le_congr (.eqRefl one) (Prf.hyp0 : Δs ⊢[PRAAx] inst2 wF i xF ≐ succ (pred (inst2 wF i xF))).eqSymm
        (succ_le_succ (zero_le _))
    have h1G : Δs ⊢[PRAAx] le one (inst2 wG j xG) := le_congr (.eqRefl one) hw.wk h1F
    have hp : Δs ⊢[PRAAx] monus (pw p (inst2 wF i xF)) one ≐ monus (pw p (inst2 wG j xG)) one := by
      have hw' : Δs ⊢[PRAAx] inst2 wF i xF ≐ inst2 wG j xG := hw.wk
      ipra_rw [hw']
    exact (clearFactor_at_pos wF h1F).eqTrans (hp.eqTrans (clearFactor_at_pos wG h1G).eqSymm)

private theorem clearFactor_prod_perm_eq {wF wG σ σInv : PTm 2} {p r xF xG zS zSI : PTm n}
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS) :
    Γ ⊢[PRAAx] ap2 (prodF (clearFactor wF)) r (pairT p xF) ≐
      ap2 (prodF (clearFactor wG)) r (pairT p xG) := by
  refine natProd_reindex_bij hperm ?_
  ipra_enter [hi] with [hmw] using [subst_lt, subst_inst2, subst_pairT, subst_matchWidths]
  exact clearFactor_congr_width (matchWidths_at hmw hi)

private theorem clearFactor_prod_one_le (w : PTm 2) {p r x : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (ap2 (prodF (clearFactor w)) r (pairT p x)) := by
  refine prod_one_le_bounded (clearFactor w) (pairT p x) r ?_
  ipra_enter [_hi] with [hp] using [subst_lt, subst_le, subst_pairT]
  let p1 := Syn.shift p; let x1 := Syn.shift x; let i1 : PTm (n + 1) := var 0
  let Δ0 := lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ
  refine .orE (zero_or_succ (inst2 w i1 x1)) ?_ ?_
  · exact le_congr (.eqRefl one) (clearFactor_at_zero w Prf.hyp0).eqSymm (le_refl one)
  · let Δs := (inst2 w i1 x1 ≐ succ (pred (inst2 w i1 x1))) :: Δ0
    have hpos : Δs ⊢[PRAAx] le one (inst2 w i1 x1) :=
      le_congr (.eqRefl one) (Prf.hyp0 : Δs ⊢[PRAAx] inst2 w i1 x1 ≐ succ (pred (inst2 w i1 x1))).eqSymm
        (succ_le_succ (zero_le _))
    have hpw2 : Δs ⊢[PRAAx] le two (pw p1 (inst2 w i1 x1)) := by
      have h1 : Δs ⊢[PRAAx] le one (pw p1 (pred (inst2 w i1 x1))) :=
        pw_one_le (le_trans Common.one_le_two (hp.wk : Δs ⊢[PRAAx] le two p1)) (pred (inst2 w i1 x1))
      have h2 := Common.mul_le_mul (hp.wk : Δs ⊢[PRAAx] le two p1) h1
      have h21 : Δs ⊢[PRAAx] two * one ≐ two := by ipra_ring
      have h3 := le_congr h21 (pw_succ p1 (pred (inst2 w i1 x1))).eqSymm
        (le_congr (.eqRefl _) (mul_comm _ _) h2)
      have heq : Δs ⊢[PRAAx] pw p1 (succ (pred (inst2 w i1 x1))) ≐ pw p1 (inst2 w i1 x1) := by
        have h0 : Δs ⊢[PRAAx] succ (pred (inst2 w i1 x1)) ≐ inst2 w i1 x1 :=
          (Prf.hyp0 : Δs ⊢[PRAAx] inst2 w i1 x1 ≐ succ (pred (inst2 w i1 x1))).eqSymm
        ipra_rw [h0]
      exact le_congr (.eqRefl two) heq h3
    have hm1 : Δs ⊢[PRAAx] le one (monus (pw p1 (inst2 w i1 x1)) one) := by
      have hd := eq_add_of_le hpw2
      have h2_eq : Δs ⊢[PRAAx] two ≐ one + one := by
        dsimp only [two, one]
        exact ((add_succ (succ zero) zero).eqTrans (congrSucc (add_zero (succ zero)))).eqSymm
      have h2s : Δs ⊢[PRAAx] pw p1 (inst2 w i1 x1) ≐ one + (one + monus (pw p1 (inst2 w i1 x1)) two) :=
        hd.eqTrans ((congrAdd h2_eq (.eqRefl _)).eqTrans (add_assoc one one _))
      have he1 : Δs ⊢[PRAAx] pw p1 (inst2 w i1 x1) ≐ (one + monus (pw p1 (inst2 w i1 x1)) two) + one :=
        h2s.eqTrans (add_comm one _)
      have hstep : Δs ⊢[PRAAx] le (one + monus (pw p1 (inst2 w i1 x1)) two)
          (monus (pw p1 (inst2 w i1 x1)) one) := by
        have hmeq : Δs ⊢[PRAAx] monus (pw p1 (inst2 w i1 x1)) one ≐ one + monus (pw p1 (inst2 w i1 x1)) two :=
          (congrMonus he1 (.eqRefl one)).eqTrans (add_monus _ one)
        exact le_of_eq_add (hmeq.eqTrans (add_zero _).eqSymm)
      exact le_trans (le_add_right one _) hstep
    exact le_congr (.eqRefl one) (clearFactor_at_pos w hpos).eqSymm hm1

private theorem doubleCosetFiber_eq_zero_of_not_gl {F G : PTm 2} {p N r zF zG K₀ K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hK₀ : Γ ⊢[PRAAx] isGL p N K₀)
    (hK_lt : Γ ⊢[PRAAx] lt K (size p N N))
    (hK0 : Γ ⊢[PRAAx] frameTest p N N K ≐ zero) :
    Γ ⊢[PRAAx] doubleCosetFiber F G p N r zF zG K₀ K ≐ zero := by
  have h2 := hp.andE₁
  have h1 := le_trans Common.one_le_two h2
  refine .orE (zero_or_succ (doubleCosetFiber F G p N r zF zG K₀ K)) Prf.hyp0 ?_
  let Δ := (doubleCosetFiber F G p N r zF zG K₀ K ≐ succ (pred (doubleCosetFiber F G p N r zF zG K₀ K))) :: Γ
  have h2d : Δ ⊢[PRAAx] le two p := h2.wk
  have h1d : Δ ⊢[PRAAx] le one p := h1.wk
  have hK₀d : Δ ⊢[PRAAx] isGL p N K₀ := hK₀.wk
  have hne : Δ ⊢[PRAAx] neg (doubleCosetFiber F G p N r zF zG K₀ K ≐ zero) :=
    .impI (succ_ne_zero (Prf.hyp0.wk.eqSymm.eqTrans Prf.hyp0))
  have hex := (rank_ne_zero_iff_exB _ _ _).mp hne
  have hw := ex_elim (doubleCosetFiberBody F G) hex
  let U := wit (doubleCosetFiberBody F G) (size p N N) (doubleCosetFiberData p N r zF zG K₀ K)
  have hU_lt : Δ ⊢[PRAAx] lt U (size p N N) := hw.andE₁
  have h1e : Δ ⊢[PRAAx] inst2 (doubleCosetFiberBody F G) U (doubleCosetFiberData p N r zF zG K₀ K) ≐ one :=
    .orE (doubleCosetFiberBody_cases F G p N r zF zG K₀ K U)
      (.botE _ (hw.andE₂.wk.impE Prf.hyp0)) Prf.hyp0
  let V := mul p N N N (frameInverse p N N K₀) (mul p N N N (frameInverse p N N U) K)
  have hprod1 : Δ ⊢[PRAAx] inst2 (flagStabInd F) U (flagStabData p N r zF) *
      inst2 (flagStabInd G) V (flagStabData p N r zG) ≐ one :=
    (doubleCosetFiberBody_at F G p N r zF zG K₀ K U).eqSymm.eqTrans h1e
  have hU1 : Δ ⊢[PRAAx] inst2 (flagStabInd F) U (flagStabData p N r zF) ≐ one :=
    .orE (flagStabInd_cases F p N r zF U)
      (.botE _ (one_ne_zero _ (hprod1.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0)))) Prf.hyp0
  have hV1 : Δ ⊢[PRAAx] inst2 (flagStabInd G) V (flagStabData p N r zG) ≐ one :=
    (one_mul _).eqSymm.eqTrans ((congrMul hU1.eqSymm (.eqRefl _)).eqTrans hprod1)
  have hU_gl := ((flagStabInd_eq_one_iff hp.wk hF.wk hU_lt).mp hU1).andE₁
  have hV_gl := ((flagStabInd_eq_one_iff hp.wk hG.wk (mul_lt N N N _ _ h1d)).mp hV1).andE₁
  have hUK₀V : Δ ⊢[PRAAx] mul p N N N (mul p N N N U K₀) V ≐ K := by
    dsimp only [V]
    have hK₀_rev := basisChange_reverse h2d (isGL_basisChange hK₀d)
    have hU_rev := basisChange_reverse h2d (isGL_basisChange hU_gl)
    have ha1 := (mat_mul_assoc N N N N (mul p N N N U K₀) (frameInverse p N N K₀)
      (mul p N N N (frameInverse p N N U) K) h1d).eqSymm
    have ha2 : Δ ⊢[PRAAx] mul p N N N (mul p N N N U K₀) (frameInverse p N N K₀) ≐ U :=
      mul_right_inv_mat h2d h1d hK₀_rev hU_gl.andE₁
    have ha3 : Δ ⊢[PRAAx] mul p N N N U (mul p N N N (frameInverse p N N U) K) ≐ K :=
      mul_left_inv_mat h2d h1d hU_rev hK_lt.wk
    exact ha1.eqTrans ((mul_eq p N N N ha2 (.eqRefl _)).eqTrans ha3)
  have hK_gl : Δ ⊢[PRAAx] isGL p N K := by
    have h := isGL_mul h2d (isGL_mul h2d hU_gl hK₀d) hV_gl
    have hft : Δ ⊢[PRAAx] frameTest p N N (mul p N N N (mul p N N N U K₀) V) ≐ frameTest p N N K := by
      ipra_rw [hUK₀V] using [subst_frameTest]
    exact .andI hK_lt.wk (hft.eqSymm.eqTrans h.andE₂)
  exact .botE _ (one_ne_zero _ (hK_gl.andE₂.eqSymm.eqTrans hK0.wk))

/-- 10. **Permutation invariance of parabolic flag stabilizer order**:
if `σ` is a bijection on `{0, …, r − 1}` matching step dimensions `wF i = wG (σ i)`, then
`parabolicStabOrder wF Q r xF ≐ parabolicStabOrder wG Q r xG`. -/
theorem parabolicStabOrder_perm_eq {wF wG σ σInv : PTm 2} {Q r xF xG zS zSI : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hmw : Γ ⊢[PRAAx] matchWidths wF wG σ r xF xG zS) :
    Γ ⊢[PRAAx] parabolicStabOrder wF Q r xF ≐ parabolicStabOrder wG Q r xG := by
  have hsum : Γ ⊢[PRAAx] compSum wF r xF ≐ compSum wG r xG :=
    natSum_reindex_bij hperm (by
      ipra_enter [hi] with [hmw] using [subst_lt, subst_inst2, subst_matchWidths]
      exact matchWidths_at hmw hi)
  have hst_prod : Γ ⊢[PRAAx] compProdStaircase wF Q r xF ≐ compProdStaircase wG Q r xG :=
    natProd_reindex_bij hperm (by
      ipra_enter [hi] with [hmw] using [subst_lt, subst_inst2, subst_pairT, subst_matchWidths]
      exact (compStairBody_at wF (Syn.shift Q) (Syn.shift xF) (var 0)).eqTrans
        ((staircase_congr (.eqRefl _) (matchWidths_at hmw hi)).eqTrans
          (compStairBody_at wG (Syn.shift Q) (Syn.shift xG) (inst2 σ (var 0) (Syn.shift zS))).eqSymm))
  have hgl_prod : Γ ⊢[PRAAx] compProdGLOrder wF Q r xF ≐ compProdGLOrder wG Q r xG :=
    natProd_reindex_bij hperm (by
      ipra_enter [hi] with [hmw] using [subst_lt, subst_inst2, subst_pairT, subst_matchWidths]
      exact (compGLBody_at wF (Syn.shift Q) (Syn.shift xF) (var 0)).eqTrans
        ((glOrder_congr (.eqRefl _) (matchWidths_at hmw hi)).eqTrans
          (compGLBody_at wG (Syn.shift Q) (Syn.shift xG) (inst2 σ (var 0) (Syn.shift zS))).eqSymm))
  have hst_eq : Γ ⊢[PRAAx] compProdStaircase wF Q r xF * pw Q (upperArea wF r xF) ≐
      compProdStaircase wF Q r xF * pw Q (upperArea wG r xG) :=
    (staircase_comp wF Q r xF).eqSymm.eqTrans
      ((staircase_congr (.eqRefl Q) hsum).eqTrans
        ((staircase_comp wG Q r xG).eqTrans (congrMul hst_prod.eqSymm (.eqRefl _))))
  have hpos : Γ ⊢[PRAAx] compProdStaircase wF Q r xF ≐ succ (pred (compProdStaircase wF Q r xF)) := by
    have h1 := compProdStaircase_one_le wF (r := r) (x := xF) hQ
    refine .orE (zero_or_succ (compProdStaircase wF Q r xF)) ?_ Prf.hyp0
    exact .botE _ (one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) Prf.hyp0 h1.wk) (zero_le one)))
  have hpw_eq := Common.mul_cancel_eq hpos hst_eq
  exact congrMul hpw_eq hgl_prod

private theorem inst2_canonPair_local (f : PTm 2) (a b : PTm n) :
    inst2 (canonPair f) a b = pairT (fstT (inst2 f a b)) (sndT (inst2 f a b)) := by
  simp only [canonPair, inst2, subst_pairT, subst_fstT, subst_sndT]

private theorem labelCompat_of_rowMatch_eq_perm {A : PTm 2} {dHF dHG σ : PTm 2}
    {r s zA zDF zDG zS : PTm n}
    (hrm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rowMatch A (Syn.shift s) (var 0) (Syn.shift zA) ≐ inst2 σ (var 0) (Syn.shift zS)))
    (hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 dHF (var 0) (Syn.shift zDF) ≐ inst2 dHG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG))) :
    Γ ⊢[PRAAx] labelCompat (rowMatchBody A) (canonPair dHF) (canonPair dHG) r (pairT s zA) zDF zDG := by
  unfold labelCompat
  ipra_enter [hi] with [hrm, hmatch_dH]
    using [subst_lt, subst_rowMatch, subst_inst2, subst_pairT]
  have hr := Prf.allE (var 0) hrm
  have hd := Prf.allE (var 0) hmatch_dH
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rowMatch, subst_inst2,
    Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hr hd
  have hrm_eq : _ ⊢[PRAAx] inst2 (rowMatchBody A) (var 0) (pairT (Syn.shift s) (Syn.shift zA)) ≐
      inst2 σ (var 0) (Syn.shift zS) :=
    (inst2_rowMatchBody A (var 0) (Syn.shift s) (Syn.shift zA)).eqTrans (hr.impE hi)
  have hd_eq := hd.impE hi
  have hfull := hd_eq.eqTrans (congrInst2 dHG hrm_eq.eqSymm (.eqRefl _))
  rw [inst2_canonPair_local, inst2_canonPair_local]
  exact congrPairT (fst_congr hfull) (snd_congr hfull)

private theorem hrm_eq_of_labelCompat {A dHF dHG σ σInv : PTm 2} {r zA zDF zDG zS zSI : PTm n}
    (hrows : Γ ⊢[PRAAx] unsplitRows A r r zA)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r r zA)
    (hcompat : Γ ⊢[PRAAx] labelCompat (rowMatchBody A) (canonPair dHF) (canonPair dHG) r (pairT r zA) zDF zDG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 dHF (var 0) (Syn.shift zDF) ≐ inst2 dHG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rowMatch A (Syn.shift r) (var 0) (Syn.shift zA) ≐ inst2 σ (var 0) (Syn.shift zS)) := by
  ipra_enter [hi] with [hrows, hcols, hcompat, hperm, hsqfF, hmatch_dH]
    using [subst_lt, subst_rowMatch, subst_inst2, subst_pairT,
      subst_unsplitRows, subst_unsplitCols, subst_labelCompat, subst_isPermPair, subst_boundedInjective]
  let j1 := rowMatch A (Syn.shift r) (var 0) (Syn.shift zA)
  have hrt := unsplit_row_col_roundtrip A hrows hcols hi
  have hj_lt := hrt.andE₁
  have hpj := isPermPair_at hperm hj_lt
  have hlc := labelCompat_at (rowMatchBody A) (canonPair dHF) (canonPair dHG) hcompat hi
  let Δr := lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ
  have hlc' : Δr ⊢[PRAAx] inst2 (canonPair dHF) (var 0) (Syn.shift zDF) ≐
      inst2 (canonPair dHG) j1 (Syn.shift zDG) :=
    hlc.eqTrans (congrInst2 (canonPair dHG) (inst2_rowMatchBody A (var 0) (Syn.shift r) (Syn.shift zA)) (.eqRefl _))
  have hmd := Prf.allE (inst2 σInv j1 (Syn.shift zSI)) hmatch_dH
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw] at hmd
  have hmd' := (hmd.impE hpj.andE₂.andE₁).eqTrans (congrInst2 dHG hpj.andE₂.andE₂.andE₂ (.eqRefl _))
  have hcd_eq : Δr ⊢[PRAAx] inst2 (canonPair dHF) (inst2 σInv j1 (Syn.shift zSI)) (Syn.shift zDF) ≐
      inst2 (canonPair dHG) j1 (Syn.shift zDG) := by
    rw [inst2_canonPair_local, inst2_canonPair_local]
    exact congrPairT (fst_congr hmd') (snd_congr hmd')
  have hinv_eq := bounded_injective_at (canonPair dHF) (Syn.shift r) (Syn.shift zDF)
    (var 0) (inst2 σInv j1 (Syn.shift zSI)) hsqfF hi hpj.andE₂.andE₁ (hlc'.eqTrans hcd_eq.eqSymm)
  exact ((congrInst2 σ hinv_eq (.eqRefl _)).eqTrans hpj.andE₂.andE₂.andE₂).eqSymm

private theorem permuted_pairing_summand_eq {F G dHF dHG multF σ σInv : PTm 2}
    {p N r zF zG zDF zDG zMF zS zSI K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hposG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))))
    (hvG_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG)))))
    (hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 dHF (var 0) (Syn.shift zDF) ≐ inst2 dHG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG)))
    (hposF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))))
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS))))
    (hK_lt : Γ ⊢[PRAAx] lt K (size p N N)) :
    let K₀ := permWitness F G σInv p N r zF zG zSI
    let C := ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))
    let M := ap2 (prodF multF) r zMF
    let zP := twoFlagPrimaryPairData p N r zF r zG zDF zDG
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat C * (transTwoFlagPairZB F G dHF dHG).val K zP)
      (ZT.ofNat M * ZT.ofNat (doubleCosetFiber F G p N r zF zG K₀ K)) := by
  intro K₀ C M zP
  have hK₀ : Γ ⊢[PRAAx] isGL p N K₀ := (permWitness_isGL_and_dimTable hp hF hG hperm hmatch_w).andE₁
  have htv := transTwoFlagPairZB_val (Γ := Γ) F G dHF dHG p N r zF r zG zDF zDG K
  refine .orE (frameTest_cases p N N K) ?_ ?_
  · let Δ0 := (frameTest p N N K ≐ zero) :: Γ
    have hf0 := doubleCosetFiber_eq_zero_of_not_gl hp.wk hF.wk hG.wk hK₀.wk hK_lt.wk Prf.hyp0
    apply ZT.derive
    change ZT.toZ Δ0 (ZT.ofNat C * (transTwoFlagPairZB F G dHF dHG).val K zP) =
      ZT.toZ Δ0 (ZT.ofNat M * ZT.ofNat (doubleCosetFiber F G p N r zF zG K₀ K))
    rw [ZT.toZ_mul, ZT.toZ_eq htv.wk, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
      natEq (Prf.hyp0 : Δ0 ⊢[PRAAx] frameTest p N N K ≐ zero), Q.mk_zero, map_zero,
      MulZeroClass.zero_mul, MulZeroClass.mul_zero,
      ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq hf0, Q.mk_zero, map_zero, MulZeroClass.mul_zero]
  · let Δ1 := (frameTest p N N K ≐ one) :: Γ
    have hKgl : Δ1 ⊢[PRAAx] isGL p N K := .andI hK_lt.wk Prf.hyp0
    have hKG := transFlag_isFlag hp.wk hG.wk hKgl
    have hposKG : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        le one (flagStepWidthVal (transFlag G) (Syn.shift p) (Syn.shift N) (Syn.shift (transFlagData p N K zG)) (var 0))) := by
      have hp1 : Δ1 ⊢[PRAAx] prime p := hp.wk
      have hG1 : Δ1 ⊢[PRAAx] isFlag G p N r zG := hG.wk
      have hposG1 : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
          le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))) := hposG.wk
      ipra_enter [hi] with [hp1, hG1, hKgl, hposG1]
        using [subst_lt, subst_le, subst_flagStepWidthVal, subst_transFlagData, subst_isGL]
      have hg := Prf.allE (var (0 : Fin (n + 1))) hposG1
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hg
      have hsw := transFlag_stepWidth_eq (Γ := lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) hp1 hG1 hKgl hi
      exact le_congr (.eqRefl one) hsw.eqSymm (hg.impE hi)
    refine .orE (zero_or_succ (doubleCosetFiber F G p N r zF zG K₀ K)) ?_ ?_
    · -- fiber = 0 ⇒ S = 0
      let Δ10 := (doubleCosetFiber F G p N r zF zG K₀ K ≐ zero) :: Δ1
      have hdich := twoFlag_primary_pairing_dichotomy (Γ := Δ10) (F := F) (G := transFlag G)
        (dHF := dHF) (dHG := dHG) (multF := multF) hp.wk.wk hF.wk.wk hKG.wk hspecF.wk.wk hposKG.wk hvG_all.wk.wk
      have hS0 : Δ10 ⊢[PRAAx] ZT.eq
          ((indScaleZB (twoFlagJointStabInd F (transFlag G))
            (twoFlagPrimaryPairZB F (transFlag G) dHF dHG)).sum (size p N N)
            (pairT (twoFlagJointStabData p N r r zF (transFlagData p N K zG))
              (twoFlagPrimaryPairData p N r zF r (transFlagData p N K zG) zDF zDG)))
          (ZT.ofNat zero) := by
        refine .orE hdich Prf.hyp0 ?_
        refine .botE _ (Prf.impE ?_ Prf.hyp1)
        refine (doubleCoset_iff_unsplit_match hp.wk.wk.wk hF.wk.wk.wk hG.wk.wk.wk
          hperm.wk.wk.wk hposF.wk.wk.wk hmatch_w.wk.wk.wk hKgl.wk.wk).mp ?_
        exact .andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁
          (hrm_eq_of_labelCompat Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
            hperm.wk.wk.wk hsqfF.wk.wk.wk hmatch_dH.wk.wk.wk))
      apply ZT.derive
      change ZT.toZ Δ10 (ZT.ofNat C * (transTwoFlagPairZB F G dHF dHG).val K zP) =
        ZT.toZ Δ10 (ZT.ofNat M * ZT.ofNat (doubleCosetFiber F G p N r zF zG K₀ K))
      rw [ZT.toZ_mul, ZT.toZ_eq htv.wk.wk, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
        natEq (Prf.hyp1 : Δ10 ⊢[PRAAx] frameTest p N N K ≐ one), Q.mk_one, map_one, _root_.one_mul,
        ZT.toZ_eq hS0, ZT.toZ_ofNat zero, Q.mk_zero, map_zero, MulZeroClass.mul_zero,
        ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
        natEq (Prf.hyp0 : Δ10 ⊢[PRAAx] doubleCosetFiber F G p N r zF zG K₀ K ≐ zero),
        Q.mk_zero, map_zero, MulZeroClass.mul_zero]
    · -- fiber > 0 ⇒ unsplit & matched & labelCompat ⇒ exact cleared pairing
      let Δ11 := (doubleCosetFiber F G p N r zF zG K₀ K ≐
        succ (pred (doubleCosetFiber F G p N r zF zG K₀ K))) :: Δ1
      have hne_fib : Δ11 ⊢[PRAAx] neg (doubleCosetFiber F G p N r zF zG K₀ K ≐ zero) :=
        .impI (succ_ne_zero (Prf.hyp0.wk.eqSymm.eqTrans Prf.hyp0))
      have hunsp := (doubleCoset_iff_unsplit_match hp.wk.wk hF.wk.wk hG.wk.wk
        hperm.wk.wk hposF.wk.wk hmatch_w.wk.wk hKgl.wk).mpr hne_fib
      have hcompat := labelCompat_of_rowMatch_eq_perm hunsp.andE₂.andE₂ hmatch_dH.wk.wk
      have hcl := twoFlag_primary_pairing_unsplit_matched_cleared (Γ := Δ11) (F := F) (G := transFlag G)
        (dHF := dHF) (dHG := dHG) (multF := multF) hp.wk.wk hF.wk.wk hKG.wk
        hunsp.andE₁ hunsp.andE₂.andE₁ hcompat hspecF.wk.wk
      have hfc := doubleCoset_fiber_card hp.wk.wk hF.wk.wk hG.wk.wk hK₀.wk.wk hKgl.wk hne_fib
      apply ZT.derive
      have hL : ZT.toZ Δ11 (ZT.ofNat C * (transTwoFlagPairZB F G dHF dHG).val K zP) =
          ZT.toZ Δ11 (ZT.ofNat (M * rank (twoFlagJointStabInd F (transFlag G)) (size p N N)
            (twoFlagJointStabData p N r r zF (transFlagData p N K zG)))) := by
        rw [ZT.toZ_mul, ZT.toZ_eq htv.wk.wk, ZT.toZ_mul, ZT.toZ_ofNat (frameTest p N N K),
          natEq (Prf.hyp1 : Δ11 ⊢[PRAAx] frameTest p N N K ≐ one), Q.mk_one, map_one, _root_.one_mul,
          ← ZT.toZ_mul, ZT.toZ_eq hcl]
      rw [hL, ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq hfc.eqSymm]

/-- 11. **Exact cleared permuted-order pairing on `GL_N(𝔽_p)`**:
for positive-step squarefree flags `(F, G)` whose step widths and primary labels are related by
a permutation `σ` on `{0, …, r − 1}`, clearing `⟨Ξ_F, Ξ_G⟩_{GL_N}` by
`∏_{i<r} clearFactor (flagStepWidth F) i` yields `(∏_{i<r} multF i) · |GL_N(𝔽_p)| · |Stab(F)|²`. -/
theorem inducedFlagPrimary_permuted_pairing_cleared {F G dHF dHG multF σ σInv : PTm 2}
    {p N r zF zG zDF zDG zMF zS zSI : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS))))
    (hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 dHF (var 0) (Syn.shift zDF) ≐ inst2 dHG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG))) :
    let C := ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))
    let M := ap2 (prodF multF) r zMF
    let stab := parabolicStabOrder (flagStepWidth F) p r (flagData p N zF)
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat C * (inducedPairZB F G dHF dHG).sum (size p N N)
        (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N r zG zDG)))
      (ZT.ofNat (M * glOrder p N * (stab * stab))) := by
  intro C M stab
  have hposF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0))) := by
    ipra_enter [hi] with [hspecF] using [subst_lt, subst_le, subst_flagStepWidthVal]
    have hsp := Prf.allE (var 0) hspecF
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hsp
    have hsi := hsp.impE hi
    exact le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
  have hposG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))) := by
    ipra_enter [hj] with [hperm, hposF, hmatch_w]
      using [subst_lt, subst_le, subst_flagStepWidthVal, subst_isPermPair]
    have hpj := isPermPair_at hperm hj
    have hi_lt := hpj.andE₂.andE₁
    have hpF := Prf.allE (inst2 σInv (var 0) (Syn.shift zSI)) hposF
    have hmw := Prf.allE (inst2 σInv (var 0) (Syn.shift zSI)) hmatch_w
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_flagStepWidthVal, subst_inst2,
      subst_one_local, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hpF hmw
    exact le_congr (.eqRefl one) ((hmw.impE hi_lt).eqTrans (congrInst2 (flagStepWidth G) hpj.andE₂.andE₂.andE₂ (.eqRefl _)))
      (hpF.impE hi_lt)
  have hvG_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG)))) := by
    ipra_enter [hj] with [hperm, hspecF, hmatch_dH]
      using [subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_isPermPair]
    have hpj := isPermPair_at hperm hj
    have hi_lt := hpj.andE₂.andE₁
    have hsp := Prf.allE (inst2 σInv (var 0) (Syn.shift zSI)) hspecF
    have hmd := Prf.allE (inst2 σInv (var 0) (Syn.shift zSI)) hmatch_dH
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hsp hmd
    have heq := (hmd.impE hi_lt).eqTrans (congrInst2 dHG hpj.andE₂.andE₂.andE₂ (.eqRefl _))
    exact valid_congr_args (.eqRefl _) (fst_congr heq) (snd_congr heq) (hsp.impE hi_lt).andE₁
  have hinner := inducedFlagPrimary_inner_eq_twoFlag_sum (Γ := Γ) (F := F) (G := G) (dHF := dHF) (dHG := dHG)
    (zDF := zDF) (zDG := zDG) hp hF hG hvG_all
  let K₀ := permWitness F G σInv p N r zF zG zSI
  have hK₀_gl := (permWitness_isGL_and_dimTable hp hF hG hperm hmatch_w).andE₁
  let zP := twoFlagPrimaryPairData p N r zF r zG zDF zDG
  let zD := doubleCosetFiberSumData p N r zF zG K₀
  let scaledPairZB : ZB :=
    let K := var 0
    let z := var 1
    let p' := fstT (fstT (fstT (fstT z)))
    let N' := sndT (fstT (fstT (fstT z)))
    let r' := fstT (sndT (fstT (fstT z)))
    let zF' := sndT (sndT (fstT (fstT z)))
    let C' := ap2 (prodF (clearFactor (flagStepWidth F))) r' (pairT p' (flagData p' N' zF'))
    let v := ZT.ofNat C' * (transTwoFlagPairZB F G dHF dHG).val K z
    ⟨v.pos, v.neg⟩
  have hsc_val : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' r' zF' zG' zDF' zDG' K : PTm m),
      Δ ⊢[PRAAx] ZT.eq (scaledPairZB.val K (twoFlagPrimaryPairData p' N' r' zF' r' zG' zDF' zDG'))
        (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r' (pairT p' (flagData p' N' zF'))) *
          (transTwoFlagPairZB F G dHF dHG).val K (twoFlagPrimaryPairData p' N' r' zF' r' zG' zDF' zDG')) := by
    intro m Δ p' N' r' zF' zG' zDF' zDG' K
    let z1 := twoFlagPrimaryPairData p' N' r' zF' r' zG' zDF' zDG'
    have hev : scaledPairZB.val K z1 =
        ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT z1))))
          (pairT (fstT (fstT (fstT (fstT z1)))) (flagData (fstT (fstT (fstT (fstT z1)))) (sndT (fstT (fstT (fstT z1)))) (sndT (sndT (fstT (fstT z1))))))) *
        (transTwoFlagPairZB F G dHF dHG).val K z1 := by
      dsimp only [scaledPairZB]
      simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_ap2, subst_pairT, subst_flagData,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hev]
    have e_p : Δ ⊢[PRAAx] fstT (fstT (fstT (fstT z1))) ≐ p' := by ipra_eval [z1, twoFlagPrimaryPairData]
    have e_N : Δ ⊢[PRAAx] sndT (fstT (fstT (fstT z1))) ≐ N' := by ipra_eval [z1, twoFlagPrimaryPairData]
    have e_r : Δ ⊢[PRAAx] fstT (sndT (fstT (fstT z1))) ≐ r' := by ipra_eval [z1, twoFlagPrimaryPairData]
    have e_zF : Δ ⊢[PRAAx] sndT (sndT (fstT (fstT z1))) ≐ zF' := by ipra_eval [z1, twoFlagPrimaryPairData]
    have eC : Δ ⊢[PRAAx] ap2 (prodF (clearFactor (flagStepWidth F))) (fstT (sndT (fstT (fstT z1))))
        (pairT (fstT (fstT (fstT (fstT z1))))
          (flagData (fstT (fstT (fstT (fstT z1)))) (sndT (fstT (fstT (fstT z1)))) (sndT (sndT (fstT (fstT z1)))))) ≐
        ap2 (prodF (clearFactor (flagStepWidth F))) r' (pairT p' (flagData p' N' zF')) := by
      ipra_rw [e_p, e_N, e_r, e_zF] using [subst_ap2, subst_pairT, subst_flagData]
    exact zt_mul_congr (zt_ofNat_congr eC) zt_eq_refl
  have hpush := ZB.toZ_sum_scale (Γ := Γ) scaledPairZB (transTwoFlagPairZB F G dHF dHG) (ZT.ofNat C)
    (size p N N) zP zP (by
      ipra_enter [_hK] using [subst_lt, subst_size, subst_twoFlagPrimaryPairData, subst_ap2, subst_pairT,
        subst_flagData, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
      have hs := hsc_val (Δ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ)
        (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG)
        (Syn.shift zDF) (Syn.shift zDG) (var 0)
      simpa only [zP, C, Syn.shift, subst_twoFlagPrimaryPairData, subst_ap2, subst_pairT, subst_flagData] using hs)
  have heval := ZB.toZ_sum_scale (Γ := Γ) scaledPairZB (ZB.ofNat (doubleCosetFiberSumBody F G)) (ZT.ofNat M)
    (size p N N) zP zD (by
      ipra_enter [hK] with [hp, hF, hG, hperm, hsqfF, hspecF, hposF, hposG, hvG_all, hmatch_w, hmatch_dH, hK₀_gl]
        using [subst_lt, subst_size, subst_twoFlagPrimaryPairData, subst_doubleCosetFiberSumData,
          subst_isFlag, subst_isGL, subst_isPermPair, subst_boundedInjective,
          subst_ap2, subst_pairT, subst_flagData, subst_permWitness,
          ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
      let ΔK := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ
      have hs1 := hsc_val (Δ := ΔK) (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG)
        (Syn.shift zDF) (Syn.shift zDG) (var 0)
      have hs2 := permuted_pairing_summand_eq (Γ := ΔK) (multF := multF)
        hp hF hG hperm hsqfF
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hspecF)
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hposG)
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hvG_all)
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hmatch_dH)
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hposF)
        (by simpa only [ΔK, Syn.shift, one, subst_up_shift_raw] using hmatch_w)
        hK
      have hfb : ΔK ⊢[PRAAx] ZT.eq
          ((ZB.ofNat (doubleCosetFiberSumBody F G)).val (var 0)
            (doubleCosetFiberSumData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG)
              (permWitness F G σInv (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI))))
          (ZT.ofNat (doubleCosetFiber F G (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift zF) (Syn.shift zG)
            (permWitness F G σInv (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI)) (var 0))) := by
        apply ZT.derive
        have hz : ZT.toZ ΔK ((ZB.ofNat (doubleCosetFiberSumBody F G)).val (var 0)
              (doubleCosetFiberSumData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG)
                (permWitness F G σInv (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI)))) =
            ZT.toZ ΔK (ZT.ofNat (inst2 (doubleCosetFiberSumBody F G) (var 0)
              (doubleCosetFiberSumData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG)
                (permWitness F G σInv (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI))))) := by
          simp only [ZB.val, ZB.ofNat, ZT.ofNat, ZT.toZ, inst2, PTm.subst_zero]
        have hfib' := doubleCosetFiberSumBody_at (Γ := ΔK) F G (Syn.shift p) (Syn.shift N) (Syn.shift r)
          (Syn.shift zF) (Syn.shift zG)
          (permWitness F G σInv (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zG) (Syn.shift zSI)) (var 0)
        rw [hz, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq hfib']
      have hfb' := zt_eq_trans hs1 (zt_eq_trans hs2 (zt_mul_congr zt_eq_refl (zt_eq_symm (by
        simpa only [K₀, Syn.shift, subst_permWitness] using hfb))))
      simpa only [ΔK, zP, zD, K₀, C, M, Syn.shift, subst_twoFlagPrimaryPairData, subst_doubleCosetFiberSumData,
        subst_ap2, subst_pairT, subst_flagData, subst_permWitness] using hfb')
  have hsum_eq := doubleCoset_stab_sum_eq hp hF hG hK₀_gl
  have hcardF := flag_stabilizer_card hp hF
  have hcardG := flag_stabilizer_card hp hG
  have hstab_eq := parabolicStabOrder_perm_eq (wF := flagStepWidth F) (wG := flagStepWidth G)
    (xF := flagData p N zF) (xG := flagData p N zG)
    (le_trans Common.one_le_two hp.andE₁) hperm (by
      unfold matchWidths
      ipra_enter [hi] with [hmatch_w] using [subst_lt, subst_inst2, subst_flagData]
      have hm := Prf.allE (var 0) hmatch_w
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_flagStepWidthVal,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hm
      exact hm.impE hi)
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_eq hinner, ZT.toZ_mul]
  have hre : ZT.toZ Γ (ZT.ofNat C) * (ZT.toZ Γ (ZT.ofNat (glOrder p N)) *
        ZT.toZ Γ ((transTwoFlagPairZB F G dHF dHG).sum (size p N N) zP)) =
      ZT.toZ Γ (ZT.ofNat (glOrder p N)) * ZT.toZ Γ (scaledPairZB.sum (size p N N) zP) := by
    rw [hpush]; ring
  rw [hre, heval, ZB.toZ_sum_ofNat]
  simp only [ZT.toZ_ofNat, Q.mk_mul, map_mul]
  rw [natEq hsum_eq, Q.mk_mul, map_mul, natEq hcardF, natEq hcardG, natEq hstab_eq.eqSymm]
  ring

/-- Pointwise square of a signed primitive-recursive body. -/
def sqZB (f : ZB) : ZB :=
  let v := f.val (var 0) (var 1) * f.val (var 0) (var 1)
  ⟨v.pos, v.neg⟩

private theorem sqZB_val_eq (f : ZB) (i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sqZB f).val i x) (f.val i x * f.val i x) := by
  have hev : (sqZB f).val i x = f.val i x * f.val i x := by
    dsimp only [sqZB]; simp only [zt_mk_val_eq, ZT.subst_mul, ZB.subst_val, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]; exact zt_eq_refl

private theorem zt_sq_nonneg (v : ZT n) : Γ ⊢[PRAAx] le (v * v).neg (v * v).pos := by
  refine .orE (lt_or_le v.pos v.neg) ?_ ?_
  · let Δl := lt v.pos v.neg :: Γ
    have hw : Δl ⊢[PRAAx] v.neg ≐ v.pos + monus v.neg v.pos := eq_add_of_le (le_of_lt Prf.hyp0)
    let d := monus v.neg v.pos
    have hid : Δl ⊢[PRAAx] (v * v).pos ≐ (v * v).neg + (d * d) := by
      show Δl ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.pos * v.neg + v.neg * v.pos) + d * d
      have h1 : Δl ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ v.pos * v.pos + (v.pos + d) * (v.pos + d) :=
        congrAdd (.eqRefl _) (congrMul hw hw)
      have h2 : Δl ⊢[PRAAx] (v.pos * v.neg + v.neg * v.pos) + d * d ≐
          (v.pos * (v.pos + d) + (v.pos + d) * v.pos) + d * d :=
        congrAdd (congrAdd (congrMul (.eqRefl _) hw) (congrMul hw (.eqRefl _))) (.eqRefl _)
      have h3 : Δl ⊢[PRAAx] v.pos * v.pos + (v.pos + d) * (v.pos + d) ≐
          (v.pos * (v.pos + d) + (v.pos + d) * v.pos) + d * d := by ipra_ring
      exact h1.eqTrans (h3.eqTrans h2.eqSymm)
    exact le_congr (.eqRefl _) hid.eqSymm (le_add_right _ _)
  · let Δr := le v.neg v.pos :: Γ
    have hw : Δr ⊢[PRAAx] v.pos ≐ v.neg + monus v.pos v.neg := eq_add_of_le Prf.hyp0
    let d := monus v.pos v.neg
    have hid : Δr ⊢[PRAAx] (v * v).pos ≐ (v * v).neg + (d * d) := by
      show Δr ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.pos * v.neg + v.neg * v.pos) + d * d
      have h1 : Δr ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.neg + d) * (v.neg + d) + v.neg * v.neg :=
        congrAdd (congrMul hw hw) (.eqRefl _)
      have h2 : Δr ⊢[PRAAx] (v.pos * v.neg + v.neg * v.pos) + d * d ≐
          ((v.neg + d) * v.neg + v.neg * (v.neg + d)) + d * d :=
        congrAdd (congrAdd (congrMul hw (.eqRefl _)) (congrMul (.eqRefl _) hw)) (.eqRefl _)
      have h3 : Δr ⊢[PRAAx] (v.neg + d) * (v.neg + d) + v.neg * v.neg ≐
          ((v.neg + d) * v.neg + v.neg * (v.neg + d)) + d * d := by ipra_ring
      exact h1.eqTrans (h3.eqTrans h2.eqSymm)
    exact le_congr (.eqRefl _) hid.eqSymm (le_add_right _ _)

private theorem sqZB_sum_nonneg (f : ZB) (B x : PTm n) :
    Γ ⊢[PRAAx] le ((sqZB f).sum B x).neg ((sqZB f).sum B x).pos := by
  ipra_induct B using [subst_le, ZB.subst_sum]
  · exact le_congr (sum_zero (sqZB f).neg x).eqSymm (sum_zero (sqZB f).pos x).eqSymm (le_refl zero)
  · ipra_step [ih] using [subst_le, ZB.subst_sum]
    have hstep := zt_sq_nonneg (Γ := List.map Fm.shift Γ) (f.val (var 0) (Syn.shift x))
    have hstep' : List.map Fm.shift Γ ⊢[PRAAx]
        le ((sqZB f).val (var 0) (Syn.shift x)).neg ((sqZB f).val (var 0) (Syn.shift x)).pos := by
      have hev : (sqZB f).val (var 0) (Syn.shift x) = f.val (var 0) (Syn.shift x) * f.val (var 0) (Syn.shift x) := by
        dsimp only [sqZB]; simp only [zt_mk_val_eq, ZT.subst_mul, ZB.subst_val, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hev]; exact hstep
    have hadd := Common.add_le_add ih hstep'.wk
    exact le_congr (sum_succ (sqZB f).neg _ _).eqSymm (sum_succ (sqZB f).pos _ _).eqSymm hadd

private theorem zt_add_eq_zero_of_nonneg {u v : ZT n}
    (hu : Γ ⊢[PRAAx] le u.neg u.pos) (hv : Γ ⊢[PRAAx] le v.neg v.pos)
    (hsum : Γ ⊢[PRAAx] ZT.eq (u + v) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat zero) ⋏ ZT.eq v (ZT.ofNat zero) := by
  have heq : Γ ⊢[PRAAx] u.pos + v.pos ≐ u.neg + v.neg :=
    (add_zero _).eqSymm.eqTrans (hsum.eqTrans (zero_add _))
  have du := eq_add_of_le hu
  have dv := eq_add_of_le hv
  have hdd : Γ ⊢[PRAAx] (u.neg + v.neg) + (monus u.pos u.neg + monus v.pos v.neg) ≐
      (u.neg + v.neg) + zero := by
    have hl : Γ ⊢[PRAAx] (u.neg + v.neg) + (monus u.pos u.neg + monus v.pos v.neg) ≐ u.pos + v.pos := by
      have h1 : Γ ⊢[PRAAx] u.pos + v.pos ≐ (u.neg + monus u.pos u.neg) + (v.neg + monus v.pos v.neg) :=
        congrAdd du dv
      have h2 : Γ ⊢[PRAAx] (u.neg + monus u.pos u.neg) + (v.neg + monus v.pos v.neg) ≐
          (u.neg + v.neg) + (monus u.pos u.neg + monus v.pos v.neg) := by ipra_ring
      exact (h1.eqTrans h2).eqSymm
    exact hl.eqTrans (heq.eqTrans (add_zero _).eqSymm)
  have hd0 := add_left_cancel hdd
  have hu0 := le_antisymm (le_congr (.eqRefl _) hd0 (le_add_right _ _)) (zero_le _)
  have hv0 := le_antisymm (le_congr (.eqRefl _) hd0 (le_add_left _ _)) (zero_le _)
  have hup : Γ ⊢[PRAAx] u.pos ≐ u.neg := du.eqTrans ((congrAdd (.eqRefl _) hu0).eqTrans (add_zero _))
  have hvp : Γ ⊢[PRAAx] v.pos ≐ v.neg := dv.eqTrans ((congrAdd (.eqRefl _) hv0).eqTrans (add_zero _))
  refine .andI ?_ ?_
  · exact (add_zero u.pos).eqTrans (hup.eqTrans (zero_add u.neg).eqSymm)
  · exact (add_zero v.pos).eqTrans (hvp.eqTrans (zero_add v.neg).eqSymm)

private theorem zt_sq_eq_zero_iff {v : ZT n} (h : Γ ⊢[PRAAx] ZT.eq (v * v) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat zero) := by
  have heq : Γ ⊢[PRAAx] (v * v).pos ≐ (v * v).neg :=
    (add_zero _).eqSymm.eqTrans (h.eqTrans (zero_add _))
  refine .orE (lt_or_le v.pos v.neg) ?_ ?_
  · let Δl := lt v.pos v.neg :: Γ
    have hw : Δl ⊢[PRAAx] v.neg ≐ v.pos + monus v.neg v.pos := eq_add_of_le (le_of_lt Prf.hyp0)
    let d := monus v.neg v.pos
    have hdd : Δl ⊢[PRAAx] (v * v).neg + (d * d) ≐ (v * v).neg + zero := by
      have hid : Δl ⊢[PRAAx] (v * v).pos ≐ (v * v).neg + (d * d) := by
        show Δl ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.pos * v.neg + v.neg * v.pos) + d * d
        have h1 : Δl ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ v.pos * v.pos + (v.pos + d) * (v.pos + d) :=
          congrAdd (.eqRefl _) (congrMul hw hw)
        have h2 : Δl ⊢[PRAAx] (v.pos * v.neg + v.neg * v.pos) + d * d ≐
            (v.pos * (v.pos + d) + (v.pos + d) * v.pos) + d * d :=
          congrAdd (congrAdd (congrMul (.eqRefl _) hw) (congrMul hw (.eqRefl _))) (.eqRefl _)
        have h3 : Δl ⊢[PRAAx] v.pos * v.pos + (v.pos + d) * (v.pos + d) ≐
            (v.pos * (v.pos + d) + (v.pos + d) * v.pos) + d * d := by ipra_ring
        exact h1.eqTrans (h3.eqTrans h2.eqSymm)
      exact hid.eqSymm.eqTrans (heq.wk.eqTrans (add_zero _).eqSymm)
    have hd0 := zero_or_zero_of_mul (add_left_cancel hdd)
    have hm0 : Δl ⊢[PRAAx] d ≐ zero := .orE hd0 Prf.hyp0 Prf.hyp0
    have hveq : Δl ⊢[PRAAx] v.neg ≐ v.pos := hw.eqTrans ((congrAdd (.eqRefl _) hm0).eqTrans (add_zero _))
    exact (add_zero v.pos).eqTrans (hveq.eqSymm.eqTrans (zero_add v.neg).eqSymm)
  · let Δr := le v.neg v.pos :: Γ
    have hw : Δr ⊢[PRAAx] v.pos ≐ v.neg + monus v.pos v.neg := eq_add_of_le Prf.hyp0
    let d := monus v.pos v.neg
    have hdd : Δr ⊢[PRAAx] (v * v).neg + (d * d) ≐ (v * v).neg + zero := by
      have hid : Δr ⊢[PRAAx] (v * v).pos ≐ (v * v).neg + (d * d) := by
        show Δr ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.pos * v.neg + v.neg * v.pos) + d * d
        have h1 : Δr ⊢[PRAAx] v.pos * v.pos + v.neg * v.neg ≐ (v.neg + d) * (v.neg + d) + v.neg * v.neg :=
          congrAdd (congrMul hw hw) (.eqRefl _)
        have h2 : Δr ⊢[PRAAx] (v.pos * v.neg + v.neg * v.pos) + d * d ≐
            ((v.neg + d) * v.neg + v.neg * (v.neg + d)) + d * d :=
          congrAdd (congrAdd (congrMul hw (.eqRefl _)) (congrMul (.eqRefl _) hw)) (.eqRefl _)
        have h3 : Δr ⊢[PRAAx] (v.neg + d) * (v.neg + d) + v.neg * v.neg ≐
            ((v.neg + d) * v.neg + v.neg * (v.neg + d)) + d * d := by ipra_ring
        exact h1.eqTrans (h3.eqTrans h2.eqSymm)
      exact hid.eqSymm.eqTrans (heq.wk.eqTrans (add_zero _).eqSymm)
    have hd0 := zero_or_zero_of_mul (add_left_cancel hdd)
    have hm0 : Δr ⊢[PRAAx] d ≐ zero := .orE hd0 Prf.hyp0 Prf.hyp0
    have hveq : Δr ⊢[PRAAx] v.pos ≐ v.neg := hw.eqTrans ((congrAdd (.eqRefl _) hm0).eqTrans (add_zero _))
    exact (add_zero v.pos).eqTrans (hveq.eqTrans (zero_add v.neg).eqSymm)

/-- 12. **Zero sum-of-squares rigidity over `ℤ`**: if `∑_{i<B} f(i, x)² = 0`,
then `f(i, x) = 0` for every `i < B`. -/
theorem zt_sum_sq_eq_zero_iff (f : ZB) (B x : PTm n)
    (hsum : Γ ⊢[PRAAx] ZT.eq ((sqZB f).sum B x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift B) ⟶ ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero)) := by
  have hpoint : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (M i y : PTm m),
      Δ ⊢[PRAAx] ZT.eq ((sqZB f).sum M y) (ZT.ofNat zero) ⟶
        lt i M ⟶ ZT.eq (f.val i y) (ZT.ofNat zero) := by
    intro m Δ M i y
    ipra_induct M using [Fm.subst_imp, ZT.subst_eq, ZB.subst_sum, ZB.subst_val,
      ZT.subst_ofNat, subst_lt, PTm.subst_zero, PTm.subst_succ]
    · refine .impI (.impI ?_)
      exact lt_zero_absurd _ Prf.hyp0
    · ipra_step [ih] using [Fm.subst_imp, ZT.subst_eq, ZB.subst_sum, ZB.subst_val,
        ZT.subst_ofNat, subst_lt, PTm.subst_zero, PTm.subst_succ]
      have hzt0 : InductTactics.ztShift (ZT.ofNat (zero : PTm m)) = ZT.ofNat (zero : PTm (m + 1)) := by
        simp only [InductTactics.ztShift, ZT.ofNat, ZT.subst, PTm.subst_zero]
      simp only [hzt0] at ih ⊢
      refine .impI (.impI ?_)
      let M1 : PTm (m + 1) := var 0
      let i1 := Syn.shift i
      let y1 := Syn.shift y
      let Δs := lt i1 (succ M1) ::
        ZT.eq ((sqZB f).sum (succ M1) y1) (ZT.ofNat zero) ::
        (ZT.eq ((sqZB f).sum M1 y1) (ZT.ofNat zero) ⟶
          lt i1 M1 ⟶ ZT.eq (f.val i1 y1) (ZT.ofNat zero)) ::
        List.map Fm.shift Δ
      have hsum1 : Δs ⊢[PRAAx] ZT.eq ((sqZB f).sum (succ M1) y1) (ZT.ofNat zero) := Prf.hyp1
      have hi1 : Δs ⊢[PRAAx] lt i1 (succ M1) := Prf.hyp0
      have hsplit : Δs ⊢[PRAAx] ZT.eq ((sqZB f).sum M1 y1 + (sqZB f).val M1 y1) (ZT.ofNat zero) := by
        apply ZT.derive
        rw [ZT.toZ_add, ← ZB.toZ_sum_succ, ZT.toZ_eq hsum1]
      have hsq_nn : Δs ⊢[PRAAx] le ((sqZB f).val M1 y1).neg ((sqZB f).val M1 y1).pos := by
        have h0 := zt_sq_nonneg (Γ := Δs) (f.val M1 y1)
        have hev : (sqZB f).val M1 y1 = f.val M1 y1 * f.val M1 y1 := by
          dsimp only [sqZB]; simp only [zt_mk_val_eq, ZT.subst_mul, ZB.subst_val, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hev]; exact h0
      have hboth := zt_add_eq_zero_of_nonneg (sqZB_sum_nonneg f M1 y1) hsq_nn hsplit
      have hlast := zt_sq_eq_zero_iff (zt_eq_trans (zt_eq_symm (sqZB_val_eq f M1 y1)) hboth.andE₂)
      dsimp only [Δs, M1, i1, y1, Syn.shift] at hsum1 hi1 hsplit hsq_nn hboth hlast ⊢
      refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ hi1)) ?_ ?_
      · exact (ih.wk.wk.wk.impE hboth.andE₁.wk).impE Prf.hyp0
      · apply ZT.derive
        rw [ZT.toZ_eq (zb_val_congr_params f Prf.hyp0 (.eqRefl _)), ZT.toZ_eq hlast.wk]
  ipra_enter [hi] with [hsum] using [subst_lt, ZT.subst_eq, ZB.subst_sum, ZB.subst_val, ZT.subst_ofNat]
  exact (hpoint (Syn.shift B) (var 0) (Syn.shift x)).impE hsum |>.impE hi

private def inducedDiffZB (F G dHF dHG : PTm 2) : ZB :=
  let v := (inducedFlagZB F dHF).val (var 0) (fstT (var 1)) - (inducedFlagZB G dHG).val (var 0) (sndT (var 1))
  ⟨v.pos, v.neg⟩

private theorem inducedDiffZB_val (F G dHF dHG : PTm 2) (p N r zF zG zDF zDG A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((inducedDiffZB F G dHF dHG).val A (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N r zG zDG)))
      (inducedFlagPrimary F dHF p N r zF zDF A - inducedFlagPrimary G dHG p N r zG zDG A) := by
  have hev : (inducedDiffZB F G dHF dHG).val A (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N r zG zDG)) =
      (inducedFlagZB F dHF).val A (fstT (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N r zG zDG))) -
      (inducedFlagZB G dHG).val A (sndT (pairT (inducedFlagData p N r zF zDF) (inducedFlagData p N r zG zDG))) := by
    dsimp only [inducedDiffZB]
    simp only [zt_mk_val_eq, ZT.subst_sub, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev]
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_sub,
    ZT.toZ_eq (zb_val_congr_params (inducedFlagZB F dHF) (.eqRefl A) (fst_pair _ _)),
    ZT.toZ_eq (zb_val_congr_params (inducedFlagZB G dHG) (.eqRefl A) (snd_pair _ _))]
  rfl

private theorem sq_diff_sum_expand (F G dHF dHG : PTm 2) (p N r zF zG zDF zDG : PTm n) :
    let dF := inducedFlagData p N r zF zDF
    let dG := inducedFlagData p N r zG zDG
    Γ ⊢[PRAAx] ZT.eq
      ((sqZB (inducedDiffZB F G dHF dHG)).sum (size p N N) (pairT dF dG))
      ((inducedPairZB F F dHF dHF).sum (size p N N) (pairT dF dF) +
       (inducedPairZB G G dHG dHG).sum (size p N N) (pairT dG dG) -
       (ZT.ofNat two * (inducedPairZB F G dHF dHG).sum (size p N N) (pairT dF dG))) := by
  intro dF dG
  let fA : ZB := ⟨((inducedPairZB F F dHF dHF).val (var 0) (pairT (fstT (var 1)) (fstT (var 1)))).pos,
                  ((inducedPairZB F F dHF dHF).val (var 0) (pairT (fstT (var 1)) (fstT (var 1)))).neg⟩
  let gA : ZB := ⟨((inducedPairZB G G dHG dHG).val (var 0) (pairT (sndT (var 1)) (sndT (var 1)))).pos,
                  ((inducedPairZB G G dHG dHG).val (var 0) (pairT (sndT (var 1)) (sndT (var 1)))).neg⟩
  let cA : ZB := ⟨(ZT.ofNat two * (inducedPairZB F G dHF dHG).val (var 0) (var 1)).pos,
                  (ZT.ofNat two * (inducedPairZB F G dHF dHG).val (var 0) (var 1)).neg⟩
  apply ZT.derive
  have hcongr_sq : ZT.toZ Γ ((sqZB (inducedDiffZB F G dHF dHG)).sum (size p N N) (pairT dF dG)) =
      ZT.toZ Γ (((fA + gA) + (-cA)).sum (size p N N) (pairT dF dG)) := by
    refine ZB.toZ_sum_congr (sqZB (inducedDiffZB F G dHF dHG)) ((fA + gA) + (-cA))
      (pairT dF dG) (pairT dF dG) (size p N N) ?_
    ipra_enter [_hA] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG
    let zDF1 := Syn.shift zDF; let zDG1 := Syn.shift zDG
    let ΔA := lt (var 0) (size p1 N1 N1) :: List.map Fm.shift Γ
    let A1 : PTm (n + 1) := var 0
    let dF1 := inducedFlagData p1 N1 r1 zF1 zDF1
    let dG1 := inducedFlagData p1 N1 r1 zG1 zDG1
    apply ZT.derive
    have hLHS : ZT.toZ ΔA ((sqZB (inducedDiffZB F G dHF dHG)).val A1 (pairT dF1 dG1)) =
        (ZT.toZ ΔA (inducedFlagPrimary F dHF p1 N1 r1 zF1 zDF1 A1) -
         ZT.toZ ΔA (inducedFlagPrimary G dHG p1 N1 r1 zG1 zDG1 A1)) *
        (ZT.toZ ΔA (inducedFlagPrimary F dHF p1 N1 r1 zF1 zDF1 A1) -
         ZT.toZ ΔA (inducedFlagPrimary G dHG p1 N1 r1 zG1 zDG1 A1)) := by
      rw [ZT.toZ_eq (sqZB_val_eq (inducedDiffZB F G dHF dHG) A1 (pairT dF1 dG1)), ZT.toZ_mul,
        ZT.toZ_eq (inducedDiffZB_val F G dHF dHG p1 N1 r1 zF1 zG1 zDF1 zDG1 A1), ZT.toZ_sub]
    have hf_eq : ZT.toZ ΔA (fA.val A1 (pairT dF1 dG1)) =
        ZT.toZ ΔA (inducedFlagPrimary F dHF p1 N1 r1 zF1 zDF1 A1) *
        ZT.toZ ΔA (inducedFlagPrimary F dHF p1 N1 r1 zF1 zDF1 A1) := by
      dsimp only [fA]
      simp only [zt_mk_val_eq, ZB.subst_val, subst_pairT, subst_fstT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := zb_val_congr_params (Γ := ΔA) (inducedPairZB F F dHF dHF) (.eqRefl A1)
        (congrPairT (fst_pair dF1 dG1) (fst_pair dF1 dG1))
      have h2 := inducedPairZB_val (Γ := ΔA) F F dHF dHF p1 N1 r1 zF1 r1 zF1 zDF1 zDF1 A1
      rw [ZT.toZ_eq h1, ZT.toZ_eq h2, ZT.toZ_mul]
    have hg_eq : ZT.toZ ΔA (gA.val A1 (pairT dF1 dG1)) =
        ZT.toZ ΔA (inducedFlagPrimary G dHG p1 N1 r1 zG1 zDG1 A1) *
        ZT.toZ ΔA (inducedFlagPrimary G dHG p1 N1 r1 zG1 zDG1 A1) := by
      dsimp only [gA]
      simp only [zt_mk_val_eq, ZB.subst_val, subst_pairT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := zb_val_congr_params (Γ := ΔA) (inducedPairZB G G dHG dHG) (.eqRefl A1)
        (congrPairT (snd_pair dF1 dG1) (snd_pair dF1 dG1))
      have h2 := inducedPairZB_val (Γ := ΔA) G G dHG dHG p1 N1 r1 zG1 r1 zG1 zDG1 zDG1 A1
      rw [ZT.toZ_eq h1, ZT.toZ_eq h2, ZT.toZ_mul]
    have hfg_eq : ZT.toZ ΔA (cA.val A1 (pairT dF1 dG1)) =
        2 * (ZT.toZ ΔA (inducedFlagPrimary F dHF p1 N1 r1 zF1 zDF1 A1) *
             ZT.toZ ΔA (inducedFlagPrimary G dHG p1 N1 r1 zG1 zDG1 A1)) := by
      dsimp only [cA]
      simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, two, one, PTm.subst_succ, PTm.subst_zero,
        ZT.toZ_mul, ZT.toZ_ofNat]
      have h2 := inducedPairZB_val (Γ := ΔA) F G dHF dHG p1 N1 r1 zF1 r1 zG1 zDF1 zDG1 A1
      rw [ZT.toZ_eq h2, ZT.toZ_mul]; simp; ring
    have hRHS : ZT.toZ ΔA (((fA + gA) + (-cA)).val A1 (pairT dF1 dG1)) =
        ZT.toZ ΔA (fA.val A1 (pairT dF1 dG1)) + ZT.toZ ΔA (gA.val A1 (pairT dF1 dG1)) -
        ZT.toZ ΔA (cA.val A1 (pairT dF1 dG1)) := by
      have hv : ((fA + gA) + (-cA)).val A1 (pairT dF1 dG1) =
          (fA.val A1 (pairT dF1 dG1) + gA.val A1 (pairT dF1 dG1)) + (-cA.val A1 (pairT dF1 dG1)) := by
        show ZT.mk (inst2 (addBody (addBody fA.pos gA.pos) cA.neg) A1 (pairT dF1 dG1))
          (inst2 (addBody (addBody fA.neg gA.neg) cA.pos) A1 (pairT dF1 dG1)) =
          ZT.mk ((inst2 fA.pos A1 (pairT dF1 dG1) + inst2 gA.pos A1 (pairT dF1 dG1)) + inst2 cA.neg A1 (pairT dF1 dG1))
            ((inst2 fA.neg A1 (pairT dF1 dG1) + inst2 gA.neg A1 (pairT dF1 dG1)) + inst2 cA.pos A1 (pairT dF1 dG1))
        simp only [inst2_addBody]
      rw [hv, ZT.toZ_add, ZT.toZ_add, ZT.toZ_neg]; ring
    have hmain : ZT.toZ ΔA ((sqZB (inducedDiffZB F G dHF dHG)).val A1 (pairT dF1 dG1)) =
        ZT.toZ ΔA (((fA + gA) + (-cA)).val A1 (pairT dF1 dG1)) := by
      rw [hLHS, hRHS, hf_eq, hg_eq, hfg_eq]; ring
    dsimp only [ΔA, A1, p1, N1, r1, zF1, zG1, zDF1, zDG1, dF1, dG1, dF, dG, Syn.shift] at hmain ⊢
    simp only [subst_inducedFlagData] at hmain ⊢
    exact hmain
  rw [hcongr_sq, ZB.toZ_sum_add, ZB.toZ_sum_add, ZB.toZ_sum_neg]
  have hf_sum : ZT.toZ Γ (fA.sum (size p N N) (pairT dF dG)) =
      ZT.toZ Γ ((inducedPairZB F F dHF dHF).sum (size p N N) (pairT dF dF)) := by
    refine ZB.toZ_sum_congr fA (inducedPairZB F F dHF dHF) (pairT dF dG) (pairT dF dF) (size p N N) ?_
    ipra_enter [_hA] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
    apply ZT.derive; dsimp only [fA]
    simp only [zt_mk_val_eq, ZB.subst_val, subst_pairT, subst_fstT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ZT.toZ_eq (zb_val_congr_params (inducedPairZB F F dHF dHF) (.eqRefl _) (congrPairT (fst_pair _ _) (fst_pair _ _)))
  have hg_sum : ZT.toZ Γ (gA.sum (size p N N) (pairT dF dG)) =
      ZT.toZ Γ ((inducedPairZB G G dHG dHG).sum (size p N N) (pairT dG dG)) := by
    refine ZB.toZ_sum_congr gA (inducedPairZB G G dHG dHG) (pairT dF dG) (pairT dG dG) (size p N N) ?_
    ipra_enter [_hA] using [subst_lt, subst_size, subst_pairT, subst_inducedFlagData, ZT.subst_eq, ZB.subst_val]
    apply ZT.derive; dsimp only [gA]
    simp only [zt_mk_val_eq, ZB.subst_val, subst_pairT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ZT.toZ_eq (zb_val_congr_params (inducedPairZB G G dHG dHG) (.eqRefl _) (congrPairT (snd_pair _ _) (snd_pair _ _)))
  have hc_sum : ZT.toZ Γ (cA.sum (size p N N) (pairT dF dG)) =
      2 * ZT.toZ Γ ((inducedPairZB F G dHF dHG).sum (size p N N) (pairT dF dG)) := by
    have h := ZB.toZ_sum_scale (Γ := Γ) cA (inducedPairZB F G dHF dHG) (ZT.ofNat two) (size p N N) (pairT dF dG) (pairT dF dG) (by
      ipra_enter [_hA] using [subst_lt, subst_size, subst_pairT, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
      dsimp only [cA]
      simp only [zt_mk_val_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, two, one, PTm.subst_succ, PTm.subst_zero]
      exact zt_eq_refl)
    rw [h, ZT.toZ_ofNat]; simp [two, one]; ring
  rw [hf_sum, hg_sum, hc_sum, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  simp [two, one]; ring

/-- 13. **Master Theorem — Pointwise Order-Independence of Parabolically Induced Primary Flag
Class Functions on `GL_N(𝔽_p)`**:
for any two positive-step flags `(F, G)` over `𝔽_p^N` whose step widths and squarefree primary
labels are related by a permutation `σ` on `{0, …, r − 1}`, their induced primary class functions
agree identically at every matrix `A < size p N N`. -/
theorem inducedFlagPrimary_order_independent {F G dHF dHG multF σ σInv : PTm 2}
    {p N r zF zG zDF zDG zMF zS zSI : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hperm : Γ ⊢[PRAAx] isPermPair σ σInv r zS zSI)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hmatch_w : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (inst2 σ (var 0) (Syn.shift zS))))
    (hmatch_dH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 dHF (var 0) (Syn.shift zDF) ≐ inst2 dHG (inst2 σ (var 0) (Syn.shift zS)) (Syn.shift zDG))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      ZT.eq
        (inducedFlagPrimary F dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zDF) (var 0))
        (inducedFlagPrimary G dHG (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zG) (Syn.shift zDG) (var 0))) := by
  let diffZB : ZB := inducedDiffZB F G dHF dHG
  have hdiff_val : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' N' r' zF' zG' zDF' zDG' A : PTm m),
      Δ ⊢[PRAAx] ZT.eq
        (diffZB.val A (pairT (inducedFlagData p' N' r' zF' zDF') (inducedFlagData p' N' r' zG' zDG')))
        (inducedFlagPrimary F dHF p' N' r' zF' zDF' A - inducedFlagPrimary G dHG p' N' r' zG' zDG' A) :=
    fun p' N' r' zF' zG' zDF' zDG' A => inducedDiffZB_val F G dHF dHG p' N' r' zF' zG' zDF' zDG' A
  -- Squarefreeness & factor specification for G
  have hsqfG : Γ ⊢[PRAAx] boundedInjective (canonPair dHG) r zDG := by
    unfold boundedInjective
    ipra_enter [hj1] with [hperm, hsqfF, hmatch_dH]
      using [subst_lt, subst_isPermPair, subst_boundedInjective]
    ipra_enter [hj2, heq] with [hperm, hsqfF, hmatch_dH, hj1]
      using [subst_lt, subst_inst2, subst_isPermPair, subst_boundedInjective]
    have hp1 := isPermPair_at hperm hj1
    have hp2 := isPermPair_at hperm hj2
    have hm1 := Prf.allE (inst2 σInv (var 1) (Syn.shift (Syn.shift zSI))) hmatch_dH
    have hm2 := Prf.allE (inst2 σInv (var 0) (Syn.shift (Syn.shift zSI))) hmatch_dH
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hm1 hm2
    have h1 := (hm1.impE hp1.andE₂.andE₁).eqTrans (congrInst2 dHG hp1.andE₂.andE₂.andE₂ (.eqRefl _))
    have h2 := (hm2.impE hp2.andE₂.andE₁).eqTrans (congrInst2 dHG hp2.andE₂.andE₂.andE₂ (.eqRefl _))
    let r2 := Syn.shift (Syn.shift r)
    let zDF2 := Syn.shift (Syn.shift zDF)
    let zDG2 := Syn.shift (Syn.shift zDG)
    let zSI2 := Syn.shift (Syn.shift zSI)
    let Δ2 := (inst2 (canonPair dHG) (var 1) zDG2 ≐ inst2 (canonPair dHG) (var 0) zDG2) ::
      lt (var 0) r2 :: lt (var 1) r2 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hc1 : Δ2 ⊢[PRAAx]
        inst2 (canonPair dHF) (inst2 σInv (var 1) zSI2) zDF2 ≐
        inst2 (canonPair dHG) (var 1) zDG2 := by
      rw [inst2_canonPair_local, inst2_canonPair_local]
      exact congrPairT (fst_congr h1) (snd_congr h1)
    have hc2 : Δ2 ⊢[PRAAx]
        inst2 (canonPair dHF) (inst2 σInv (var 0) zSI2) zDF2 ≐
        inst2 (canonPair dHG) (var 0) zDG2 := by
      rw [inst2_canonPair_local, inst2_canonPair_local]
      exact congrPairT (fst_congr h2) (snd_congr h2)
    have hinj := bounded_injective_at (canonPair dHF) r2 zDF2
      (inst2 σInv (var 1) zSI2) (inst2 σInv (var 0) zSI2) hsqfF hp1.andE₂.andE₁ hp2.andE₂.andE₁
      (hc1.eqTrans ((heq : Δ2 ⊢[PRAAx] _).eqTrans hc2.eqSymm))
    exact hp1.andE₂.andE₂.andE₂.eqSymm.eqTrans ((congrInst2 σ hinj (.eqRefl _)).eqTrans hp2.andE₂.andE₂.andE₂)
  let multG : PTm 2 := inst2 multF (inst2 σInv (var 0) (fstT (var 1))) (sndT (var 1))
  let zMG := pairT zSI zMF
  have hmultG_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i zSI' zMF' : PTm m),
      Δ ⊢[PRAAx] inst2 multG i (pairT zSI' zMF') ≐ inst2 multF (inst2 σInv i zSI') zMF' := by
    intro m Δ i zSI' zMF'
    change Δ ⊢[PRAAx] Syn.subst ![i, pairT zSI' zMF'] multG ≐ _
    simp only [multG, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrInst2 multF (congrInst2 σInv (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)
  have hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0) ≐
        fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)) := by
    ipra_enter [hj] with [hperm, hspecF, hmatch_w, hmatch_dH]
      using [subst_lt, subst_le, subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        subst_pairT, subst_isPermPair]
    have hpj := isPermPair_at hperm hj
    have hi_lt := hpj.andE₂.andE₁
    let i := inst2 σInv (var 0) (Syn.shift zSI)
    have hsp := Prf.allE i hspecF
    have hmw := Prf.allE i hmatch_w
    have hmd := Prf.allE i hmatch_dH
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hsp hmw hmd
    have hsi := hsp.impE hi_lt
    have hd_eq := (hmd.impE hi_lt).eqTrans (congrInst2 dHG hpj.andE₂.andE₂.andE₂ (.eqRefl _))
    have hw_eq := (hmw.impE hi_lt).eqTrans (congrInst2 (flagStepWidth G) hpj.andE₂.andE₂.andE₂ (.eqRefl _))
    have hm_eq := hmultG_at (Δ := lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ)
      (var 0) (Syn.shift zSI) (Syn.shift zMF)
    have hm_eq' : lt (var 0) (Syn.shift r) :: List.map Fm.shift Γ ⊢[PRAAx]
        inst2 multG (var 0) (Syn.shift zMG) ≐ inst2 multF i (Syn.shift zMF) := by
      simpa only [zMG, i, Syn.shift, subst_pairT] using hm_eq
    refine .andI (valid_congr_args (.eqRefl _) (fst_congr hd_eq) (snd_congr hd_eq) hsi.andE₁)
      (.andI (.impI (hsi.andE₂.andE₁.wk.impE (.andI ((fst_congr hd_eq.wk).eqTrans Prf.hyp0.andE₁)
          ((snd_congr hd_eq.wk).eqTrans Prf.hyp0.andE₂))))
        (.andI (le_congr (.eqRefl one) hm_eq'.eqSymm hsi.andE₂.andE₂.andE₁)
          (hw_eq.eqSymm.eqTrans (hsi.andE₂.andE₂.andE₂.eqTrans (congrMul (fst_congr hd_eq) hm_eq'.eqSymm)))))
  -- Equality of clearing factors, multiplicities, and stabilizer orders
  have hmw_plain : Γ ⊢[PRAAx] matchWidths (flagStepWidth F) (flagStepWidth G) σ r
      (flagData p N zF) (flagData p N zG) zS := by
    unfold matchWidths
    ipra_enter [hi] with [hmatch_w] using [subst_lt, subst_inst2, subst_flagData]
    have hm := Prf.allE (var 0) hmatch_w
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_flagStepWidthVal,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hm
    exact hm.impE hi
  have hC_eq := clearFactor_prod_perm_eq (p := p) hperm hmw_plain
  have hM_eq' : Γ ⊢[PRAAx] ap2 (prodF multG) r zMG ≐ ap2 (prodF multF) r zMF := by
    refine natProd_reindex_bij (isPermPair_symm hperm) ?_
    ipra_enter [hj] using [subst_lt, subst_inst2, subst_pairT]
    simpa only [zMG, Syn.shift, subst_pairT] using hmultG_at (var 0) (Syn.shift zSI) (Syn.shift zMF)
  have hstab_eq := parabolicStabOrder_perm_eq (le_trans Common.one_le_two hp.andE₁) hperm hmw_plain
  -- Combine self-norms and cross-pairing
  let C := ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))
  let M := ap2 (prodF multF) r zMF
  let stab := parabolicStabOrder (flagStepWidth F) p r (flagData p N zF)
  let dF := inducedFlagData p N r zF zDF
  let dG := inducedFlagData p N r zG zDG
  have hFF := inducedFlagPrimary_squarefree_self_norm_cleared hp hF hsqfF hspecF
  have hGG := inducedFlagPrimary_squarefree_self_norm_cleared hp hG hsqfG hspecG
  have hFG := inducedFlagPrimary_permuted_pairing_cleared hp hF hG hperm hsqfF hspecF hmatch_w hmatch_dH
  have hsq_expand : Γ ⊢[PRAAx] ZT.eq
      ((sqZB diffZB).sum (size p N N) (pairT dF dG))
      ((inducedPairZB F F dHF dHF).sum (size p N N) (pairT dF dF) +
       (inducedPairZB G G dHG dHG).sum (size p N N) (pairT dG dG) -
       (ZT.ofNat two * (inducedPairZB F G dHF dHG).sum (size p N N) (pairT dF dG))) :=
    sq_diff_sum_expand F G dHF dHG p N r zF zG zDF zDG
  have hC_mul_zero : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C * (sqZB diffZB).sum (size p N N) (pairT dF dG)) (ZT.ofNat zero) := by
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_eq hsq_expand, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    have hGG' : ZT.toZ Γ (ZT.ofNat C) * ZT.toZ Γ ((inducedPairZB G G dHG dHG).sum (size p N N) (pairT dG dG)) =
        ZT.toZ Γ (ZT.ofNat (M * glOrder p N * (stab * stab))) := by
      have h0 := ZT.toZ_eq hGG
      rw [ZT.toZ_mul] at h0
      have hC_z : ZT.toZ Γ (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth G))) r (pairT p (flagData p N zG)))) =
          ZT.toZ Γ (ZT.ofNat C) := by
        dsimp only [C]; simp only [ZT.toZ_ofNat, natEq hC_eq.eqSymm]
      have hR_z : ZT.toZ Γ (ZT.ofNat (ap2 (prodF multG) r zMG * glOrder p N *
            (parabolicStabOrder (flagStepWidth G) p r (flagData p N zG) *
             parabolicStabOrder (flagStepWidth G) p r (flagData p N zG)))) =
          ZT.toZ Γ (ZT.ofNat (M * glOrder p N * (stab * stab))) := by
        have heq_r : Γ ⊢[PRAAx] ap2 (prodF multG) r zMG * glOrder p N *
            (parabolicStabOrder (flagStepWidth G) p r (flagData p N zG) *
             parabolicStabOrder (flagStepWidth G) p r (flagData p N zG)) ≐
            M * glOrder p N * (stab * stab) :=
          congrMul (congrMul hM_eq' (.eqRefl _)) (congrMul hstab_eq.eqSymm hstab_eq.eqSymm)
        simp only [ZT.toZ_ofNat, natEq heq_r]
      rw [hC_z, hR_z] at h0
      exact h0
    have hFF' := ZT.toZ_eq hFF; rw [ZT.toZ_mul] at hFF'
    have hFG' := ZT.toZ_eq hFG; rw [ZT.toZ_mul] at hFG'
    have h2n : ZT.toZ Γ (ZT.ofNat two) = 2 := by simp [ZT.toZ_ofNat, two, one]; ring
    rw [h2n, ZT.toZ_ofNat zero, Q.mk_zero, map_zero]
    dsimp only [C] at hFF' hGG' hFG' ⊢
    rw [ZT.toZ_ofNat] at hFF' hGG' hFG'
    linear_combination hFF' + hGG' - 2 * hFG'
  have hC_ne : Γ ⊢[PRAAx] neg (ZT.eq (ZT.ofNat C) (ZT.natLit 0)) := by
    refine .impI ?_
    have hC1 := clearFactor_prod_one_le (flagStepWidth F) (r := r) (x := flagData p N zF) hp.andE₁
    have hC0 : (ZT.eq (ZT.ofNat C) (ZT.natLit 0) :: Γ) ⊢[PRAAx] C ≐ zero := zt_eq_ofNat_iff_eq Prf.hyp0
    exact one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) hC0 hC1.wk) (zero_le one))
  have hsq_zero : Γ ⊢[PRAAx] ZT.eq ((sqZB diffZB).sum (size p N N) (pairT dF dG)) (ZT.ofNat zero) :=
    zt_mul_cancel_left hC_ne hC_mul_zero
  have hall_diff := zt_sum_sq_eq_zero_iff diffZB (size p N N) (pairT dF dG) hsq_zero
  ipra_enter [hA] with [hall_diff]
    using [subst_lt, subst_size, subst_inducedFlagPrimary, subst_pairT, subst_inducedFlagData, ZT.subst_eq]
  have hd := Prf.allE (var (0 : Fin (n + 1))) hall_diff
  simp only [Fm.subst_imp, subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat,
    subst_pairT, Syn.subst_var, Syn.inst_zero,
    subst_up_shift_raw, subst_inst_shift_raw, PTm.subst_zero] at hd
  have hd' : (lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ) ⊢[PRAAx]
      ZT.eq (diffZB.val (var 0)
        (pairT (inducedFlagData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift zDF))
               (inducedFlagData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zG) (Syn.shift zDG))))
        (ZT.ofNat zero) := by
    have h := hd.impE hA
    have h0 : Syn.subst (Syn.inst (var (0 : Fin (n + 1))))
        (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))) (0 : Fin (n + 1))) = (var 0 : PTm (n + 1)) := by
      simp [Syn.up, Syn.subst_var, Syn.inst_zero]
    rw [h0] at h
    simpa only [dF, dG, Syn.shift, subst_inducedFlagData] using h
  have hz := zt_eq_trans (zt_eq_symm (hdiff_val (Syn.shift p) (Syn.shift N) (Syn.shift r)
    (Syn.shift zF) (Syn.shift zG) (Syn.shift zDF) (Syn.shift zDG) (var 0))) hd'
  apply ZT.derive
  have hz' := ZT.toZ_eq hz
  rw [ZT.toZ_sub, ZT.toZ_ofNat zero, Q.mk_zero, map_zero] at hz'
  dsimp only [Syn.shift] at hz' ⊢
  exact sub_eq_zero.mp hz'

end LeanProofs.IPRA.Algebra.FiniteFields.FlagOrderIndependence
