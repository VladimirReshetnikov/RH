import IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockDiagFactorization
import IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit

/-! # Concrete two-flag primary pairing evaluation, dichotomy & squarefree collapse in `GL_N(𝔽_p)`

General finite-field linear-algebra module (`0` direct or transitive `GRH/` file imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) combining `FiniteFieldTwoFlagPrimaryPairing` (Wave 88) and
`FiniteFieldBlockDiagFactorization` (Wave 89) into the complete concrete two-flag
primary-pairing evaluation on `Stab(F) ∩ Stab(G)`:

1. **Section 1 — Signed-product bijection reindexing & rectangular `subBlock` algebra** (4 theorems):
   - `zprod_reindex_bij`
   - `subBlock_lt`
   - `subBlock_at`
   - `subBlock_mul_of_support`
2. **Section 2 — Two-flag swap symmetry, unsplit cell intervals & `G`-block conjugacy** (4 theorems):
   - `twoFlag_cellDim_swap_eq`
   - `unsplit_row_col_interval_eq`
   - `unsplit_flagDiagBlock_G_conjugate_twoFlag`
   - `unsplit_flagDiagBlock_F_G_conjugate`
3. **Section 3 — Split-row/col vanishing, mismatch vanishing & unsplit evaluation** (4 theorems):
   - `twoFlag_primary_pairing_split_row_offDiag_zero`
   - `twoFlag_primary_pairing_split_col_offDiag_zero`
   - `twoFlag_primary_pairing_unsplit_mismatch_zero`
   - `twoFlag_primary_pairing_unsplit_matched_cleared`
4. **Section 4 — Full concrete pairing dichotomy & squarefree self-pairing collapse** (2 theorems):
   - `twoFlag_primary_pairing_dichotomy`
   - `twoFlag_squarefree_self_pairing_dichotomy` -/

set_option autoImplicit false

open private diagBlock_congr_all primaryValue_congr_all twoFlagPrimaryPairZB_val
  flagStepPrimaryZB_val skipFactorZB_eq skipFactorZB_ne
  flagStep_bounds twoFlag_row_bounds_eq_flagStep flagBasis_spec_at
  flagBasis_prefix_col_in_subspace flagBasis_coord_lower_zero
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagPrimaryPairing
open private twoFlag_mbu_iff_preserves isFlag_imp_N_zero isFlag_preserves_of_N_zero
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
open private twoFlagJointStabInd_cases indScaleZB_val
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation
open private maskedBlockUpperInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular
open private maskedBlockUpperGLInd_cases maskedBlockUpperGLInd_eq_one_iff_local
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockDiagFactorization

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry entry_lt unit subst_unit unit_lt
   mul subst_mul mul_unit unit_mul mul_eq mul_lt mul_assoc mul_at factor args
   conjugate subst_conjugate conjugate_lt conjugate_inverse
   basisChange subst_basisChange basisChange_reverse
   frameInverse subst_frameInverse frameInverse_spec
   agree sameColumn ext dot
   horizontal horizontal_parts horizontal_left horizontal_right
   upperPart subst_upperPart upperPart_at upperPart_lt
   lowerPart subst_lowerPart lowerPart_at lowerPart_lt)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (subspaceDim subst_subspaceDim interInd interInd_ne_zero_iff
   colVec subst_colVec colVec_lt
   subOf subst_subOf subOf_at subspace_dim_le_of_subset subspace_eq_of_subset_dim_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag preservesFlag subst_preservesFlag isFlag_subspace isFlag_le
   entry_colVec_eq colVec_mul_eq
   flagBasisIter subst_flagBasisIter flagBasis_spec flag_stabilizer_entry_zero)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting
  (cellDimBody cellDim_at cellDim_rectSum)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagDimTable twoFlagDimTable_at twoFlagData subst_twoFlagData
   twoFlag_gridZeroLeft twoFlag_gridZeroTop twoFlag_gridSupermod
   twoFlag_dimTable_right_edge twoFlag_dimTable_bottom_edge
   twoFlagBasisIter subst_twoFlagBasisIter
   twoFlagBasis subst_twoFlagBasis twoFlagBasisInv subst_twoFlagBasisInv
   twoFlagBasis_spec colCellIdx subst_colCellIdx colCellIdx_spec colCellIdx_eq_of_interval)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles
  (twoFlag_rect_coord_vanish twoFlag_concrete_joint_stabilizer_entry_zero)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (mbuData subst_mbuData isBoolBlockMask maskedBlockUpperGLInd subst_isMaskedBlockUpper)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (lexCellWidth lexDomMask lexDomMask_isBool maskedBlockUpper_twoFlag_card
   twoFlagJointStabData subst_twoFlagJointStabData twoFlagJointStabInd
   compSum_twoFlag_eq_iter blockOf_twoFlag_eq_colCellIdx
   twoFlagJointStabInd_eq_one_iff twoFlag_joint_stabilizer_card)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagData subst_flagData flagStepWidth compSum_flagStepWidth_eq_dim compSum_flagStepWidth_eq_iter
   flagStabInd flagStabData twoFlag_rowSum_eq_flagStepWidth twoFlag_colSum_eq_flagStepWidth
   flag_stabilizer_card_eq_rowParabolic flagStepWidth_at)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (diagBlock subst_diagBlock diagBlock_lt diagBlock_at primary_conjugate_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
  (indScaleZB rowSplitPre rowSplitLeft rowSplitRight rowSplitPost twoFlag_row_split_sum_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
  (flagStepWidthVal subst_flagStepWidthVal flagDiagBlock subst_flagDiagBlock
   skipFactorZB flagStepPrimaryZB zprod_extract_factor primaryValue_flagDiagBlock_eq_twoFlag
   flagPrimaryProd subst_flagPrimaryProd flagPrimaryProd_val
   twoFlagPrimaryPairData subst_twoFlagPrimaryPairData twoFlagPrimaryPairZB
   twoFlag_primary_pairing_split_row_zero twoFlag_primary_pairing_split_col_zero
   twoFlag_primary_pairing_distinct_matched_zero)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization
  (conjFuncZB conjFuncZB_val mbuDiagBlock subst_mbuDiagBlock
   mbuDiagFactorZB mbuDiagFactorZB_val mbuDiagProdZB mbuDiagProdZB_val mbuPrimarySqFactorZB
   mbuPrimarySqFactorZB_val_pos mbuPrimarySqFactorZB_val_zero
   clearFactor clearFactor_at_pos clearFactor_at_zero
   multFactor multFactor_at_pos multFactor_at_zero
   twoFlag_jointStab_signed_sum_to_mbu maskedBlockUpper_primary_sq_sum_cleared)
open LeanProofs.IPRA.Algebra.FiniteFields (primaryValue subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum vecSum vecOffDiag vecOffDiagBody vecOffDiagBody_at parabolicStabOrder)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal cellVal_congr transposeCell transposeCell_at
   rowSum subst_rowSum colSum subst_colSum rowOffDiag subst_rowOffDiag colOffDiag subst_colOffDiag
   rowMatch subst_rowMatch colMatch subst_colMatch
   rowMatchBody colMatchBody inst2_rowMatchBody inst2_colMatchBody
   unsplitRows subst_unsplitRows unsplitCols subst_unsplitCols
   unsplitRows_at unsplitCols_at unsplit_row_col_roundtrip unsplit_col_row_roundtrip
   unsplit_two_flag_bijection labelCompat subst_labelCompat labelCompat_at
   squarefree_self_matching_id)
open LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer
  (twoFlagStabOrder twoFlag_diagonal_stabilizer)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_zero zprod_succ zprod_ext)
open LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction
  (zprod_mul_distrib zprod_ofNat_eq_prod)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto subst_boundedInto bounded_into_at
   boundedInjective subst_boundedInjective bounded_injective_at
   boundedLeftInv subst_boundedLeftInv bounded_left_inv_at)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB exB ex_cases ex_elim ex_none one_ne_zero wit)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_eta)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq sum_const_of prod_one_of_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic & congruence helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := PTm.subst_num σ 1

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_sg_local {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst σ (sg t) = sg (Syn.subst σ t) := by
  simp only [sg, PTm.subst_monus, subst_one_local]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [compSum, subst_ap2]

private theorem subst_prime_local {k r : ℕ} (σ : Fin k → PTm r) (p : PTm k) :
    (prime p).subst σ = prime (Syn.subst σ p) := by
  simp only [prime, two, dvd, Fm.subst_and, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot,
    Fm.subst_eq, subst_le, subst_lt, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem subst_rowSplitPre_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i s zA : PTm k) :
    Syn.subst σ (rowSplitPre A i s zA) =
      rowSplitPre A (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp only [rowSplitPre, subst_compSum_local, PTm.subst_mul, subst_pairT]

private theorem subst_rowSplitLeft_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i c s zA : PTm k) :
    Syn.subst σ (rowSplitLeft A i c s zA) =
      rowSplitLeft A (Syn.subst σ i) (Syn.subst σ c) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp only [rowSplitLeft, subst_ap2, PTm.subst_mul, subst_pairT]

private theorem subst_rowSplitRight_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i c s zA : PTm k) :
    Syn.subst σ (rowSplitRight A i c s zA) =
      rowSplitRight A (Syn.subst σ i) (Syn.subst σ c) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp only [rowSplitRight, subst_ap2, PTm.subst_monus, PTm.subst_mul, PTm.subst_add, subst_pairT]

private theorem subst_rowSplitPost_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (rr i s zA : PTm k) :
    Syn.subst σ (rowSplitPost A rr i s zA) =
      rowSplitPost A (Syn.subst σ rr) (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp only [rowSplitPost, subst_ap2, PTm.subst_monus, PTm.subst_mul, PTm.subst_succ, subst_pairT]

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i => var i.succ) t := rfl

private theorem subst_inst_up_shift {m : ℕ} (s : PTm (m + 1)) (t : PTm m) :
    Syn.subst (Syn.inst s) (Syn.subst (Syn.up (fun i : Fin m => var i.succ))
      (Syn.subst (fun i : Fin m => var i.succ) t)) =
    Syn.subst (fun i : Fin m => var i.succ) t := by
  rw [Syn.subst_subst, Syn.subst_subst]; congr 1

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {m : ℕ} (t x : PTm m) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i => var i.succ) x) = x :=
  Syn.subst_inst_shift t x

private theorem up_inst_one {m : ℕ} (t : PTm m) :
    Syn.up (Syn.inst t) (1 : Fin (m + 2)) = Syn.shift t := rfl

private theorem subst_up_shift_inst_raw {m : ℕ} (t : PTm m) (x : PTm (m + 1)) :
    Syn.subst (Syn.up (Syn.inst t)) (Syn.subst (Syn.up (fun i => var i.succ)) x) = x := by
  rw [Syn.subst_subst]
  have hfn : (fun i : Fin (m + 1) =>
      Syn.subst (Syn.up (Syn.inst t)) (Syn.up (fun j : Fin m => var j.succ) i)) = var := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [Syn.up, Syn.inst, Syn.shift, Syn.subst_var]
  rw [hfn, Syn.subst_id]

private theorem up_zero_raw {m r : ℕ} (σ : Fin m → PTm r) : Syn.up σ 0 = var 0 := rfl
private theorem up_succ_raw {m r : ℕ} (σ : Fin m → PTm r) (i : Fin m) : Syn.up σ i.succ = Syn.shift (σ i) := rfl
private theorem up_one_raw {m r : ℕ} (σ : Fin (m + 1) → PTm r) : Syn.up σ (1 : Fin (m + 2)) = Syn.shift (σ 0) := rfl
private theorem var_succ_zero {m : ℕ} : (var (Fin.succ (0 : Fin (m + 1))) : PTm (m + 2)) = var 1 := rfl
private theorem var_succ_succ_zero {m : ℕ} : (var (Fin.succ (Fin.succ (0 : Fin (m + 1)))) : PTm (m + 3)) = var 2 := rfl
private theorem var_succ_one {m : ℕ} : (var (Fin.succ (1 : Fin (m + 2))) : PTm (m + 3)) = var 2 := rfl
private theorem inst_two_raw {m : ℕ} (t : PTm (m + 2)) : Syn.inst t (2 : Fin (m + 3)) = var 1 := rfl
private theorem inst_succ_raw {m : ℕ} (t : PTm m) (k : Fin m) : Syn.inst t k.succ = var k := rfl
private theorem subst_shift_shift_raw {m : ℕ} (x : PTm m) :
    Syn.subst (fun i : Fin (m + 1) => var i.succ) (Syn.subst (fun i : Fin m => var i.succ) x) =
      Syn.subst (fun i : Fin m => var i.succ.succ) x := by
  rw [Syn.subst_subst]; rfl

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by ipra_rw [h] using [subst_sndT]

private theorem pair_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_pairT]

private theorem monus_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_monus]

private theorem quo_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] quo a₁ b₁ ≐ quo a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_quo_local]

private theorem rem_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] rem a₁ b₁ ≐ rem a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_rem_local]

private theorem entry_congr_all {p₁ p₂ N₁ N₂ M₁ M₂ r₁ r₂ c₁ c₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂)
    (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p₁ N₁ M₁ r₁ c₁ ≐ entry p₂ N₂ M₂ r₂ c₂ := by
  ipra_rw [hp, hN, hM, hr, hc] using [subst_entry]

private theorem sg_of_zero {t : PTm n} (h : Γ ⊢[PRAAx] t ≐ zero) :
    Γ ⊢[PRAAx] sg t ≐ zero := by
  ipra_rw [h] using [subst_sg_local]; exact sg_zero

private theorem sg_of_one_le {t : PTm n} (h : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] sg t ≐ one := by
  have hs : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le h
  ipra_rw [hs] using [subst_sg_local]; exact sg_succ _

private theorem monus_eq_zero_of_le_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus a b ≐ zero :=
  (monus_congr (.eqRefl a) (eq_add_of_le h)).eqTrans (monus_add a (monus b a))

private theorem pos_monus_of_lt_local {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one (monus b a) := by
  have h1 : Γ ⊢[PRAAx] succ a + monus b (succ a) ≐ b := (eq_add_of_le h).eqSymm
  have h2 : Γ ⊢[PRAAx] a + succ (monus b (succ a)) ≐ b :=
    (add_succ a _).eqTrans ((succ_add a _).eqSymm.eqTrans h1)
  have heq : Γ ⊢[PRAAx] monus b a ≐ succ (monus b (succ a)) :=
    (monus_congr h2.eqSymm (.eqRefl a)).eqTrans (add_monus' _ a)
  exact le_congr (.eqRefl one) heq.eqSymm (Common.one_le_succ _)

private theorem lt_of_not_zero {a : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ zero)) :
    Γ ⊢[PRAAx] le one a :=
  .orE (zero_or_succ a)
    (.botE _ (h.wk.impE Prf.hyp0))
    (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred a)))

private theorem quo_add_mul_lt {a b s : PTm n} (hb : Γ ⊢[PRAAx] lt b s) :
    Γ ⊢[PRAAx] quo (a * s + b) s ≐ a ⋏ rem (a * s + b) s ≐ b := by
  have hs_pos : Γ ⊢[PRAAx] s ≐ succ (pred s) := Common.pos_of_one_le (lt_of_le_of_lt (zero_le b) hb)
  exact div_mod_unique_at hs_pos (by ipra_ring : Γ ⊢[PRAAx] a * s + b ≐ s * a + b) hb

private theorem size_pos_succ (p m k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] size p m k ≐ succ (pred (size p m k)) :=
  Common.pos_of_one_le (pw_one_le (pw_one_le h1 m) k)

private theorem not_lt_zero_local {a : PTm n} {φ : Fm PTm n} (h : Γ ⊢[PRAAx] lt a zero) :
    Γ ⊢[PRAAx] φ :=
  .botE φ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le a) h))

private theorem subst_vecSum {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (c x : PTm k) :
    Syn.subst σ (vecSum A c x) = vecSum A (Syn.subst σ c) (Syn.subst σ x) := by
  simp only [vecSum, subst_ap2]

private abbrev mat_mul_assoc :=
  @LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc

/-- Canonicalize a 2-variable label function through Cantor pairing `(fstT f, sndT f)`,
since `pairT` is not surjective on `ℕ`. -/
def canonPair (f : PTm 2) : PTm 2 := pairT (fstT f) (sndT f)

private theorem subst_canonPair {k r : ℕ} (σ : Fin k → PTm r) (f : PTm 2) (a b : PTm k) :
    Syn.subst σ (inst2 (canonPair f) a b) =
      inst2 (canonPair f) (Syn.subst σ a) (Syn.subst σ b) := by
  unfold canonPair
  simp only [inst2, subst_pairT, subst_fstT, subst_sndT]
  rw [show Syn.subst σ (Syn.subst ![a, b] f) = Syn.subst ![Syn.subst σ a, Syn.subst σ b] f from
    subst_inst2 σ f a b]

private theorem inst2_canonPair (f : PTm 2) (a b : PTm n) :
    inst2 (canonPair f) a b = pairT (fstT (inst2 f a b)) (sndT (inst2 f a b)) := by
  simp only [canonPair, inst2, subst_pairT, subst_fstT, subst_sndT]

private theorem ex2_conj_intro {p w A_G A_F Q Q_inv : PTm n}
    (h : Γ ⊢[PRAAx] basisChange p w Q_inv Q ⋏ (A_G ≐ conjugate p w Q Q_inv A_F)) :
    Γ ⊢[PRAAx] Fm.ex (Fm.ex (basisChange (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift w)) (var 1) (var 0) ⋏
      (Syn.shift (Syn.shift A_G) ≐ conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift w))
        (var 0) (var 1) (Syn.shift (Syn.shift A_F))))) := by
  refine Prf.exI Q_inv (Prf.exI Q ?_)
  simpa only [Fm.subst_and, Fm.subst_eq, subst_basisChange, subst_conjugate,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
    up_inst_one, subst_inst_shift_raw, subst_up_shift_inst_raw,
    shift_eq_subst, subst_up_shift_raw] using h

private theorem quo_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (quo t s) r := by
  have hs1 : Γ ⊢[PRAAx] le one s :=
    .orE (zero_or_succ s)
      (not_lt_zero_local (lt_congr (.eqRefl t) ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r)) h.wk))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred s)))
  have hdm := div_mod_at (x := t) (Common.pos_of_one_le hs1)
  have heq : Γ ⊢[PRAAx] s * quo t s + rem t s ≐ t := hdm.andE₁.eqSymm
  refine .orE (lt_or_le (quo t s) r) Prf.hyp0 ?_
  let Δq := le r (quo t s) :: Γ
  have hge : Δq ⊢[PRAAx] le r (quo t s) := Prf.hyp0
  have hmul : Δq ⊢[PRAAx] le (r * s) (s * quo t s) :=
    le_congr (mul_comm s r) (.eqRefl _) (mul_le_mul_left s hge)
  have hle : Δq ⊢[PRAAx] le (r * s) t :=
    le_trans hmul (le_congr (.eqRefl _) heq.wk (le_add_right (s * quo t s) (rem t s)))
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le h.wk hle))

private theorem rem_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (rem t s) s := by
  have hs1 : Γ ⊢[PRAAx] le one s :=
    .orE (zero_or_succ s)
      (not_lt_zero_local (lt_congr (.eqRefl t) ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r)) h.wk))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred s)))
  exact (div_mod_at (x := t) (Common.pos_of_one_le hs1)).andE₂

private theorem zt_toZ_ofNat_zero {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat zero) = 0 := by
  simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, sub_self]

private theorem zt_toZ_ofNat_one {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat one) = 1 := by
  simp only [ZT.ofNat, ZT.toZ, one, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one, sub_zero]
  ring

private theorem zt_eq_refl {a : ZT n} : Γ ⊢[PRAAx] ZT.eq a a := ZT.derive rfl

private theorem zt_eq_symm {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] ZT.eq b a := ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {a b c : ZT n}
    (h1 : Γ ⊢[PRAAx] ZT.eq a b) (h2 : Γ ⊢[PRAAx] ZT.eq b c) :
    Γ ⊢[PRAAx] ZT.eq a c := ZT.derive ((ZT.toZ_eq h1).trans (ZT.toZ_eq h2))

private theorem zt_mul_congr {a₁ a₂ b₁ b₂ : ZT n}
    (h1 : Γ ⊢[PRAAx] ZT.eq a₁ a₂) (h2 : Γ ⊢[PRAAx] ZT.eq b₁ b₂) :
    Γ ⊢[PRAAx] ZT.eq (a₁ * b₁) (a₂ * b₂) :=
  ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h1, ZT.toZ_eq h2])

private theorem zt_congr_zprod_len (f : ZB) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zprod f a x) (zprod f b x) := by
  ipra_rw [h] using [ZT.subst_eq, subst_zprod]
  exact zt_eq_refl

private theorem offBZB_val (f : ZB) (i M x : PTm n) :
    ZT.toZ Γ ((⟨offB f.pos, offB f.neg⟩ : ZB).val i (pairT M x)) =
      ZT.toZ Γ (f.val (M + i) x) := by
  simp only [ZB.toZ_val, natEq (inst2_offB_pair f.pos i M x), natEq (inst2_offB_pair f.neg i M x)]

private theorem zprod_split_add (f : ZB) (a b x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zprod f (a + b) x)
      (zprod f a x * zprod ⟨offB f.pos, offB f.neg⟩ b (pairT a x)) := by
  ipra_induct b using [PTm.subst_add, PTm.subst_zero, PTm.subst_succ,
    ZT.subst_eq, ZT.subst_mul, subst_zprod, subst_pairT]
  · apply ZT.derive
    rw [ZT.toZ_eq (zt_congr_zprod_len f (add_zero a) x),
      ZT.toZ_mul, ZT.toZ_eq (zprod_zero _ _), zt_toZ_ofNat_one, mul_one]
  · ipra_step [ih] using [PTm.subst_add, PTm.subst_zero, PTm.subst_succ,
      ZT.subst_eq, ZT.subst_mul, subst_zprod, subst_pairT]
    let b0 : PTm (n + 1) := var 0
    let a' := Syn.subst (fun i => var i.succ) a
    let x' := Syn.subst (fun i => var i.succ) x
    apply ZT.derive
    have hsucc_eq : ∀ {Δ' : List (Fm PTm (n + 1))},
        ZT.toZ Δ' (zprod f (a' + succ b0) x') = ZT.toZ Δ' (zprod f (succ (a' + b0)) x') :=
      fun {_} => ZT.toZ_eq (zt_congr_zprod_len f (add_succ a' b0) x')
    change ZT.toZ _ (zprod f (a' + succ b0) x') = _
    rw [hsucc_eq,
      ZT.toZ_eq (zprod_succ f (a' + b0) x'), ZT.toZ_mul,
      ZT.toZ_eq ih, ZT.toZ_mul, ZT.toZ_mul]
    rw [ZT.toZ_eq (zprod_succ ⟨offB f.pos, offB f.neg⟩ b0 (pairT a' x')), ZT.toZ_mul,
      offBZB_val f b0 a' x']
    ring

private theorem zprod_const_one_eq (f : ZB) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat one))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f N x) (ZT.ofNat one) := by
  have h1 : Γ ⊢[PRAAx] ZT.eq (zprod f N x) (zprod (ZB.ofNat (one : PTm 2)) N x) := by
    refine zprod_ext _ _ ?_
    ipra_enter [hi] with [h] using [subst_lt, ZT.subst_eq, ZB.subst_val]
    have hq := Prf.allE (var 0) h
    simp only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat,
      subst_one_local, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
    refine zt_eq_trans (hq.impE hi) (ZT.derive ?_)
    simp only [ZB.ofNat, ZB.val, inst2, subst_one_local, PTm.subst_zero, ZT.ofNat, ZT.toZ]
  refine zt_eq_trans h1 (zt_eq_trans (zprod_ofNat_eq_prod (one : PTm 2) N x) (ZT.derive ?_))
  have hp1 : Γ ⊢[PRAAx] ap2 (prodF (one : PTm 2)) N x ≐ one :=
    prod_one_of_bounded (one : PTm 2) x N (by
      ipra_enter [_hk]; simp only [inst2, subst_one_local]; exact .eqRefl one)
  simp only [ZT.ofNat, ZT.toZ, natEq hp1]

private theorem prod_extract_factor (f : PTm 2) {N skip x : PTm n}
    (hskip : Γ ⊢[PRAAx] lt skip N) :
    let skipF : PTm 2 :=
      let eqF := monus one (monus (var 0) (fstT (var 1)) + monus (fstT (var 1)) (var 0))
      eqF + monus one eqF * inst2 f (var 0) (sndT (var 1))
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐
      inst2 f skip x * ap2 (prodF skipF) N (pairT skip x) := by
  intro skipF
  have hsp1 := eq_add_of_le hskip
  have hsplit := (congrAp2 (prodF f) hsp1 (.eqRefl x)).eqTrans
    (prod_split_at f (succ skip) (monus N (succ skip)) x)
  have hpref_skip : Γ ⊢[PRAAx] ap2 (prodF f) skip x ≐ ap2 (prodF skipF) skip (pairT skip x) := by
    refine prod_congr_bounded f skipF x (pairT skip x) skip ?_
    ipra_enter [hk] using [subst_lt, subst_inst2, subst_pairT]
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun i => var i.succ)
    have hpos : _ ⊢[PRAAx] le one (monus (s1 skip) (var 0)) := pos_monus_of_lt_local hk
    have hsum_pos : _ ⊢[PRAAx] le one (monus (var 0) (s1 skip) + monus (s1 skip) (var 0)) :=
      le_trans hpos (le_add_left _ _)
    have heq0 : _ ⊢[PRAAx] monus one (monus (var 0) (s1 skip) + monus (s1 skip) (var 0)) ≐ zero :=
      monus_eq_zero_of_le_local hsum_pos
    have hsk_at : inst2 skipF (var 0) (pairT (s1 skip) (s1 x)) =
        monus one (monus (var 0) (fstT (pairT (s1 skip) (s1 x))) +
          monus (fstT (pairT (s1 skip) (s1 x))) (var 0)) +
        monus one (monus one (monus (var 0) (fstT (pairT (s1 skip) (s1 x))) +
          monus (fstT (pairT (s1 skip) (s1 x))) (var 0))) *
        inst2 f (var 0) (sndT (pairT (s1 skip) (s1 x))) := by
      change Syn.subst ![var 0, pairT (s1 skip) (s1 x)] skipF = _
      simp only [skipF, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
        subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    let Δk := lt (var 0) (s1 skip) :: List.map Fm.shift Γ
    have h1 := fst_pair (Γ := Δk) (s1 skip) (s1 x)
    have h2 := snd_pair (Γ := Δk) (s1 skip) (s1 x)
    have heq0' : Δk ⊢[PRAAx] monus one (monus (var 0) (fstT (pairT (s1 skip) (s1 x))) +
        monus (fstT (pairT (s1 skip) (s1 x))) (var 0)) ≐ zero :=
      (monus_congr (.eqRefl one) (congrAdd (monus_congr (.eqRefl _) h1) (monus_congr h1 (.eqRefl _)))).eqTrans heq0
    have hr := (congrAdd heq0' (congrMul ((monus_congr (.eqRefl one) heq0').eqTrans (monus_eq_of_right_zero (.eqRefl zero)))
      (congrInst2 f (.eqRefl (var 0)) h2))).eqTrans ((congrAdd (.eqRefl zero) (one_mul _)).eqTrans (zero_add _))
    rw [hsk_at]
    exact hr.eqSymm
  have hmid_one : Γ ⊢[PRAAx] inst2 skipF skip (pairT skip x) ≐ one := by
    have hsk_at : inst2 skipF skip (pairT skip x) =
        monus one (monus skip (fstT (pairT skip x)) + monus (fstT (pairT skip x)) skip) +
        monus one (monus one (monus skip (fstT (pairT skip x)) + monus (fstT (pairT skip x)) skip)) *
        inst2 f skip (sndT (pairT skip x)) := by
      change Syn.subst ![skip, _] skipF = _
      simp only [skipF, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
        subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsk_at]
    have h1 := fst_pair (Γ := Γ) skip x
    have heq1 : Γ ⊢[PRAAx] monus one (monus skip (fstT (pairT skip x)) + monus (fstT (pairT skip x)) skip) ≐ one := by
      ipra_rw [h1] using [PTm.subst_monus, PTm.subst_add]
      exact (monus_congr (.eqRefl one) ((congrAdd (monus_self skip) (monus_self skip)).eqTrans (add_zero zero))).eqTrans
        (monus_eq_of_right_zero (.eqRefl zero))
    exact (congrAdd heq1 (congrMul ((monus_congr (.eqRefl one) heq1).eqTrans (monus_self one)) (.eqRefl _))).eqTrans
      ((congrAdd (.eqRefl one) (zero_mul _)).eqTrans (add_zero one))
  have htail_skip : Γ ⊢[PRAAx]
      ap2 (prodF (offB f)) (monus N (succ skip)) (pairT (succ skip) x) ≐
      ap2 (prodF (offB skipF)) (monus N (succ skip)) (pairT (succ skip) (pairT skip x)) := by
    refine prod_congr_bounded _ _ _ _ (monus N (succ skip)) ?_
    ipra_enter [_hk] using [subst_inst2, subst_pairT]
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun i => var i.succ)
    let Δk := lt (var 0) (monus (s1 N) (succ (s1 skip))) :: List.map Fm.shift Γ
    have hs1 := inst2_offB_pair (Γ := Δk) f (var 0) (succ (s1 skip)) (s1 x)
    have hs2 := inst2_offB_pair (Γ := Δk) skipF (var 0) (succ (s1 skip)) (pairT (s1 skip) (s1 x))
    let k := succ (s1 skip) + var 0
    have hpos : Δk ⊢[PRAAx] le one (monus k (s1 skip)) :=
      pos_monus_of_lt_local (le_add_right (succ (s1 skip)) (var 0))
    have heq0 : Δk ⊢[PRAAx] monus one (monus k (s1 skip) + monus (s1 skip) k) ≐ zero :=
      monus_eq_zero_of_le_local (le_trans hpos (le_add_right _ _))
    have hsk_at : inst2 skipF k (pairT (s1 skip) (s1 x)) =
        monus one (monus k (fstT (pairT (s1 skip) (s1 x))) +
          monus (fstT (pairT (s1 skip) (s1 x))) k) +
        monus one (monus one (monus k (fstT (pairT (s1 skip) (s1 x))) +
          monus (fstT (pairT (s1 skip) (s1 x))) k)) *
        inst2 f k (sndT (pairT (s1 skip) (s1 x))) := by
      change Syn.subst ![k, _] skipF = _
      simp only [skipF, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
        subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := fst_pair (Γ := Δk) (s1 skip) (s1 x)
    have h2 := snd_pair (Γ := Δk) (s1 skip) (s1 x)
    have heq0' : Δk ⊢[PRAAx] monus one (monus k (fstT (pairT (s1 skip) (s1 x))) +
        monus (fstT (pairT (s1 skip) (s1 x))) k) ≐ zero := by
      ipra_rw [h1] using [PTm.subst_monus, PTm.subst_add]; exact heq0
    exact hs1.eqTrans (((congrAdd heq0' (congrMul ((monus_congr (.eqRefl one) heq0').eqTrans (monus_eq_of_right_zero (.eqRefl zero)))
      (congrInst2 f (.eqRefl _) h2))).eqTrans ((congrAdd (.eqRefl zero) (one_mul _)).eqTrans (zero_add _))).eqSymm.eqTrans
      (by rw [← hsk_at]; exact hs2.eqSymm))
  have hR := (congrAp2 (prodF skipF) hsp1 (.eqRefl _)).eqTrans
    (prod_split_at skipF (succ skip) (monus N (succ skip)) (pairT skip x))
  have hL_step := congrMul (prod_succ (Γ := Γ) f skip x) (.eqRefl (ap2 (prodF (offB f)) (monus N (succ skip)) (pairT (succ skip) x)))
  exact hsplit.eqTrans (hL_step.eqTrans (by
    ipra_rw [hpref_skip, htail_skip]
    have hmid_mul : Γ ⊢[PRAAx] ap2 (prodF skipF) (succ skip) (pairT skip x) ≐
        ap2 (prodF skipF) skip (pairT skip x) :=
      (prod_succ skipF skip (pairT skip x)).eqTrans
        ((congrMul (.eqRefl _) hmid_one).eqTrans (Common.mul_one_right _))
    exact (by ipra_ring : Γ ⊢[PRAAx] (ap2 (prodF skipF) skip (pairT skip x) * inst2 f skip x) *
        ap2 (prodF (offB skipF)) (monus N (succ skip)) (pairT (succ skip) (pairT skip x)) ≐
      inst2 f skip x * (ap2 (prodF skipF) skip (pairT skip x) *
        ap2 (prodF (offB skipF)) (monus N (succ skip)) (pairT (succ skip) (pairT skip x)))).eqTrans
      (congrMul (.eqRefl _) ((congrMul hmid_mul.eqSymm (.eqRefl _)).eqTrans hR.eqSymm))))

/-! ## Section 1 — Signed-product bijection reindexing & rectangular `subBlock` (4 theorems) -/

/-- Composition `i ↦ f(S(i, zS), xf)` under parameter `pairT zS xf`. -/
def compZB (f : ZB) (S : PTm 2) : ZB :=
  let idx := inst2 S (var 0) (fstT (var 1))
  let xf := sndT (var 1)
  ⟨inst2 f.pos idx xf, inst2 f.neg idx xf⟩

private theorem compZB_val (f : ZB) (S : PTm 2) (i zS xf : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((compZB f S).val i (pairT zS xf)) (f.val (inst2 S i zS) xf) := by
  apply ZT.derive
  have hz := fst_pair (Γ := Γ) zS xf
  have hxf := snd_pair (Γ := Γ) zS xf
  have hi : Γ ⊢[PRAAx] inst2 S i (fstT (pairT zS xf)) ≐ inst2 S i zS :=
    congrInst2 S (.eqRefl i) hz
  have hs : ∀ (part : PTm 2),
      inst2 (inst2 part (inst2 S (var 0) (fstT (var 1))) (sndT (var 1))) i (pairT zS xf) =
        inst2 part (inst2 S i (fstT (pairT zS xf))) (sndT (pairT zS xf)) := by
    intro part
    change Syn.subst ![i, pairT zS xf] _ = _
    rw [subst_inst2]
    simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ZB.toZ_val, compZB]
  change Groth.ι (Q.mk Γ (inst2 _ i (pairT zS xf))) - Groth.ι (Q.mk Γ (inst2 _ i (pairT zS xf))) = _
  rw [hs f.pos, hs f.neg, natEq (congrInst2 f.pos hi hxf), natEq (congrInst2 f.neg hi hxf)]

/-- Filtered factor: `f(j, xf)` when `τ(j, zT) < M`, and `1` otherwise, under `⟨⟨M, zT⟩, xf⟩`. -/
private def filtZB (f : ZB) (τ : PTm 2) : ZB :=
  let M := fstT (fstT (var 1))
  let zT := sndT (fstT (var 1))
  let xf := sndT (var 1)
  let b := sg (monus M (inst2 τ (var 0) zT))
  ⟨b * inst2 f.pos (var 0) xf + monus one b, b * inst2 f.neg (var 0) xf⟩

private theorem filtZB_val (f : ZB) (τ : PTm 2) (M zT xf j : PTm n) :
    let b := sg (monus M (inst2 τ j zT))
    Γ ⊢[PRAAx] ZT.eq ((filtZB f τ).val j (pairT (pairT M zT) xf))
      ⟨b * inst2 f.pos j xf + monus one b, b * inst2 f.neg j xf⟩ := by
  intro b
  let param := pairT (pairT M zT) xf
  have hM : Γ ⊢[PRAAx] fstT (fstT param) ≐ M := (fst_congr (fst_pair _ _)).eqTrans (fst_pair M zT)
  have hzT : Γ ⊢[PRAAx] sndT (fstT param) ≐ zT := (snd_congr (fst_pair _ _)).eqTrans (snd_pair M zT)
  have hxf : Γ ⊢[PRAAx] sndT param ≐ xf := snd_pair _ _
  have hb : Γ ⊢[PRAAx] sg (monus (fstT (fstT param)) (inst2 τ j (sndT (fstT param)))) ≐ b := by
    ipra_rw [hM, hzT] using [subst_sg_local, PTm.subst_monus, subst_inst2]
  have hs_pos : inst2 (filtZB f τ).pos j param =
      sg (monus (fstT (fstT param)) (inst2 τ j (sndT (fstT param)))) * inst2 f.pos j (sndT param) +
        monus one (sg (monus (fstT (fstT param)) (inst2 τ j (sndT (fstT param))))) := by
    change Syn.subst ![j, param] (filtZB f τ).pos = _
    simp only [filtZB, sg, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
      subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs_neg : inst2 (filtZB f τ).neg j param =
      sg (monus (fstT (fstT param)) (inst2 τ j (sndT (fstT param)))) * inst2 f.neg j (sndT param) := by
    change Syn.subst ![j, param] (filtZB f τ).neg = _
    simp only [filtZB, sg, PTm.subst_mul, PTm.subst_monus, subst_one_local,
      subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply ZT.derive
  change Groth.ι (Q.mk Γ (inst2 (filtZB f τ).pos j param)) -
      Groth.ι (Q.mk Γ (inst2 (filtZB f τ).neg j param)) =
    Groth.ι (Q.mk Γ (b * inst2 f.pos j xf + monus one b)) -
      Groth.ι (Q.mk Γ (b * inst2 f.neg j xf))
  rw [hs_pos, hs_neg,
    natEq (congrAdd (congrMul hb (congrInst2 f.pos (.eqRefl j) hxf)) (monus_congr (.eqRefl one) hb)),
    natEq (congrMul hb (congrInst2 f.neg (.eqRefl j) hxf))]

private theorem filtZB_val_lt (f : ZB) (τ : PTm 2) {M zT xf j : PTm n}
    (hlt : Γ ⊢[PRAAx] lt (inst2 τ j zT) M) :
    Γ ⊢[PRAAx] ZT.eq ((filtZB f τ).val j (pairT (pairT M zT) xf)) (f.val j xf) := by
  have hb : Γ ⊢[PRAAx] sg (monus M (inst2 τ j zT)) ≐ one :=
    sg_of_one_le (pos_monus_of_lt_local hlt)
  have hmon : Γ ⊢[PRAAx] monus one (sg (monus M (inst2 τ j zT))) ≐ zero :=
    (monus_congr (.eqRefl one) hb).eqTrans (monus_self one)
  refine zt_eq_trans (filtZB_val f τ M zT xf j) (ZT.derive ?_)
  change Groth.ι (Q.mk Γ (sg (monus M (inst2 τ j zT)) * inst2 f.pos j xf + monus one (sg (monus M (inst2 τ j zT))))) -
      Groth.ι (Q.mk Γ (sg (monus M (inst2 τ j zT)) * inst2 f.neg j xf)) =
    Groth.ι (Q.mk Γ (inst2 f.pos j xf)) - Groth.ι (Q.mk Γ (inst2 f.neg j xf))
  simp only [Q.mk_add, Q.mk_mul, natEq hb, natEq hmon,
    Q.mk_zero, Q.mk_one, map_add, map_mul, map_zero, map_one]
  ring

private theorem filtZB_val_ge (f : ZB) (τ : PTm 2) {M zT xf j : PTm n}
    (hge : Γ ⊢[PRAAx] le M (inst2 τ j zT)) :
    Γ ⊢[PRAAx] ZT.eq ((filtZB f τ).val j (pairT (pairT M zT) xf)) (ZT.ofNat one) := by
  have hb : Γ ⊢[PRAAx] sg (monus M (inst2 τ j zT)) ≐ zero :=
    sg_of_zero (monus_eq_zero_of_le_local hge)
  have hmon : Γ ⊢[PRAAx] monus one (sg (monus M (inst2 τ j zT))) ≐ one :=
    (monus_congr (.eqRefl one) hb).eqTrans (monus_eq_of_right_zero (.eqRefl zero))
  refine zt_eq_trans (filtZB_val f τ M zT xf j) (ZT.derive ?_)
  rw [zt_toZ_ofNat_one]
  change Groth.ι (Q.mk Γ (sg (monus M (inst2 τ j zT)) * inst2 f.pos j xf + monus one (sg (monus M (inst2 τ j zT))))) -
      Groth.ι (Q.mk Γ (sg (monus M (inst2 τ j zT)) * inst2 f.neg j xf)) = 1
  simp only [Q.mk_add, Q.mk_mul, natEq hb, natEq hmon,
    Q.mk_zero, Q.mk_one, map_add, map_mul, map_zero, map_one]
  ring

/-- 1. **Bijection reindexing invariance for signed products `zprod`**. -/
theorem zprod_reindex_bij (f : ZB) (S τ : PTm 2) {N zS zT xf : PTm n}
    (hS : Γ ⊢[PRAAx] boundedInto S N N zS)
    (hT : Γ ⊢[PRAAx] boundedInto τ N N zT)
    (hST : Γ ⊢[PRAAx] boundedLeftInv S τ N zS zT)
    (hTS : Γ ⊢[PRAAx] boundedLeftInv τ S N zT zS) :
    Γ ⊢[PRAAx] ZT.eq (zprod (compZB f S) N (pairT zS xf)) (zprod f N xf) := by
  have hupto : ∀ (M : PTm n),
      Γ ⊢[PRAAx] le M N ⟶
        ZT.eq (zprod (compZB f S) M (pairT zS xf))
              (zprod (filtZB f τ) N (pairT (pairT M zT) xf)) := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, subst_pairT,
      PTm.subst_zero, PTm.subst_succ]
    · refine .impI ?_
      have hL := zprod_zero (Γ := le zero N :: Γ) (compZB f S) (pairT zS xf)
      have hR := zprod_const_one_eq (Γ := le zero N :: Γ) (filtZB f τ) N (pairT (pairT zero zT) xf) (by
        ipra_enter [_hj] using [subst_lt, ZT.subst_eq, ZB.subst_val, subst_pairT, PTm.subst_zero]
        exact filtZB_val_ge f τ (zero_le _))
      exact zt_eq_trans hL (zt_eq_symm hR)
    · ipra_step [ih] with [hS, hT, hST, hTS]
        using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, subst_pairT,
          PTm.subst_zero, PTm.subst_succ, subst_boundedInto, subst_boundedLeftInv]
      refine .impI ?_
      let M0 : PTm (n + 1) := var 0
      let N' := Syn.subst (fun i => var i.succ) N
      let zS' := Syn.subst (fun i => var i.succ) zS
      let zT' := Syn.subst (fun i => var i.succ) zT
      let xf' := Syn.subst (fun i => var i.succ) xf
      let Δ := le (succ M0) N' ::
        (le M0 N' ⟶ ZT.eq (zprod (compZB f S) M0 (pairT zS' xf'))
          (zprod (filtZB f τ) N' (pairT (pairT M0 zT') xf'))) ::
        List.map Fm.shift Γ
      have hM_lt : Δ ⊢[PRAAx] lt M0 N' := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (zprod (compZB f S) M0 (pairT zS' xf'))
          (zprod (filtZB f τ) N' (pairT (pairT M0 zT') xf')) :=
        ih.wk.impE (le_of_lt hM_lt)
      have hS' : Δ ⊢[PRAAx] boundedInto S N' N' zS' := hS.wk
      have hST' : Δ ⊢[PRAAx] boundedLeftInv S τ N' zS' zT' := hST.wk
      have hTS' : Δ ⊢[PRAAx] boundedLeftInv τ S N' zT' zS' := hTS.wk
      let j₀ := inst2 S M0 zS'
      have hj₀_lt : Δ ⊢[PRAAx] lt j₀ N' := bounded_into_at S N' N' zS' M0 hS' hM_lt
      have hτj₀ : Δ ⊢[PRAAx] inst2 τ j₀ zT' ≐ M0 := bounded_left_inv_at S τ N' zS' zT' M0 hST' hM_lt
      have hL_step := zprod_succ (Γ := Δ) (compZB f S) M0 (pairT zS' xf')
      have hL_fac := compZB_val (Γ := Δ) f S M0 zS' xf'
      have hR0 := zprod_extract_factor (Γ := Δ) (filtZB f τ) hj₀_lt (x := pairT (pairT M0 zT') xf')
      have hR1 := zprod_extract_factor (Γ := Δ) (filtZB f τ) hj₀_lt (x := pairT (pairT (succ M0) zT') xf')
      have hskip0 := filtZB_val_ge f τ (xf := xf') (le_congr (.eqRefl M0) hτj₀.eqSymm (le_refl M0))
      have hskip1 := filtZB_val_lt f τ (xf := xf') (lt_congr hτj₀.eqSymm (.eqRefl (succ M0)) (le_refl (succ M0)))
      have hrest : Δ ⊢[PRAAx] ZT.eq
          (zprod (skipFactorZB (filtZB f τ)) N' (pairT j₀ (pairT (pairT M0 zT') xf')))
          (zprod (skipFactorZB (filtZB f τ)) N' (pairT j₀ (pairT (pairT (succ M0) zT') xf'))) := by
        refine zprod_ext _ _ ?_
        ipra_enter [hj] with [hTS', hτj₀]
          using [subst_lt, ZT.subst_eq, ZB.subst_val, subst_pairT, PTm.subst_succ]
        let s1 : PTm (n + 1) → PTm (n + 2) := Syn.subst (fun i => var i.succ)
        let Δj := lt (var 0) (s1 N') :: List.map Fm.shift Δ
        have hTS_j : Δj ⊢[PRAAx] inst2 S (inst2 τ (var 0) (s1 zT')) (s1 zS') ≐ var 0 :=
          bounded_left_inv_at τ S (s1 N') (s1 zT') (s1 zS') (var 0) hTS' hj
        refine .orE (eq_or_ne (var 0) (s1 j₀)) ?_ ?_
        · let Δj2 := (var 0 ≐ s1 j₀) :: Δj
          have heq : Δj2 ⊢[PRAAx] var 0 ≐ s1 j₀ := Prf.hyp0
          have h1 := skipFactorZB_eq (Γ := (var 0 ≐ s1 j₀) :: Δj) (filtZB f τ)
            (x := pairT (pairT (s1 M0) (s1 zT')) (s1 xf')) heq
          have h2 := skipFactorZB_eq (Γ := (var 0 ≐ s1 j₀) :: Δj) (filtZB f τ)
            (x := pairT (pairT (succ (s1 M0)) (s1 zT')) (s1 xf')) heq
          exact zt_eq_trans h1 (zt_eq_symm h2)
        · have hne : neg (var 0 ≐ s1 j₀) :: Δj ⊢[PRAAx] neg (var 0 ≐ s1 j₀) := Prf.hyp0
          have hsj0 : s1 j₀ = inst2 S (s1 M0) (s1 zS') := by simp only [j₀, s1, subst_inst2]
          have hneM : (neg (var 0 ≐ s1 j₀)) :: Δj ⊢[PRAAx] neg (inst2 τ (var 0) (s1 zT') ≐ s1 M0) :=
            .impI (hne.wk.impE (by rw [hsj0]; exact hTS_j.wk.wk.eqSymm.eqTrans (congrInst2 S Prf.hyp0 (.eqRefl (s1 zS')))))
          have h1 := skipFactorZB_ne (Γ := neg (var 0 ≐ s1 j₀) :: Δj) (filtZB f τ)
            (x := pairT (pairT (s1 M0) (s1 zT')) (s1 xf')) hne
          have h2 := skipFactorZB_ne (Γ := neg (var 0 ≐ s1 j₀) :: Δj) (filtZB f τ)
            (x := pairT (pairT (succ (s1 M0)) (s1 zT')) (s1 xf')) hne
          refine zt_eq_trans h1 (zt_eq_trans ?_ (zt_eq_symm h2))
          refine .orE (lt_or_le (inst2 τ (var 0) (s1 zT')) (s1 M0)) ?_ ?_
          · have hlt0 : lt (inst2 τ (var 0) (s1 zT')) (s1 M0) :: neg (var 0 ≐ s1 j₀) :: Δj ⊢[PRAAx]
                lt (inst2 τ (var 0) (s1 zT')) (s1 M0) := Prf.hyp0
            have hlt1 := lt_of_lt_of_le hlt0 (le_succ_self _)
            exact zt_eq_trans (filtZB_val_lt f τ hlt0) (zt_eq_symm (filtZB_val_lt f τ hlt1))
          · have hge0 : le (s1 M0) (inst2 τ (var 0) (s1 zT')) :: neg (var 0 ≐ s1 j₀) :: Δj ⊢[PRAAx]
                le (s1 M0) (inst2 τ (var 0) (s1 zT')) := Prf.hyp0
            have hge1 : _ ⊢[PRAAx] le (succ (s1 M0)) (inst2 τ (var 0) (s1 zT')) :=
              .orE (lt_or_eq_of_le hge0) Prf.hyp0 (.botE _ (hneM.wk.wk.impE Prf.hyp0.eqSymm))
            exact zt_eq_trans (filtZB_val_ge f τ hge0) (zt_eq_symm (filtZB_val_ge f τ hge1))
      apply ZT.derive
      rw [ZT.toZ_eq hL_step, ZT.toZ_mul, ZT.toZ_eq hL_fac, ZT.toZ_eq hih,
        ZT.toZ_eq hR0, ZT.toZ_mul, ZT.toZ_eq hskip0, zt_toZ_ofNat_one,
        ZT.toZ_eq hR1, ZT.toZ_mul, ZT.toZ_eq hskip1, ZT.toZ_eq hrest]
      ring
  have hN := (hupto N).impE (le_refl N)
  have hfin : Γ ⊢[PRAAx] ZT.eq (zprod (filtZB f τ) N (pairT (pairT N zT) xf)) (zprod f N xf) := by
    refine zprod_ext _ _ ?_
    ipra_enter [hj] with [hT] using [subst_lt, ZT.subst_eq, ZB.subst_val, subst_pairT]
    exact filtZB_val_lt f τ (bounded_into_at τ (Syn.shift N) (Syn.shift N) (Syn.shift zT) (var 0) hT hj)
  exact zt_eq_trans hN hfin

/-- Rectangular submatrix occupying rows `[aR, aR + wR)` and columns `[aC, aC + wC)` of an
`N × N` matrix `M` over `𝔽_p`. -/
def subBlock (p N aR wR bR aC wC M : PTm n) : PTm n :=
  upperPart p wR bR wC (lowerPart p aR (wR + bR) wC (rem (quo M (size p N aC)) (size p N wC)))

ipra_subst subBlock
  [subst_upperPart, subst_lowerPart, subst_rem_local, subst_quo_local, subst_size, PTm.subst_add]

private theorem subBlock_congr_mat {p N aR wR bR aC wC M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] subBlock p N aR wR bR aC wC M₁ ≐ subBlock p N aR wR bR aC wC M₂ := by
  ipra_rw [h] using [subst_subBlock]

/-- 2. Range bound for `subBlock`. -/
theorem subBlock_lt (p N aR wR bR aC wC M : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (subBlock p N aR wR bR aC wC M) (size p wR wC) :=
  upperPart_lt wR bR wC _ h1

/-- 3. Entrywise readback of `subBlock`: entry `(r, c)` equals entry `(aR + r, aC + c)` of `M`. -/
theorem subBlock_at {p N aR wR bR aC wC bC M r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hNR : Γ ⊢[PRAAx] N ≐ aR + (wR + bR))
    (hNC : Γ ⊢[PRAAx] N ≐ aC + (wC + bC))
    (hM : Γ ⊢[PRAAx] lt M (size p N N))
    (hr : Γ ⊢[PRAAx] lt r wR) (hc : Γ ⊢[PRAAx] lt c wC) :
    Γ ⊢[PRAAx] entry p wR (subBlock p N aR wR bR aC wC M) r c ≐ entry p N M (aR + r) (aC + c) := by
  have h1p := horizontal_parts h1 hNC hM
  let Q := quo M (size p N aC)
  have hQ_lt : Γ ⊢[PRAAx] lt Q (size p N (wC + bC)) := h1p.andE₂.andE₁
  let S := rem Q (size p N wC)
  have hS_lt : Γ ⊢[PRAAx] lt S (size p N wC) :=
    (div_mod_at (x := Q) (size_pos_succ p N wC h1)).andE₂
  let T := lowerPart p aR (wR + bR) wC S
  have hT_lt : Γ ⊢[PRAAx] lt T (size p (wR + bR) wC) := lowerPart_lt aR (wR + bR) wC S h1
  have hr_wb : Γ ⊢[PRAAx] lt r (wR + bR) := lt_of_lt_of_le hr (le_add_right wR bR)
  have hr_N : Γ ⊢[PRAAx] lt (aR + r) N :=
    lt_congr (.eqRefl _) hNR.eqSymm (Order.add_lt_add_left aR hr_wb)
  have h1e := upperPart_at h1 (.eqRefl (wR + bR)) hT_lt hr hc
  have h2e := lowerPart_at h1 hNR hS_lt hr_wb hc
  have hQ_eq : Γ ⊢[PRAAx] Q ≐ horizontal p N wC S (quo Q (size p N wC)) :=
    (horizontal_parts h1 (.eqRefl (wC + bC)) hQ_lt).andE₂.andE₂.eqSymm
  have h3e := (horizontal_left S (quo Q (size p N wC)) h1 hr_N hc).eqSymm.eqTrans
    (entry_congr_all (.eqRefl p) (.eqRefl N) hQ_eq.eqSymm (.eqRefl _) (.eqRefl _))
  have h4e := horizontal_right Q c h1 h1p.andE₁ hr_N
  have h5e := entry_congr_all (.eqRefl p) (.eqRefl N) h1p.andE₂.andE₂ (.eqRefl (aR + r)) (.eqRefl (aC + c))
  exact h1e.eqTrans (h2e.eqTrans (h3e.eqTrans (h4e.eqSymm.eqTrans h5e)))

/-- 4. Support-guarded multiplicativity of `subBlock`: if every index `k` outside `[aK, aK + wK)`
kills either row `aR + r` of `A` or column `aC + c` of `B`, then the `(aR, aC)`-subblock of
`A * B` equals `subBlock(A; aR, aK) * subBlock(B; aK, aC)`. -/
theorem subBlock_mul_of_support {p N aR wR bR aK wK bK aC wC bC A B : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hNR : Γ ⊢[PRAAx] N ≐ aR + (wR + bR))
    (hNK : Γ ⊢[PRAAx] N ≐ aK + (wK + bK))
    (hNC : Γ ⊢[PRAAx] N ≐ aC + (wC + bC))
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hsup : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift wR) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift wC)) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift N))) ⟶
          (lt (var 0) (Syn.shift (Syn.shift (Syn.shift aK))) ⋎
            le (Syn.shift (Syn.shift (Syn.shift aK)) + Syn.shift (Syn.shift (Syn.shift wK))) (var 0)) ⟶
          entry (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
              (Syn.shift (Syn.shift (Syn.shift A)))
              (Syn.shift (Syn.shift (Syn.shift aR)) + var 2) (var 0) ≐ zero ⋎
          entry (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
              (Syn.shift (Syn.shift (Syn.shift B)))
              (var 0) (Syn.shift (Syn.shift (Syn.shift aC)) + var 1) ≐ zero)))) :
    Γ ⊢[PRAAx]
      subBlock p N aR wR bR aC wC (mul p N N N A B) ≐
      mul p wR wK wC (subBlock p N aR wR bR aK wK A) (subBlock p N aK wK bK aC wC B) := by
  refine ext h1 (subBlock_lt _ _ _ _ _ _ _ _ h1) (mul_lt wR wK wC _ _ h1) ?_
  unfold agree sameColumn
  ipra_enter [hc, hr] with [h1, hNR, hNK, hNC, hA, hB, hsup]
    using [subst_lt, subst_entry, subst_subBlock, subst_mul, Syn.subst_up_shift]
  let S2 : PTm n → PTm (n + 2) := Syn.shift ∘ Syn.shift
  let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
  let Δ := lt r (S2 wR) :: lt c (S2 wC) :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hrN : Δ ⊢[PRAAx] lt (S2 aR + r) (S2 N) :=
    lt_congr (.eqRefl _) hNR.eqSymm (Order.add_lt_add_left (S2 aR) (lt_of_lt_of_le hr (le_add_right _ _)))
  have hcN : Δ ⊢[PRAAx] lt (S2 aC + c) (S2 N) :=
    lt_congr (.eqRefl _) hNC.eqSymm (Order.add_lt_add_left (S2 aC) (lt_of_lt_of_le hc (le_add_right _ _)))
  have hLHS := (subBlock_at h1 hNR hNC (mul_lt (S2 N) (S2 N) (S2 N) (S2 A) (S2 B) h1) hr hc).eqTrans
    (mul_at (S2 N) (S2 A) (S2 B) h1 hrN hcN)
  have hRHS := mul_at (S2 wK) (subBlock (S2 p) (S2 N) (S2 aR) (S2 wR) (S2 bR) (S2 aK) (S2 wK) (S2 A))
    (subBlock (S2 p) (S2 N) (S2 aK) (S2 wK) (S2 bK) (S2 aC) (S2 wC) (S2 B)) h1 hr hc
  have hdot : Δ ⊢[PRAAx]
      dot (S2 p) (S2 N) (S2 N) (S2 A) (S2 B) (S2 aR + r) (S2 aC + c) ≐
      dot (S2 p) (S2 wR) (S2 wK)
        (subBlock (S2 p) (S2 N) (S2 aR) (S2 wR) (S2 bR) (S2 aK) (S2 wK) (S2 A))
        (subBlock (S2 p) (S2 N) (S2 aK) (S2 wK) (S2 bK) (S2 aC) (S2 wC) (S2 B)) r c := by
    unfold dot
    let zbig := pairT (pairT (S2 aR + r) (S2 aC + c)) (args (S2 p) (S2 N) (S2 N) (S2 A) (S2 B))
    let zsm := pairT (pairT r c) (args (S2 p) (S2 wR) (S2 wK)
      (subBlock (S2 p) (S2 N) (S2 aR) (S2 wR) (S2 bR) (S2 aK) (S2 wK) (S2 A))
      (subBlock (S2 p) (S2 N) (S2 aK) (S2 wK) (S2 bK) (S2 aC) (S2 wC) (S2 B)))
    have hsp1 := sum_split_of_eq factor (x := zbig) hNK
    have hsp2 := sum_split_of_eq (Γ := Δ) (offB factor) (x := pairT (S2 aK) zbig) (.eqRefl (S2 wK + S2 bK))
    have hkill : ∀ {Δk : List (Fm PTm (n + 3))} {k : PTm (n + 3)},
        (Δk ⊢[PRAAx] (entry (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 A)) (Syn.shift (S2 aR + r)) k ≐ zero) ⋎
         (entry (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 B)) k (Syn.shift (S2 aC + c)) ≐ zero)) →
        (Δk ⊢[PRAAx] inst2 factor k (Syn.shift zbig) ≐ zero) := by
      intro Δk k hor
      have hfac := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.factor_at
        (Γ := Δk) (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 N))
        (Syn.shift (S2 A)) (Syn.shift (S2 B)) (Syn.shift (S2 aR + r)) (Syn.shift (S2 aC + c)) k
      have hshift_z : Syn.shift zbig =
          pairT (pairT (Syn.shift (S2 aR + r)) (Syn.shift (S2 aC + c)))
            (args (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 N)) (Syn.shift (S2 A)) (Syn.shift (S2 B))) := by
        simp only [zbig, args, Syn.shift, subst_pairT]
      rw [hshift_z]
      refine hfac.eqTrans (.orE hor ?_ ?_)
      · exact (congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)
      · exact (congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)
    have hsup_at : ∀ {Δk : List (Fm PTm (n + 3))} {k : PTm (n + 3)},
        (Δk ⊢[PRAAx] lt k (Syn.shift (S2 N))) →
        (Δk ⊢[PRAAx] lt k (Syn.shift (S2 aK)) ⋎ le (Syn.shift (S2 aK) + Syn.shift (S2 wK)) k) →
        (Δk ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift (S2 wR))) ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (S2 wC)))) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 N))))) ⟶
              (lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 aK))))) ⋎
                le (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 aK)))) +
                  Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 wK))))) (var 0)) ⟶
              entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 p)))))
                  (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 N)))))
                  (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 A)))))
                  (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 aR)))) + var 2) (var 0) ≐ zero ⋎
              entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 p)))))
                  (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 N)))))
                  (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 B)))))
                  (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift (S2 aC)))) + var 1) ≐ zero)))) →
        (Δk ⊢[PRAAx] lt (Syn.shift r) (Syn.shift (S2 wR))) →
        (Δk ⊢[PRAAx] lt (Syn.shift c) (Syn.shift (S2 wC))) →
        (Δk ⊢[PRAAx] (entry (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 A)) (Syn.shift (S2 aR) + Syn.shift r) k ≐ zero) ⋎
          (entry (Syn.shift (S2 p)) (Syn.shift (S2 N)) (Syn.shift (S2 B)) k (Syn.shift (S2 aC) + Syn.shift c) ≐ zero)) := by
      intro Δk k hk hout hsupk hrk hck
      have h1s := Prf.allE (Syn.shift r) hsupk
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_entry,
        PTm.subst_add, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at h1s
      have h2s := Prf.allE (Syn.shift c) (h1s.impE hrk)
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_entry,
        PTm.subst_add, PTm.subst_zero,         subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at h2s
      have h3s := Prf.allE k (h2s.impE hck)
      simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_entry,
        PTm.subst_add, PTm.subst_zero,         subst_inst_shift_raw] at h3s
      exact (h3s.impE hk).impE hout
    have hpre0 : Δ ⊢[PRAAx] ap2 (sumF factor) (S2 aK) zbig ≐ zero := by
      refine (sum_const_of factor (S2 aK) zero zbig ?_).eqTrans (mul_zero _)
      ipra_enter [hk] with [hNK, hr, hc, hsup] using [subst_lt, subst_inst2, Fm.subst_eq]
      have hkN := lt_of_lt_of_le hk (le_congr (.eqRefl _) hNK.eqSymm (le_add_right _ _))
      have hsa := hsup_at hkN (.orI₁ hk)
        (by simpa only [S2, Function.comp_apply, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
          subst_lt, subst_le, subst_entry, PTm.subst_add, PTm.subst_zero, Syn.subst_var,
          subst_up_shift_raw, shift_eq_subst] using hsup) hr hc
      exact hkill (by simpa only [PTm.subst_add, shift_eq_subst] using hsa)
    have htail0 : Δ ⊢[PRAAx] ap2 (sumF (offB (offB factor))) (S2 bK) (pairT (S2 wK) (pairT (S2 aK) zbig)) ≐ zero := by
      refine (sum_const_of _ (S2 bK) zero _ ?_).eqTrans (mul_zero _)
      ipra_enter [hk] with [hNK, hr, hc, hsup] using [subst_lt, subst_inst2, Fm.subst_eq, subst_pairT]
      let k := Syn.shift (S2 aK) + (Syn.shift (S2 wK) + var 0)
      let Δk := lt (var 0) (Syn.subst (fun i => var i.succ) (S2 bK)) :: List.map Fm.shift Δ
      have hkN : Δk ⊢[PRAAx] lt k (Syn.shift (S2 N)) :=
        lt_congr (.eqRefl k) hNK.eqSymm (Order.add_lt_add_left _ (Order.add_lt_add_left _ hk))
      have hge : Δk ⊢[PRAAx] le (Syn.shift (S2 aK) + Syn.shift (S2 wK)) k :=
        le_congr (.eqRefl _) (add_assoc (Syn.shift (S2 aK)) (Syn.shift (S2 wK)) (var 0))
          (le_add_right (Syn.shift (S2 aK) + Syn.shift (S2 wK)) (var 0))
      have hoff := (inst2_offB_pair (Γ := Δk) (offB factor) (var 0) (Syn.shift (S2 wK)) (pairT (Syn.shift (S2 aK)) (Syn.shift zbig))).eqTrans
        (inst2_offB_pair (Γ := Δk) factor (Syn.shift (S2 wK) + var 0) (Syn.shift (S2 aK)) (Syn.shift zbig))
      have hsa := hsup_at hkN (.orI₂ hge)
        (by simpa only [Δk, S2, Function.comp_apply, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
          subst_lt, subst_le, subst_entry, PTm.subst_add, PTm.subst_zero, Syn.subst_var,
          subst_up_shift_raw, shift_eq_subst] using hsup) hr hc
      exact hoff.eqTrans (hkill (by simpa only [k, PTm.subst_add, shift_eq_subst] using hsa))
    have hmid : Δ ⊢[PRAAx] ap2 (sumF (offB factor)) (S2 wK) (pairT (S2 aK) zbig) ≐
        ap2 (sumF factor) (S2 wK) zsm := by
      refine sum_congr_bounded (offB factor) factor (pairT (S2 aK) zbig) zsm (S2 wK) ?_
      ipra_enter [hk] with [h1, hNR, hNK, hNC, hA, hB, hr, hc] using [subst_lt, subst_inst2, subst_pairT]
      let s1 : PTm (n + 2) → PTm (n + 3) := Syn.subst (fun i => var i.succ)
      let k : PTm (n + 3) := var 0
      let Δk3 := lt k (s1 (S2 wK)) :: List.map Fm.shift Δ
      have hoff := inst2_offB_pair (Γ := Δk3) factor k (s1 (S2 aK)) (s1 zbig)
      have hf1 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.factor_at
        (Γ := Δk3) (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 N)) (s1 (S2 A)) (s1 (S2 B))
        (s1 (S2 aR + r)) (s1 (S2 aC + c)) (s1 (S2 aK) + k)
      have hf2 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.factor_at
        (Γ := Δk3) (s1 (S2 p)) (s1 (S2 wR)) (s1 (S2 wK))
        (subBlock (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 aR)) (s1 (S2 wR)) (s1 (S2 bR)) (s1 (S2 aK)) (s1 (S2 wK)) (s1 (S2 A)))
        (subBlock (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 aK)) (s1 (S2 wK)) (s1 (S2 bK)) (s1 (S2 aC)) (s1 (S2 wC)) (s1 (S2 B)))
        (s1 r) (s1 c) k
      have hs1_zbig : s1 zbig = pairT (pairT (s1 (S2 aR + r)) (s1 (S2 aC + c)))
          (args (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 N)) (s1 (S2 A)) (s1 (S2 B))) := by
        simp only [zbig, args, s1, subst_pairT]
      have hs1_zsm : s1 zsm = pairT (pairT (s1 r) (s1 c))
          (args (s1 (S2 p)) (s1 (S2 wR)) (s1 (S2 wK))
            (subBlock (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 aR)) (s1 (S2 wR)) (s1 (S2 bR)) (s1 (S2 aK)) (s1 (S2 wK)) (s1 (S2 A)))
            (subBlock (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 aK)) (s1 (S2 wK)) (s1 (S2 bK)) (s1 (S2 aC)) (s1 (S2 wC)) (s1 (S2 B)))) := by
        simp only [zsm, args, s1, subst_pairT, subst_subBlock]
      rw [← hs1_zbig] at hf1
      rw [← hs1_zsm] at hf2
      have heA := subBlock_at h1 hNR hNK hA hr hk
      have heB := subBlock_at h1 hNK hNC hB hk hc
      have heA' : Δk3 ⊢[PRAAx] entry (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 A)) (s1 (S2 aR + r)) (s1 (S2 aK) + k) ≐
          entry (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 A)) (s1 (S2 aR) + s1 r) (s1 (S2 aK) + k) := by
        simp only [s1, PTm.subst_add]
        exact .eqRefl _
      have heB' : Δk3 ⊢[PRAAx] entry (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 B)) (s1 (S2 aK) + k) (s1 (S2 aC + c)) ≐
          entry (s1 (S2 p)) (s1 (S2 N)) (s1 (S2 B)) (s1 (S2 aK) + k) (s1 (S2 aC) + s1 c) := by
        simp only [s1, PTm.subst_add]
        exact .eqRefl _
      exact hoff.eqTrans (hf1.eqTrans ((congrMul (heA'.eqTrans heA.eqSymm) (heB'.eqTrans heB.eqSymm)).eqTrans hf2.eqSymm))
    exact hsp1.eqTrans ((congrAdd hpre0 (hsp2.eqTrans ((congrAdd hmid htail0).eqTrans (add_zero _)))).eqTrans (zero_add _))
  exact hLHS.eqTrans ((congrAp2 remF hdot (.eqRefl _)).eqTrans hRHS.eqSymm)

/-! ## Section 2 — Two-flag swap symmetry, unsplit cell intervals & `G`-block conjugacy (4 theorems) -/

private theorem twoFlagDimTable_swap_eq {F G : PTm 2} {p N r s zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] le i r) (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] cellVal (twoFlagDimTable G F) j i (twoFlagData p N zG zF) ≐
      cellVal (twoFlagDimTable F G) i j (twoFlagData p N zF zG) := by
  have h1 := twoFlagDimTable_at (Γ := Γ) G F p N zG zF j i
  have h2 := twoFlagDimTable_at (Γ := Γ) F G p N zF zG i j
  have hFi := isFlag_subspace hF hi
  have hGj := isFlag_subspace hG hj
  have hGF := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.interInd_isSubspace hGj hFi
  have hFG := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.interInd_isSubspace hFi hGj
  have hsub1 : Γ ⊢[PRAAx] subOf (interInd G F) (interInd F G) p N
      (pairT (pairT j zG) (pairT i zF)) (pairT (pairT i zF) (pairT j zG)) := by
    unfold subOf
    ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
    have hp1 := (interInd_ne_zero_iff G F (var 0)
      (pairT (Syn.shift j) (Syn.shift zG)) (pairT (Syn.shift i) (Syn.shift zF))).mp hm
    exact (interInd_ne_zero_iff F G (var 0)
      (pairT (Syn.shift i) (Syn.shift zF)) (pairT (Syn.shift j) (Syn.shift zG))).mpr (.andI hp1.andE₂ hp1.andE₁)
  have hsub2 : Γ ⊢[PRAAx] subOf (interInd F G) (interInd G F) p N
      (pairT (pairT i zF) (pairT j zG)) (pairT (pairT j zG) (pairT i zF)) := by
    unfold subOf
    ipra_enter [hv, hm] using [subst_size, subst_inst2, subst_pairT]
    have hp1 := (interInd_ne_zero_iff F G (var 0)
      (pairT (Syn.shift i) (Syn.shift zF)) (pairT (Syn.shift j) (Syn.shift zG))).mp hm
    exact (interInd_ne_zero_iff G F (var 0)
      (pairT (Syn.shift j) (Syn.shift zG)) (pairT (Syn.shift i) (Syn.shift zF))).mpr (.andI hp1.andE₂ hp1.andE₁)
  exact h1.eqTrans ((le_antisymm
    (subspace_dim_le_of_subset hp hGF hFG hsub1)
    (subspace_dim_le_of_subset hp hFG hGF hsub2)).eqTrans h2.eqSymm)

/-- 5. Transpose symmetry of the two-flag intersection cell dimension table. -/
theorem twoFlag_cellDim_swap_eq {F G : PTm 2} {p N r s zF zG i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cellVal (cellDimBody (twoFlagDimTable G F)) j i (twoFlagData p N zG zF) ≐
      cellVal (cellDimBody (twoFlagDimTable F G)) i j (twoFlagData p N zF zG) := by
  have h1 := cellDim_at (Γ := Γ) (twoFlagDimTable G F) j i (twoFlagData p N zG zF)
  have h2 := cellDim_at (Γ := Γ) (twoFlagDimTable F G) i j (twoFlagData p N zF zG)
  have d00 := twoFlagDimTable_swap_eq hp hF hG (le_of_lt hi) (le_of_lt hj)
  have d01 := twoFlagDimTable_swap_eq hp hF hG (le_of_lt hi) hj
  have d10 := twoFlagDimTable_swap_eq hp hF hG hi (le_of_lt hj)
  have d11 := twoFlagDimTable_swap_eq hp hF hG hi hj
  exact h1.eqTrans ((monus_congr (congrAdd d11 d00) (congrAdd d10 d01)).eqTrans
    ((monus_congr (.eqRefl _) (add_comm _ _)).eqTrans h2.eqSymm))

/-- 6. Under an unsplit two-flag contingency table, the matched cell `(i, j)` (`j = rowMatch i`)
sits at exact column interval `[a_F, a_F + w)` with `w = w_{F,i} = w_{G,j}`, and a basis column `k`
belongs to `G`-step `j` iff `k ∈ [a_F, a_F + w)`. -/
theorem unsplit_row_col_interval_eq {F G : PTm 2} {p N r s zF zG i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hi : Γ ⊢[PRAAx] lt i r) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let j := rowMatch A_tbl s i zA
    let a_F := rowSplitPre A_tbl i s zA
    let w := flagStepWidthVal F p N zF i
    Γ ⊢[PRAAx]
      (compSum (lexCellWidth A_tbl) (i * s + j) (pairT s zA) ≐ a_F) ⋏
      (inst2 (lexCellWidth A_tbl) (i * s + j) (pairT s zA) ≐ w) ⋏
      (w ≐ flagStepWidthVal G p N zG j) ⋏
      Fm.all (lt (var 0) (Syn.shift N) ⟶
        (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
            (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s) ≐ Syn.shift j ⟶
          le (Syn.shift a_F) (var 0) ⋏ lt (var 0) (Syn.shift a_F + Syn.shift w)) ⋏
        (le (Syn.shift a_F) (var 0) ⋏ lt (var 0) (Syn.shift a_F + Syn.shift w) ⟶
          rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
            (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s) ≐ Syn.shift j)) := by
  intro A_tbl zA j a_F w
  have hrt := unsplit_row_col_roundtrip A_tbl hrows hcols hi
  have hj_lt : Γ ⊢[PRAAx] lt j s := hrt.andE₁
  have hcell_eq_row : Γ ⊢[PRAAx] cellVal A_tbl i j zA ≐ rowSum A_tbl s i zA := hrt.andE₂.andE₂.andE₁
  have hrow_eq_col : Γ ⊢[PRAAx] rowSum A_tbl s i zA ≐ colSum A_tbl r j zA := hrt.andE₂.andE₂.andE₂.andE₁
  have hother_row := hrt.andE₂.andE₂.andE₂.andE₂
  have hrow_w := twoFlag_rowSum_eq_flagStepWidth hp hF hG hi
  have hcol_w := twoFlag_colSum_eq_flagStepWidth hp hF hG hj_lt
  have hpref_zero : Γ ⊢[PRAAx] rowSplitLeft A_tbl i j s zA ≐ zero := by
    refine (sum_const_of (offB (lexCellWidth A_tbl)) j zero (pairT (i * s) (pairT s zA)) ?_).eqTrans (mul_zero j)
    ipra_enter [hl] with [hj_lt, hother_row] using [subst_lt, subst_inst2, subst_pairT]
    have hl_s : _ ⊢[PRAAx] lt (var 0) (Syn.shift s) := lt_of_lt_of_le hl (le_of_lt hj_lt)
    have hne : _ ⊢[PRAAx] neg (var 0 ≐ Syn.shift j) :=
      .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl (Syn.shift j)) hl.wk))
    have hq := quo_add_mul_lt (a := Syn.shift i) hl_s
    have hlex := (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl
      (Syn.shift i * Syn.shift s + var 0) (Syn.shift s) (Syn.shift zA)).eqTrans
      (cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _))
    have hoth := Prf.allE (var 0) hother_row
    simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw,
      subst_up_shift_raw, subst_twoFlagData, subst_rowMatch] at hoth
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    have hj_eq : s1 j = rowMatch A_tbl (s1 s) (s1 i) (twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG)) := by
      simp only [j, A_tbl, zA, s1, subst_rowMatch, subst_twoFlagData]
    have hz_eq : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by
      simp only [zA, s1, subst_twoFlagData]
    rw [← hj_eq, ← hz_eq] at hoth
    have hoth0 : lt (var 0) (s1 j) :: List.map Fm.shift Γ ⊢[PRAAx] cellVal A_tbl (Syn.shift i) (var 0) (Syn.shift zA) ≐ zero := by
      simpa only [s1, shift_eq_subst] using (hoth.impE (by simpa only [s1, shift_eq_subst] using hl_s)).impE
        (by simpa only [s1, neg, shift_eq_subst] using hne)
    exact (inst2_offB_pair (lexCellWidth A_tbl) (var 0) (Syn.shift i * Syn.shift s)
      (pairT (Syn.shift s) (Syn.shift zA))).eqTrans (hlex.eqTrans hoth0)
  have hcomp_eq : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (i * s + j) (pairT s zA) ≐ a_F :=
    (twoFlag_row_split_sum_eq A_tbl (zA := zA) hi (le_of_lt hj_lt)).andE₁.eqTrans
      ((congrAdd (.eqRefl a_F) hpref_zero).eqTrans (add_zero a_F))
  have hqj := quo_add_mul_lt (a := i) hj_lt
  have hw_cell : Γ ⊢[PRAAx] inst2 (lexCellWidth A_tbl) (i * s + j) (pairT s zA) ≐ w :=
    (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl (i * s + j) s zA).eqTrans
      ((cellVal_congr A_tbl hqj.andE₁ hqj.andE₂ (.eqRefl zA)).eqTrans (hcell_eq_row.eqTrans hrow_w))
  have hw_G : Γ ⊢[PRAAx] w ≐ flagStepWidthVal G p N zG j :=
    hrow_w.eqSymm.eqTrans (hrow_eq_col.eqTrans hcol_w)
  have ht_lt : Γ ⊢[PRAAx] lt (i * s + j) (r * s) :=
    lt_of_lt_of_le (lt_congr (.eqRefl _) (succ_mul i s).eqSymm (Order.add_lt_add_left (i * s) hj_lt))
      (mul_le_mul_right s hi)
  have hdt := (compSum_twoFlag_eq_iter hp hF hG hs1 (le_of_lt ht_lt)).eqSymm.eqTrans hcomp_eq
  have hdt1 := (compSum_twoFlag_eq_iter hp hF hG hs1 ht_lt).eqSymm.eqTrans
    ((sum_succ (lexCellWidth A_tbl) (i * s + j) (pairT s zA)).eqTrans (congrAdd hcomp_eq hw_cell))
  have hiff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s) ≐ Syn.shift j ⟶
        le (Syn.shift a_F) (var 0) ⋏ lt (var 0) (Syn.shift a_F + Syn.shift w)) ⋏
      (le (Syn.shift a_F) (var 0) ⋏ lt (var 0) (Syn.shift a_F + Syn.shift w) ⟶
        rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s) ≐ Syn.shift j)) := by
    ipra_enter [hk] with [hp, hF, hG, hs1, hrows, hcols, hi, hj_lt, ht_lt, hdt, hdt1]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, subst_prime_local,
        subst_isFlag, subst_unsplitRows, subst_unsplitCols, PTm.subst_add]
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    let k : PTm (n + 1) := var 0
    let tk := colCellIdx F G (s1 p) (s1 N) (s1 r) (s1 s) (s1 zF) (s1 zG) k
    let Δk := lt k (s1 N) :: List.map Fm.shift Γ
    have hsp := colCellIdx_spec hp hF hG hk
    refine .andI (.impI ?_) (.impI ?_)
    · let Δk1 := (rem tk (s1 s) ≐ s1 j) :: Δk
      have hrem_eq : Δk1 ⊢[PRAAx] rem tk (s1 s) ≐ s1 j := Prf.hyp0
      have hqt_lt := quo_lt_of_lt_mul hsp.andE₁
      have hsp1 := hsp.wk (ψ := rem tk (s1 s) ≐ s1 j)
      have htk_eq : Δk1 ⊢[PRAAx] tk ≐ quo tk (s1 s) * s1 s + s1 j :=
        (div_mod_at (x := tk) (Common.pos_of_one_le hs1.wk)).andE₁.eqTrans
          (congrAdd (mul_comm _ _) hrem_eq)
      have hzA_eq1 : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by simp only [zA, s1, subst_twoFlagData]
      have hcell_pos : Δk1 ⊢[PRAAx] le one (cellVal A_tbl (quo tk (s1 s)) (s1 j) (s1 zA)) := by
        have hd_pos := pos_monus_of_lt_local (lt_of_le_of_lt hsp1.andE₂.andE₁ hsp1.andE₂.andE₂.andE₁)
        have hstep_d0 := compSum_twoFlag_eq_iter hp.wk hF.wk hG.wk hs1.wk hsp1.andE₁
        rw [← hzA_eq1] at hstep_d0
        have hstep_d := (sum_succ (lexCellWidth A_tbl) tk (pairT (s1 s) (s1 zA))).eqSymm.eqTrans hstep_d0
        have hstep_0 := compSum_twoFlag_eq_iter hp.wk hF.wk hG.wk hs1.wk (le_of_lt hsp1.andE₁)
        rw [← hzA_eq1] at hstep_0
        have hweq : Δk1 ⊢[PRAAx] inst2 (lexCellWidth A_tbl) tk (pairT (s1 s) (s1 zA)) ≐
            monus (fstT (twoFlagBasisIter F G (s1 p) (s1 N) (s1 s) (s1 zF) (s1 zG) (succ tk)))
              (fstT (twoFlagBasisIter F G (s1 p) (s1 N) (s1 s) (s1 zF) (s1 zG) tk)) :=
          (add_monus' _ _).eqSymm.eqTrans (monus_congr hstep_d hstep_0)
        have hcw := (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at (Γ := Δk1) A_tbl tk (s1 s) (s1 zA)).eqTrans
          (cellVal_congr A_tbl (.eqRefl _) hrem_eq (.eqRefl _))
        exact le_congr (.eqRefl one) (hweq.eqSymm.eqTrans hcw) hd_pos
      have hcol_i : Δk1 ⊢[PRAAx] quo tk (s1 s) ≐ s1 i := by
        have hri := unsplit_row_col_roundtrip (Γ := Δk1) A_tbl hrows.wk hcols.wk hqt_lt.wk
        have hoth := Prf.allE (s1 j) hri.andE₂.andE₂.andE₂.andE₂
        simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
          PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hoth
        rw [← hzA_eq1] at hoth
        have hjm : Δk1 ⊢[PRAAx] s1 j ≐ rowMatch A_tbl (s1 s) (quo tk (s1 s)) (s1 zA) :=
          .orE (eq_or_ne (s1 j) (rowMatch A_tbl (s1 s) (quo tk (s1 s)) (s1 zA))) Prf.hyp0
            (.botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (le_antisymm
              (le_congr (.eqRefl one) ((hoth.impE hj_lt.wk).wk.impE Prf.hyp0) hcell_pos.wk) (zero_le one))))
        have hcm : Δk1 ⊢[PRAAx] colMatch A_tbl (s1 r) (s1 j) (s1 zA) ≐ quo tk (s1 s) := by
          ipra_rw [hjm] using [subst_colMatch]
          have hri1 := hri.andE₂.andE₁
          rw [← hzA_eq1] at hri1
          exact hri1
        have hri_i := (unsplit_row_col_roundtrip (Γ := Δk1) A_tbl hrows.wk hcols.wk hi.wk).andE₂.andE₁
        rw [← hzA_eq1] at hri_i
        have hj_s1 : s1 j = rowMatch A_tbl (s1 s) (s1 i) (s1 zA) := by
          simp only [j, A_tbl, zA, s1, subst_rowMatch, subst_twoFlagData]
        rw [← hj_s1] at hri_i
        exact hcm.eqSymm.eqTrans hri_i
      have htk_t : Δk1 ⊢[PRAAx] tk ≐ s1 i * s1 s + s1 j :=
        htk_eq.eqTrans (congrAdd (congrMul hcol_i (.eqRefl (s1 s))) (.eqRefl (s1 j)))
      have hd0_eq : Δk1 ⊢[PRAAx] fstT (twoFlagBasisIter F G (s1 p) (s1 N) (s1 s) (s1 zF) (s1 zG) tk) ≐ s1 a_F := by
        ipra_rw [htk_t] using [subst_fstT, subst_twoFlagBasisIter]; exact hdt.wk
      have hd1_eq : Δk1 ⊢[PRAAx] fstT (twoFlagBasisIter F G (s1 p) (s1 N) (s1 s) (s1 zF) (s1 zG) (succ tk)) ≐ s1 a_F + s1 w := by
        ipra_rw [htk_t] using [subst_fstT, subst_twoFlagBasisIter, PTm.subst_succ]; exact hdt1.wk
      exact .andI (le_congr hd0_eq (.eqRefl k) hsp1.andE₂.andE₁)
        (lt_congr (.eqRefl k) hd1_eq hsp1.andE₂.andE₂.andE₁)
    · have htk_t := colCellIdx_eq_of_interval hp.wk hF.wk hG.wk ht_lt.wk
        (le_congr hdt.wk.eqSymm (.eqRefl k) Prf.hyp0.andE₁)
        (lt_congr (.eqRefl k) hdt1.wk.eqSymm Prf.hyp0.andE₂)
      exact (rem_congr htk_t (.eqRefl (s1 s))).eqTrans (quo_add_mul_lt hj_lt.wk).andE₂
  exact .andI hcomp_eq (.andI hw_cell (.andI hw_G hiff))

/-- 7. Under an unsplit two-flag contingency table, the `j`-th `G`-flag diagonal block
(`j = rowMatch i`) of any `A ∈ Stab(F) ∩ Stab(G)` is conjugate to the `i`-th row diagonal block
of `L * A * P` via the rectangular `subBlock` transition matrices `E, E_inv`. -/
theorem unsplit_flagDiagBlock_G_conjugate_twoFlag {F G : PTm 2} {p N r s zF zG i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hi : Γ ⊢[PRAAx] lt i r)
    (_hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_presF : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hA_presG : Γ ⊢[PRAAx] preservesFlag G p N s A zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let j := rowMatch A_tbl s i zA
    let a_F := rowSplitPre A_tbl i s zA
    let w := flagStepWidthVal F p N zF i
    let b_F := rowSplitPost A_tbl r i s zA
    let a_G := fstT (flagBasisIter G p N zG j)
    let b_G := monus N (a_G + w)
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let P_G := sndT (flagBasisIter G p N zG s)
    let L_G := frameInverse p N N P_G
    let E := subBlock p N a_G w b_G a_F w (mul p N N N L_G P)
    let E_inv := subBlock p N a_F w b_F a_G w (mul p N N N L P_G)
    Γ ⊢[PRAAx]
      basisChange p w E E_inv ⋏
      (flagDiagBlock G p N s zG j A ≐
        conjugate p w E E_inv (diagBlock p N a_F w b_F (conjugate p N L P A))) := by
  intro A_tbl zA j a_F w b_F a_G b_G P L P_G L_G E E_inv
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hrt := unsplit_row_col_roundtrip A_tbl hrows hcols hi
  have hj_lt : Γ ⊢[PRAAx] lt j s := hrt.andE₁
  have hrb := twoFlag_row_bounds_eq_flagStep hp hF hG hs1 hi
  have hwF_eq : Γ ⊢[PRAAx] rowSplitLeft A_tbl i s s zA ≐ w := hrb.andE₂.andE₁
  have hNF : Γ ⊢[PRAAx] N ≐ a_F + (w + b_F) :=
    hrb.andE₂.andE₂.andE₂.eqTrans (congrAdd (.eqRefl a_F) (congrAdd hwF_eq (.eqRefl b_F)))
  have hinv := unsplit_row_col_interval_eq hp hF hG hs1 hrows hcols hi
  have hw_G : Γ ⊢[PRAAx] w ≐ flagStepWidthVal G p N zG j := hinv.andE₂.andE₂.andE₁
  have hiff_k := hinv.andE₂.andE₂.andE₂
  have hgb := flagStep_bounds hp hG hj_lt
  have hNG : Γ ⊢[PRAAx] N ≐ a_G + (w + b_G) :=
    hgb.andE₂.andE₂.andE₂.eqTrans
      (congrAdd hgb.andE₁ (congrAdd hw_G.eqSymm (monus_congr (.eqRefl N) (congrAdd hgb.andE₁ hw_G.eqSymm))))
  have haGw : Γ ⊢[PRAAx] a_G + w ≐ fstT (flagBasisIter G p N zG (succ j)) :=
    (congrAdd hgb.andE₁.eqSymm hw_G).eqTrans hgb.andE₂.andE₁
  have hbcP := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hbcG := (flagBasis_spec hp hG).andE₂.andE₁
  let C := mul p N N N L_G P
  let Cinv := mul p N N N L P_G
  let M_G := conjugate p N L_G P_G A
  let B := conjugate p N L P A
  have hC_lt : Γ ⊢[PRAAx] lt C (size p N N) := mul_lt N N N L_G P h1
  have hCi_lt : Γ ⊢[PRAAx] lt Cinv (size p N N) := mul_lt N N N L P_G h1
  have hMG_lt : Γ ⊢[PRAAx] lt M_G (size p N N) := conjugate_lt N L_G P_G A h1
  have hB_lt : Γ ⊢[PRAAx] lt B (size p N N) := conjugate_lt N L P A h1
  -- Support lemmas quantified over arbitrary context extensions `Δ` via `ipra_enter` directly.
  have hC_low_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        le (Syn.shift (Syn.shift a_G)) (var 1) ⟶
        lt (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
          (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
          (Syn.shift (Syn.shift j)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift C)) (var 1) (var 0) ≐ zero)) := by
    ipra_enter [hrN, hkN, hrg, hjk] with [hp, hF, hG, hj_lt]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, subst_entry, subst_prime_local, subst_isFlag,
        subst_twoFlagBasis, subst_twoFlagBasisInv, subst_flagBasisIter, subst_frameInverse, subst_mul, subst_fstT, subst_sndT]
    have h1' := le_trans Common.one_le_two hp.andE₁
    have hsp := colCellIdx_spec hp hF hG hkN
    have hmem_jk := ((interInd_ne_zero_iff F G _ _ _).mp hsp.andE₂.andE₂.andE₂).andE₂
    have hcv_lt := colVec_lt (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift P)) (var 0) h1'
    have hmem_j := subOf_at (isFlag_le hG hjk (le_of_lt hj_lt)) (by simpa [P, subst_twoFlagBasis, shift_eq_subst] using hcv_lt) hmem_jk
    have hz := flagBasis_coord_lower_zero hp hG (le_of_lt hj_lt) (by simpa [P, subst_twoFlagBasis, shift_eq_subst] using hcv_lt) hmem_j
      (by simpa [a_G, subst_fstT, subst_flagBasisIter, shift_eq_subst] using hrg) hrN
    exact (entry_colVec_eq (M := Syn.shift (Syn.shift C)) (c := var 0) h1' hrN).eqSymm.eqTrans
      ((entry_congr_all (.eqRefl _) (.eqRefl _) (by simpa [C, L_G, P_G, P, subst_mul, subst_frameInverse, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis, shift_eq_subst] using colVec_mul_eq h1' hkN) (.eqRefl _) (.eqRefl zero)).eqTrans hz)
  have hC_low_succ_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        le (Syn.shift (Syn.shift (a_G + w))) (var 1) ⟶
        lt (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
          (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
          (succ (Syn.shift (Syn.shift j))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift C)) (var 1) (var 0) ≐ zero)) := by
    ipra_enter [hrN, hkN, hrg, hjk] with [hp, hF, hG, hj_lt, haGw]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, subst_entry, subst_prime_local, subst_isFlag, PTm.subst_add,
        subst_twoFlagBasis, subst_twoFlagBasisInv, subst_flagBasisIter, subst_frameInverse, subst_mul, subst_fstT, subst_sndT]
    have h1' := le_trans Common.one_le_two hp.andE₁
    have hsp := colCellIdx_spec hp hF hG hkN
    have hmem_jk := ((interInd_ne_zero_iff F G _ _ _).mp hsp.andE₂.andE₂.andE₂).andE₂
    have hcv_lt := colVec_lt (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift P)) (var 0) h1'
    have hmem_j1 := subOf_at (isFlag_le hG hjk hj_lt) (by simpa [P, subst_twoFlagBasis, shift_eq_subst] using hcv_lt) hmem_jk
    have hz := flagBasis_coord_lower_zero hp hG hj_lt (by simpa [P, subst_twoFlagBasis, shift_eq_subst] using hcv_lt) hmem_j1
      (by simpa [a_G, subst_fstT, subst_flagBasisIter, shift_eq_subst] using le_congr haGw (.eqRefl _) hrg) hrN
    exact (entry_colVec_eq (M := Syn.shift (Syn.shift C)) (c := var 0) h1' hrN).eqSymm.eqTrans
      ((entry_congr_all (.eqRefl _) (.eqRefl _) (by simpa [C, L_G, P_G, P, subst_mul, subst_frameInverse, subst_sndT, subst_flagBasisIter, subst_twoFlagBasis, shift_eq_subst] using colVec_mul_eq h1' hkN) (.eqRefl _) (.eqRefl zero)).eqTrans hz)
  have hCi_low_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (a_G + w))) ⟶
        le (succ (Syn.shift (Syn.shift j))) (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
          (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Cinv)) (var 1) (var 0) ≐ zero)) := by
    ipra_enter [hrN, hk, hjr] with [hp, hF, hG, hj_lt, haGw, hNG]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, subst_entry, subst_prime_local, subst_isFlag, PTm.subst_add,
        subst_twoFlagBasis, subst_twoFlagBasisInv, subst_flagBasisIter, subst_frameInverse, subst_mul, subst_fstT, subst_sndT]
    have h1' := le_trans Common.one_le_two hp.andE₁
    have hk_j1 := lt_congr (.eqRefl _) haGw hk
    have hk_N := lt_of_lt_of_le hk (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hNG.eqSymm) (le_add_right _ _))
    have hcv_lt := colVec_lt (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift P_G)) (var 0) h1'
    have hmemG := flagBasis_prefix_col_in_subspace hp hG hj_lt hk_j1
    have hmemIG := (interInd_ne_zero_iff F G _ _ _).mpr
      (.andI (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_top hF (by simpa [P_G, subst_sndT, subst_flagBasisIter, shift_eq_subst] using hcv_lt)) hmemG)
    have hz := twoFlag_rect_coord_vanish hp hF hG (le_refl _) hj_lt (by simpa [P_G, subst_sndT, subst_flagBasisIter, shift_eq_subst] using hcv_lt) hmemIG hrN (.orI₂ hjr)
    exact (entry_colVec_eq (M := Syn.shift (Syn.shift Cinv)) (c := var 0) h1' hrN).eqSymm.eqTrans
      ((entry_congr_all (.eqRefl _) (.eqRefl _) (by simpa [Cinv, L, P_G, subst_mul, subst_twoFlagBasisInv, subst_sndT, subst_flagBasisIter, shift_eq_subst] using colVec_mul_eq h1' hk_N) (.eqRefl _) (.eqRefl zero)).eqTrans hz)
  have hCi_low_j_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a_G)) ⟶
        le (Syn.shift (Syn.shift j)) (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
          (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Cinv)) (var 1) (var 0) ≐ zero)) := by
    ipra_enter [hrN, hk, hjr] with [hp, hF, hG, hj_lt, hgb, hNG]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, subst_entry, subst_prime_local, subst_isFlag, PTm.subst_add,
        subst_twoFlagBasis, subst_twoFlagBasisInv, subst_flagBasisIter, subst_frameInverse, subst_mul, subst_fstT, subst_sndT]
    have h1' := le_trans Common.one_le_two hp.andE₁
    have hk_N := lt_of_lt_of_le hk (le_trans (le_add_right _ _) (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hNG.eqSymm) (le_add_right _ _)))
    have hcv_lt := colVec_lt (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift P_G)) (var 0) h1'
    have hmemG := flagBasis_prefix_col_in_subspace hp hG (le_of_lt hj_lt)
      (by simpa only [a_G, subst_fstT, subst_flagBasisIter, shift_eq_subst] using hk)
    have hmemIG := (interInd_ne_zero_iff F G _ _ _).mpr
      (.andI (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.isFlag_top hF (by simpa [P_G, subst_sndT, subst_flagBasisIter, shift_eq_subst] using hcv_lt)) hmemG)
    have hz := twoFlag_rect_coord_vanish hp hF hG (le_refl _) (le_of_lt hj_lt) (by simpa [P_G, subst_sndT, subst_flagBasisIter, shift_eq_subst] using hcv_lt) hmemIG hrN (.orI₂ hjr)
    exact (entry_colVec_eq (M := Syn.shift (Syn.shift Cinv)) (c := var 0) h1' hrN).eqSymm.eqTrans
      ((entry_congr_all (.eqRefl _) (.eqRefl _) (by simpa [Cinv, L, P_G, subst_mul, subst_twoFlagBasisInv, subst_sndT, subst_flagBasisIter, shift_eq_subst] using colVec_mul_eq h1' hk_N) (.eqRefl _) (.eqRefl zero)).eqTrans hz)
  have hrem_ne_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (var 0) (Syn.shift a_F) ⋎ le (Syn.shift a_F + Syn.shift w) (var 0)) ⟶
      lt (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
        (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s)) (Syn.shift j) ⋎
      le (succ (Syn.shift j)) (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
        (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s))) := by
    ipra_enter [hk, hout] with [hiff_k]
      using [subst_lt, subst_le, subst_rem_local, subst_colCellIdx, PTm.subst_add]
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    let r0 := rem (colCellIdx F G (s1 p) (s1 N) (s1 r) (s1 s) (s1 zF) (s1 zG) (var 0)) (s1 s)
    refine .orE (lt_or_le r0 (s1 j)) (.orI₁ Prf.hyp0) ?_
    refine .orE (lt_or_eq_of_le Prf.hyp0) (.orI₂ Prf.hyp0) ?_
    have hiff2 := (hiff_k.wk (ψ := le (s1 j) r0)).wk (ψ := s1 j ≐ r0)
    have hq := Prf.allE (var 0) hiff2
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_rowMatch, subst_twoFlagData, subst_flagStepWidthVal,
      rowSplitPre, subst_compSum_local, subst_pairT, PTm.subst_mul, PTm.subst_add,
      Syn.subst_var, Syn.inst_zero,       subst_inst_shift_raw, subst_up_shift_raw] at hq
    have hj1_eq : s1 j = rowMatch A_tbl (s1 s) (s1 i) (twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG)) := by
      simp only [j, A_tbl, zA, s1, subst_rowMatch, subst_twoFlagData]
    have haF1_eq : s1 a_F = compSum (lexCellWidth A_tbl) (s1 i * s1 s) (pairT (s1 s) (twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG))) := by
      simp only [a_F, rowSplitPre, A_tbl, zA, s1, subst_compSum_local, subst_pairT, PTm.subst_mul, subst_twoFlagData]
    have hw1_eq : s1 w = flagStepWidthVal F (s1 p) (s1 N) (s1 zF) (s1 i) := by
      simp only [w, s1, subst_flagStepWidthVal]
    rw [← hj1_eq, ← haF1_eq, ← hw1_eq] at hq
    have heq_jr : (s1 j ≐ r0) :: le (s1 j) r0 ::
        (lt (var 0) (s1 a_F) ⋎ le (s1 a_F + s1 w) (var 0)) :: lt (var 0) (s1 N) :: List.map Fm.shift Γ ⊢[PRAAx] r0 ≐ s1 j :=
      (Prf.hyp0 : _ ⊢[PRAAx] s1 j ≐ r0).eqSymm
    have hin := (hq.impE hk.wk.wk).andE₁.impE heq_jr
    exact .orE hout.wk.wk
      (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0 hin.wk.andE₁)))
      (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le hin.wk.andE₂ Prf.hyp0)))
  -- 1. `C * Cinv = I` ⇒ `E * E_inv = I`.
  have hCCi : Γ ⊢[PRAAx] mul p N N N C Cinv ≐ unit p N :=
    (mat_mul_assoc N N N N L_G P (mul p N N N L P_G) h1).eqTrans
      ((mul_eq p N N N (.eqRefl L_G)
        ((mat_mul_assoc N N N N P L P_G h1).eqSymm.eqTrans
          ((mul_eq p N N N (basisChange_reverse hp.andE₁ hbcP) (.eqRefl P_G)).eqTrans (unit_mul hp.andE₁ hbcG.andE₁)))).eqTrans
      hbcG.andE₂.andE₂)
  have hEEi : Γ ⊢[PRAAx] mul p w w w E E_inv ≐ unit p w := by
    have hsb := subBlock_mul_of_support h1 hNG hNF hNG hC_lt hCi_lt (by
      ipra_enter [hr', hc', hk', hout'] with [hNG, hC_low_all, hCi_low_all, hrem_ne_all]
        using [subst_lt, subst_le, subst_entry, PTm.subst_add]
      have hrN := lt_congr (.eqRefl _) hNG.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hr' (le_add_right _ _)))
      have hre0 := Prf.allE (var 0) hrem_ne_all
      simp only [Fm.subst_imp, Fm.subst_or, subst_lt, subst_le, subst_rem_local, subst_colCellIdx,
        PTm.subst_add, PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, subst_up_shift_raw] at hre0
      have hre := (hre0.impE hk').impE hout'
      have hc1 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_G)) + var 2) hC_low_all
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hc1
      have hc2 := Prf.allE (var 0) (hc1.impE hrN)
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_zero, up_inst_one,
        subst_inst_shift_raw, shift_eq_subst] at hc2
      have hci1 := Prf.allE (var 0) hCi_low_all
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw, subst_up_shift_raw] at hci1
      have hci2 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_G)) + var 1) (hci1.impE hk')
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
        Syn.subst_var, up_inst_one, subst_inst_shift_raw, shift_eq_subst] at hci2
      refine .orE hre ?_ ?_
      · exact .orI₁ (((hc2.impE hk').impE (le_add_right _ _)).wk.impE Prf.hyp0)
      · exact .orI₂ ((hci2.impE (Order.add_lt_add_left _ hc')).wk.impE Prf.hyp0))
    have hdu : Γ ⊢[PRAAx] subBlock p N a_G w b_G a_G w (unit p N) ≐ unit p w :=
      LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation.diagBlock_unit hp.andE₁ hNG
    exact hsb.eqSymm.eqTrans ((subBlock_congr_mat hCCi).eqTrans hdu)
  -- 2. `Cinv * C = I` ⇒ `E_inv * E = I`.
  have hCiC : Γ ⊢[PRAAx] mul p N N N Cinv C ≐ unit p N :=
    (mat_mul_assoc N N N N L P_G (mul p N N N L_G P) h1).eqTrans
      ((mul_eq p N N N (.eqRefl L)
        ((mat_mul_assoc N N N N P_G L_G P h1).eqSymm.eqTrans
          ((mul_eq p N N N (basisChange_reverse hp.andE₁ hbcG) (.eqRefl P)).eqTrans (unit_mul hp.andE₁ hbcP.andE₁)))).eqTrans
      hbcP.andE₂.andE₂)
  have hEiE : Γ ⊢[PRAAx] mul p w w w E_inv E ≐ unit p w := by
    have hsb := subBlock_mul_of_support h1 hNF hNG hNF hCi_lt hC_lt (by
      ipra_enter [hr', hc', hk', hout'] with [hNF, hCi_low_j_all, hC_low_succ_all, hiff_k]
        using [subst_lt, subst_le, subst_entry, PTm.subst_add]
      have hrN := lt_congr (.eqRefl _) hNF.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hr' (le_add_right _ _)))
      have hcN := lt_congr (.eqRefl _) hNF.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hc' (le_add_right _ _)))
      have hj3_eq : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) j)) =
          rowMatch A_tbl
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) s)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) i)))
            (twoFlagData
              (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p)))
              (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N)))
              (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF)))
              (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG)))) := by
        simp only [j, A_tbl, zA, subst_rowMatch, subst_twoFlagData]
      have hkr := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 2) hiff_k
      simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_flagStepWidthVal, subst_rowMatch, subst_twoFlagData, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hkr
      have hjr := (hkr.impE hrN).andE₂.impE (.andI (le_add_right _ _)
        (Order.add_lt_add_left _ (by simpa only [w, subst_flagStepWidthVal, shift_eq_subst] using hr')))
      rw [← hj3_eq] at hjr
      have hkc := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 1) hiff_k
      simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_flagStepWidthVal, subst_rowMatch, subst_twoFlagData, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hkc
      have hjc := (hkc.impE hcN).andE₂.impE (.andI (le_add_right _ _)
        (Order.add_lt_add_left _ (by simpa only [w, subst_flagStepWidthVal, shift_eq_subst] using hc')))
      rw [← hj3_eq] at hjc
      have hci1 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 2) hCi_low_j_all
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hci1
      have hci2 := Prf.allE (var 0) (hci1.impE hrN)
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, up_zero_raw, up_inst_one,         subst_inst_shift_raw, shift_eq_subst] at hci2
      have hc1 := Prf.allE (var 0) hC_low_succ_all
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw, subst_up_shift_raw] at hc1
      have hc2 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 1) (hc1.impE hk')
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
        subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, up_zero_raw, up_inst_one, inst_succ_raw,
        subst_inst_shift_raw, shift_eq_subst] at hc2
      refine .orE hout' ?_ ?_
      · exact .orI₁ ((hci2.wk.impE Prf.hyp0).impE (le_congr (.eqRefl _) hjr.wk.eqSymm (le_refl _)))
      · exact .orI₂ (((hc2.impE hcN).wk.impE Prf.hyp0).impE
          (lt_congr hjc.wk.eqSymm (.eqRefl _) (le_refl (succ _)))))
    have hdu : Γ ⊢[PRAAx] subBlock p N a_F w b_F a_F w (unit p N) ≐ unit p w :=
      LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation.diagBlock_unit hp.andE₁ hNF
    exact hsb.eqSymm.eqTrans ((subBlock_congr_mat hCiC).eqTrans hdu)
  -- 3. `M_G * C = C * B`.
  have hMGC_eq_CB : Γ ⊢[PRAAx] mul p N N N M_G C ≐ mul p N N N C B := by
    unfold M_G C B conjugate
    have hL : Γ ⊢[PRAAx] mul p N N N (mul p N N N (mul p N N N L_G A) P_G) (mul p N N N L_G P) ≐
        mul p N N N (mul p N N N L_G A) P :=
      (mat_mul_assoc N N N N (mul p N N N L_G A) P_G (mul p N N N L_G P) h1).eqTrans
        (mul_eq p N N N (.eqRefl _) ((mat_mul_assoc N N N N P_G L_G P h1).eqSymm.eqTrans
          ((mul_eq p N N N (basisChange_reverse hp.andE₁ hbcG) (.eqRefl P)).eqTrans (unit_mul hp.andE₁ hbcP.andE₁))))
    have hR : Γ ⊢[PRAAx] mul p N N N (mul p N N N L_G P) (mul p N N N (mul p N N N L A) P) ≐
        mul p N N N (mul p N N N L_G A) P :=
      (mat_mul_assoc N N N N L_G P (mul p N N N (mul p N N N L A) P) h1).eqTrans
        ((mul_eq p N N N (.eqRefl L_G) ((mul_eq p N N N (.eqRefl P) (mat_mul_assoc N N N N L A P h1)).eqTrans
          ((mat_mul_assoc N N N N P L (mul p N N N A P) h1).eqSymm.eqTrans
            ((mul_eq p N N N (basisChange_reverse hp.andE₁ hbcP) (.eqRefl _)).eqTrans
              (unit_mul hp.andE₁ (mul_lt N N N A P h1)))))).eqTrans (mat_mul_assoc N N N N L_G A P h1).eqSymm)
    exact hL.eqTrans hR.eqSymm
  -- 4. `subBlock(M_G * C) = flagDiagBlock G j A * E` and `subBlock(C * B) = E * diagBlock(B)`.
  have hMG_sb : Γ ⊢[PRAAx] subBlock p N a_G w b_G a_G w M_G ≐ flagDiagBlock G p N s zG j A :=
    diagBlock_congr_all (.eqRefl p) (.eqRefl N) hgb.andE₁.eqSymm hw_G
      (monus_congr (.eqRefl N) (congrAdd hgb.andE₁.eqSymm hw_G)) (.eqRefl M_G)
  have hsbL := subBlock_mul_of_support h1 hNG hNG hNF hMG_lt hC_lt (by
    ipra_enter [hr', hc', hk', hout'] with [hp, hG, hNG, hNF, hj_lt, hgb, hA_presG, hC_low_succ_all, hiff_k]
      using [subst_lt, subst_le, subst_entry, PTm.subst_add]
    have hrN := lt_congr (.eqRefl _) hNG.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hr' (le_add_right _ _)))
    have hcN := lt_congr (.eqRefl _) hNF.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hc' (le_add_right _ _)))
    have hj3_eq : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) j)) =
        rowMatch A_tbl
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) s)))
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) i)))
          (twoFlagData
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG)))) := by
      simp only [j, A_tbl, zA, subst_rowMatch, subst_twoFlagData]
    have hkc := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 1) hiff_k
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_flagStepWidthVal, subst_rowMatch, subst_twoFlagData, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hkc
    have hjc := (hkc.impE hcN).andE₂.impE (.andI (le_add_right _ _)
      (Order.add_lt_add_left _ (by simpa only [w, subst_flagStepWidthVal, shift_eq_subst] using hc')))
    rw [← hj3_eq] at hjc
    have hc1 := Prf.allE (var 0) hC_low_succ_all
    simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw, subst_up_shift_raw] at hc1
    have hc2 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 1) (hc1.impE hk')
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_entry, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, up_zero_raw, up_inst_one, inst_succ_raw,
      subst_inst_shift_raw, shift_eq_subst] at hc2
    refine .orE hout' ?_ ?_
    · exact .orI₁ (by
        simpa only [M_G, L_G, P_G, a_G, subst_conjugate, subst_frameInverse, subst_fstT, subst_sndT,
          subst_flagBasisIter, shift_eq_subst] using
          flag_stabilizer_entry_zero hp.wk hG.wk hA_presG.wk (le_of_lt hj_lt.wk)
            (by simpa only [a_G, subst_fstT, subst_flagBasisIter, shift_eq_subst] using le_add_right _ _)
            hrN.wk
            (by simpa only [a_G, subst_fstT, subst_flagBasisIter, shift_eq_subst] using Prf.hyp0))
    · exact .orI₂ (((hc2.impE hcN).wk.impE Prf.hyp0).impE
        (lt_congr hjc.wk.eqSymm (.eqRefl _) (le_refl (succ _)))))
  have hsbR := subBlock_mul_of_support h1 hNG hNF hNF hC_lt hB_lt (by
    ipra_enter [hr', hc', hk', hout'] with [hp, hF, hG, hNG, hNF, hA_presF, hA_presG, hC_low_all, hrem_ne_all, hiff_k]
      using [subst_lt, subst_le, subst_entry, PTm.subst_add]
    have hrN := lt_congr (.eqRefl _) hNG.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hr' (le_add_right _ _)))
    have hcN := lt_congr (.eqRefl _) hNF.eqSymm (Order.add_lt_add_left _ (lt_of_lt_of_le hc' (le_add_right _ _)))
    have hkc := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_F)) + var 1) hiff_k
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_flagStepWidthVal, subst_rowMatch, subst_twoFlagData, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hkc
    have hjc := (hkc.impE hcN).andE₂.impE (.andI (le_add_right _ _)
      (Order.add_lt_add_left _ (by simpa only [w, subst_flagStepWidthVal, shift_eq_subst] using hc')))
    have hj_s3 : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) j)) =
        rowMatch A_tbl
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) s)))
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) i)))
          (twoFlagData
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF)))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG)))) := by
      simp only [j, A_tbl, zA, subst_rowMatch, subst_twoFlagData]
    rw [← hj_s3] at hjc
    have hre0 := Prf.allE (var 0) hrem_ne_all
    simp only [Fm.subst_imp, Fm.subst_or, subst_lt, subst_le, subst_rem_local, subst_colCellIdx,
      PTm.subst_add, PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw, subst_up_shift_raw] at hre0
    have hre := (hre0.impE hk').impE hout'
    have hc1 := Prf.allE (Syn.shift (Syn.shift (Syn.shift a_G)) + var 2) hC_low_all
    simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_entry, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw, shift_eq_subst, subst_up_shift_raw] at hc1
    have hc2 := Prf.allE (var 0) (hc1.impE hrN)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_rem_local,
      subst_colCellIdx, subst_entry, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, up_zero_raw, up_inst_one,       subst_inst_shift_raw, shift_eq_subst] at hc2
    refine .orE hre ?_ ?_
    · exact .orI₁ (((hc2.impE hk').impE (le_add_right _ _)).wk.impE Prf.hyp0)
    · exact .orI₂ (by
        simpa only [lt, B, L, P, subst_conjugate, subst_twoFlagBasisInv, subst_twoFlagBasis, shift_eq_subst] using
          twoFlag_concrete_joint_stabilizer_entry_zero hp.wk hF.wk hG.wk hA_presF.wk hA_presG.wk hk'.wk hcN.wk
            (.orI₂ (lt_congr hjc.wk.eqSymm (.eqRefl _) Prf.hyp0))))
  have hcomm : Γ ⊢[PRAAx]
      mul p w w w (flagDiagBlock G p N s zG j A) E ≐
      mul p w w w E (diagBlock p N a_F w b_F B) :=
    (mul_eq p w w w hMG_sb.eqSymm (.eqRefl E)).eqTrans
      (hsbL.eqSymm.eqTrans ((subBlock_congr_mat hMGC_eq_CB).eqTrans hsbR))
  have hdb_G_lt : Γ ⊢[PRAAx] lt (flagDiagBlock G p N s zG j A) (size p w w) :=
    lt_congr (.eqRefl _) (by ipra_rw [hw_G] using [subst_size] : Γ ⊢[PRAAx] size p w w ≐ size p _ _).eqSymm
      (diagBlock_lt p N _ _ _ M_G h1)
  have hfin : Γ ⊢[PRAAx] flagDiagBlock G p N s zG j A ≐ conjugate p w E E_inv (diagBlock p N a_F w b_F B) :=
    ((mat_mul_assoc w w w w (flagDiagBlock G p N s zG j A) E E_inv h1).eqTrans
      ((mul_eq p w w w (.eqRefl _) hEEi).eqTrans (mul_unit hp.andE₁ hdb_G_lt))).eqSymm.eqTrans
      (mul_eq p w w w hcomm (.eqRefl E_inv))
  exact .andI (.andI (subBlock_lt _ _ _ _ _ _ _ _ h1) (.andI (subBlock_lt _ _ _ _ _ _ _ _ h1) hEiE)) hfin

/-- 8. Direct conjugacy between `flagDiagBlock G j A` and `flagDiagBlock F i A` under an unsplit
two-flag contingency table (`j = rowMatch i`), discharging Wave 88's `hconj_match` hypothesis. -/
theorem unsplit_flagDiagBlock_F_G_conjugate {F G : PTm 2} {p N r s zF zG i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hi : Γ ⊢[PRAAx] lt i r)
    (hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_presF : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hA_presG : Γ ⊢[PRAAx] preservesFlag G p N s A zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let j := rowMatch A_tbl s i zA
    let a_F := rowSplitPre A_tbl i s zA
    let w := flagStepWidthVal F p N zF i
    let b_F := rowSplitPost A_tbl r i s zA
    let a_G := fstT (flagBasisIter G p N zG j)
    let b_G := monus N (a_G + w)
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let P_F := sndT (flagBasisIter F p N zF r)
    let L_F := frameInverse p N N P_F
    let P_G := sndT (flagBasisIter G p N zG s)
    let L_G := frameInverse p N N P_G
    let E := subBlock p N a_G w b_G a_F w (mul p N N N L_G P)
    let E_inv := subBlock p N a_F w b_F a_G w (mul p N N N L P_G)
    let C_d := diagBlock p N a_F w b_F (mul p N N N L_F P)
    let Cinv_d := diagBlock p N a_F w b_F (mul p N N N L P_F)
    let Q := mul p w w w E Cinv_d
    let Q_inv := mul p w w w C_d E_inv
    Γ ⊢[PRAAx]
      basisChange p w Q_inv Q ⋏
      (flagDiagBlock G p N s zG j A ≐ conjugate p w Q Q_inv (flagDiagBlock F p N r zF i A)) := by
  intro A_tbl zA j a_F w b_F a_G b_G P L P_F L_F P_G L_G E E_inv C_d Cinv_d Q Q_inv
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hcF := LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.flagDiagBlock_conjugate_twoFlagBasis
    hp hF hG hs1 hi hA_lt hA_presF
  have hwF_eq : Γ ⊢[PRAAx] rowSplitLeft A_tbl i s s zA ≐ w := hcF.andE₂.andE₁
  have hbcF_d : Γ ⊢[PRAAx] basisChange p w C_d Cinv_d := by
    have h0 := hcF.andE₂.andE₂.andE₂.andE₁
    have hcd1 : Γ ⊢[PRAAx] diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L_F P) ≐ C_d :=
      diagBlock_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) hwF_eq (.eqRefl _) (.eqRefl _)
    have hcd2 : Γ ⊢[PRAAx] diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L P_F) ≐ Cinv_d :=
      diagBlock_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) hwF_eq (.eqRefl _) (.eqRefl _)
    have hsz : Γ ⊢[PRAAx] size p (rowSplitLeft A_tbl i s s zA) (rowSplitLeft A_tbl i s s zA) ≐ size p w w := by
      ipra_rw [hwF_eq] using [subst_size]
    refine .andI (lt_congr hcd1 hsz h0.andE₁) (.andI (lt_congr hcd2 hsz h0.andE₂.andE₁) ?_)
    have hm : Γ ⊢[PRAAx] mul p (rowSplitLeft A_tbl i s s zA) (rowSplitLeft A_tbl i s s zA) (rowSplitLeft A_tbl i s s zA)
        (diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L P_F))
        (diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L_F P)) ≐ mul p w w w Cinv_d C_d := by
      ipra_rw [hwF_eq] using [subst_mul, subst_diagBlock]
    have hu : Γ ⊢[PRAAx] unit p (rowSplitLeft A_tbl i s s zA) ≐ unit p w := by
      ipra_rw [hwF_eq] using [subst_unit]
    exact hm.eqSymm.eqTrans (h0.andE₂.andE₂.eqTrans hu)
  have hF_conj : Γ ⊢[PRAAx] diagBlock p N a_F w b_F (conjugate p N L P A) ≐
      conjugate p w Cinv_d C_d (flagDiagBlock F p N r zF i A) := by
    have h0 := hcF.andE₂.andE₂.andE₂.andE₂
    have hL : Γ ⊢[PRAAx] diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (conjugate p N L P A) ≐
        diagBlock p N a_F w b_F (conjugate p N L P A) :=
      diagBlock_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) hwF_eq (.eqRefl _) (.eqRefl _)
    have hR : Γ ⊢[PRAAx] conjugate p (rowSplitLeft A_tbl i s s zA)
        (diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L P_F))
        (diagBlock p N a_F (rowSplitLeft A_tbl i s s zA) b_F (mul p N N N L_F P))
        (flagDiagBlock F p N r zF i A) ≐
        conjugate p w Cinv_d C_d (flagDiagBlock F p N r zF i A) := by
      ipra_rw [hwF_eq] using [subst_conjugate, subst_diagBlock]
    exact hL.eqSymm.eqTrans (h0.eqTrans hR)
  have hcG := unsplit_flagDiagBlock_G_conjugate_twoFlag hp hF hG hs1 hrows hcols hi hA_lt hA_presF hA_presG
  have hbcE := hcG.andE₁
  have hG_conj := hcG.andE₂
  have hQQi : Γ ⊢[PRAAx] mul p w w w Q Q_inv ≐ unit p w :=
    (mat_mul_assoc w w w w E Cinv_d (mul p w w w C_d E_inv) h1).eqTrans
      ((mul_eq p w w w (.eqRefl E)
        ((mat_mul_assoc w w w w Cinv_d C_d E_inv h1).eqSymm.eqTrans
          ((mul_eq p w w w hbcF_d.andE₂.andE₂ (.eqRefl E_inv)).eqTrans (unit_mul hp.andE₁ hbcE.andE₂.andE₁)))).eqTrans
      (basisChange_reverse hp.andE₁ hbcE))
  have hbcQ : Γ ⊢[PRAAx] basisChange p w Q_inv Q :=
    .andI (mul_lt w w w _ _ h1) (.andI (mul_lt w w w _ _ h1) hQQi)
  have hconj_eq : Γ ⊢[PRAAx]
      flagDiagBlock G p N s zG j A ≐ conjugate p w Q Q_inv (flagDiagBlock F p N r zF i A) := by
    have hsub := hG_conj.eqTrans (mul_eq p w w w (mul_eq p w w w (.eqRefl E) hF_conj) (.eqRefl E_inv))
    unfold conjugate Q Q_inv
    have ha1 := mat_mul_assoc w w w w E (mul p w w w Cinv_d (flagDiagBlock F p N r zF i A)) C_d h1
    have ha2 := mat_mul_assoc w w w w E Cinv_d (flagDiagBlock F p N r zF i A) h1
    have ha4 := mat_mul_assoc w w w w (mul p w w w (mul p w w w E Cinv_d) (flagDiagBlock F p N r zF i A)) C_d E_inv h1
    exact hsub.eqTrans
      ((mul_eq p w w w (ha1.eqSymm.eqTrans (mul_eq p w w w ha2.eqSymm (.eqRefl C_d))) (.eqRefl E_inv)).eqTrans ha4)
  exact .andI hbcQ hconj_eq

private theorem unsplit_primaryValue_flagDiagBlock_G_eq_twoFlag {F G : PTm 2}
    {p N r s zF zG d H i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hv : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i r)
    (hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_presF : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hA_presG : Γ ⊢[PRAAx] preservesFlag G p N s A zG) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let j := rowMatch A_tbl s i zA
    let a_F := rowSplitPre A_tbl i s zA
    let w := flagStepWidthVal F p N zF i
    let b_F := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx] ZT.eq
      (primaryValue p (flagStepWidthVal G p N zG j) d H (flagDiagBlock G p N s zG j A))
      (primaryValue p w d H (diagBlock p N a_F w b_F (conjugate p N L P A))) := by
  intro A_tbl zA j a_F w b_F P L
  have hw_G := (unsplit_row_col_interval_eq hp hF hG hs1 hrows hcols hi).andE₂.andE₂.andE₁
  have hcG := unsplit_flagDiagBlock_G_conjugate_twoFlag hp hF hG hs1 hrows hcols hi hA_lt hA_presF hA_presG
  have h1 := primaryValue_congr_all (.eqRefl p) hw_G.eqSymm (.eqRefl d) (.eqRefl H) hcG.andE₂
  have hbc_swap : Γ ⊢[PRAAx] basisChange p w _ _ :=
    .andI hcG.andE₁.andE₂.andE₁ (.andI hcG.andE₁.andE₁ (basisChange_reverse hp.andE₁ hcG.andE₁))
  exact zt_eq_trans h1 (primary_conjugate_eq hv hbc_swap).andE₁

/-! ## Section 3 — Split-row/col vanishing, mismatch vanishing & unsplit evaluation (4 theorems) -/

private theorem split_of_vecOffDiag_ne_zero (A : PTm 2) {c x : PTm n}
    (hne : Γ ⊢[PRAAx] neg (vecOffDiag A c x ≐ zero)) :
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift c) ⋏
      le one (vecSum A (var 0) (Syn.shift x)) ⋏
      le one (inst2 A (var 0) (Syn.shift x))) := by
  have hex1 : Γ ⊢[PRAAx] exB (vecOffDiagBody A) c x ≐ one := by
    refine .orE (ex_cases (vecOffDiagBody A) c x) ?_ Prf.hyp0
    have hall0 : (exB (vecOffDiagBody A) c x ≐ zero) :: Γ ⊢[PRAAx] vecOffDiag A c x ≐ zero := by
      refine (sum_const_of (vecOffDiagBody A) c zero x ?_).eqTrans (mul_zero c)
      ipra_enter [hj] using [exB, allB, subst_ap2, subst_inst2]
      exact ex_none (vecOffDiagBody A) Prf.hyp1 hj
    exact .botE _ (hne.wk.impE hall0)
  have hw := ex_elim (vecOffDiagBody A) hex1
  let k := wit (vecOffDiagBody A) c x
  have hprod_ne : Γ ⊢[PRAAx] neg (vecSum A k x * inst2 A k x ≐ zero) :=
    .impI (hw.andE₂.wk.impE ((vecOffDiagBody_at A k x).wk.eqTrans Prf.hyp0))
  have hsum_pos := lt_of_not_zero (.impI (hprod_ne.wk.impE (mul_eq_zero_of_left Prf.hyp0)))
  have hval_pos := lt_of_not_zero (.impI (hprod_ne.wk.impE (mul_eq_zero_of_right Prf.hyp0)))
  refine Prf.exI k ?_
  simpa only [Fm.subst_and, subst_lt, subst_le, subst_vecSum, subst_inst2, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.andI hw.andE₁ (Prf.andI hsum_pos hval_pos)

/-- 9. Concrete split-row vanishing directly from `rowOffDiag A_tbl s i zA ≠ 0`. -/
theorem twoFlag_primary_pairing_split_row_offDiag_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG i zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF)))
    (hsplit : Γ ⊢[PRAAx] neg (rowOffDiag (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG) ≐ zero)) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let zA := twoFlagData p N zF zG
  have hex := split_of_vecOffDiag_ne_zero A_tbl hsplit
  refine .exE hex ?_
  let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
  let c : PTm (n + 1) := var 0
  let Δ := (lt c (s1 s) ⋏ le one (vecSum A_tbl c (pairT (s1 i) (s1 zA))) ⋏
    le one (inst2 A_tbl c (pairT (s1 i) (s1 zA)))) :: List.map Fm.shift Γ
  have hc_lt : Δ ⊢[PRAAx] lt c (s1 s) := Prf.hyp0.andE₁
  have hs1 : Δ ⊢[PRAAx] le one (s1 s) := lt_of_le_of_lt (zero_le c) hc_lt
  have hleft_eq : Δ ⊢[PRAAx] rowSplitLeft A_tbl (s1 i) c (s1 s) (s1 zA) ≐
      vecSum A_tbl c (pairT (s1 i) (s1 zA)) := by
    refine sum_congr_bounded (offB (lexCellWidth A_tbl)) A_tbl
      (pairT (s1 i * s1 s) (pairT (s1 s) (s1 zA))) (pairT (s1 i) (s1 zA)) c ?_
    ipra_enter [hl] with [hc_lt] using [subst_lt, subst_inst2, subst_pairT]
    have hq := quo_add_mul_lt (a := Syn.shift (s1 i)) (lt_of_lt_of_le hl (le_of_lt hc_lt))
    exact (inst2_offB_pair (lexCellWidth A_tbl) (var 0) _ _).eqTrans
      ((LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl _ _ _).eqTrans
        (cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _)))
  have hright_ge : Δ ⊢[PRAAx] le (inst2 A_tbl c (pairT (s1 i) (s1 zA)))
      (rowSplitRight A_tbl (s1 i) c (s1 s) (s1 zA)) := by
    have hterm := term_le_sum
      (offB (lexCellWidth A_tbl)) (i := zero) (M := monus (s1 s) c)
      (x := pairT (s1 i * s1 s + c) (pairT (s1 s) (s1 zA))) (pos_monus_of_lt_local hc_lt)
    have h0 := inst2_offB_pair (Γ := Δ) (lexCellWidth A_tbl) zero (s1 i * s1 s + c) (pairT (s1 s) (s1 zA))
    have hq := quo_add_mul_lt (a := s1 i) hc_lt
    have hval := h0.eqTrans ((congrInst2 (lexCellWidth A_tbl) (add_zero _) (.eqRefl _)).eqTrans
      ((LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl _ _ _).eqTrans
        (cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _))))
    exact le_congr hval (.eqRefl _) hterm
  have hres := twoFlag_primary_pairing_split_row_zero (Γ := Δ) (dHF := dHF) (dHG := dHG)
    (p := s1 p) (N := s1 N) (r := s1 r) (s := s1 s) (zF := s1 zF) (zG := s1 zG)
    (i := s1 i) (c := c) (zDF := s1 zDF) (zDG := s1 zDG)
    (by
      have h0 : Δ ⊢[PRAAx] (prime p).subst (fun k => var k.succ) := hp.shift.wk
      rwa [subst_prime_local] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (isFlag F p N r zF).subst (fun k => var k.succ) := hF.shift.wk
      rwa [subst_isFlag] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (isFlag G p N s zG).subst (fun k => var k.succ) := hG.shift.wk
      rwa [subst_isFlag] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (lt i r).subst (fun k => var k.succ) := hi.shift.wk
      rwa [subst_lt] at h0)
    (le_of_lt hc_lt) hs1
    (by
      have h0 : Δ ⊢[PRAAx] (valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF))).subst (fun k => var k.succ) := hv.shift.wk
      simpa only [subst_valid, subst_fstT, subst_sndT, subst_inst2] using h0)
    (le_congr (.eqRefl one) (by simpa only [A_tbl, zA, s1, subst_twoFlagData] using hleft_eq.eqSymm) Prf.hyp0.andE₂.andE₁)
    (le_trans Prf.hyp0.andE₂.andE₂ (by simpa only [A_tbl, zA, s1, subst_twoFlagData] using hright_ge))
  simpa only [Fm.shift, s1, ZT.subst_eq, ZT.subst_ofNat, ZB.subst_sum, subst_size, subst_pairT,
    subst_twoFlagJointStabData, subst_twoFlagPrimaryPairData, PTm.subst_zero, shift_eq_subst] using hres

/-- 10. Concrete split-column vanishing directly from `colOffDiag A_tbl r j zA ≠ 0`. -/
theorem twoFlag_primary_pairing_split_col_offDiag_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG j zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] lt j s)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dHG j zDG)) (sndT (inst2 dHG j zDG)))
    (hsplit : Γ ⊢[PRAAx] neg (colOffDiag (cellDimBody (twoFlagDimTable F G)) r j (twoFlagData p N zF zG) ≐ zero)) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let A_sw := cellDimBody (twoFlagDimTable G F)
  let zA := twoFlagData p N zF zG
  let zSw := twoFlagData p N zG zF
  have hcol_eq_row : Γ ⊢[PRAAx] colOffDiag A_tbl r j zA ≐ rowOffDiag A_sw r j zSw := by
    refine sum_congr_bounded (vecOffDiagBody (transposeCell A_tbl)) (vecOffDiagBody A_sw)
      (pairT j zA) (pairT j zSw) r ?_
    ipra_enter [hi] with [hp, hF, hG, hj] using [subst_lt, subst_inst2, subst_pairT]
    let Δi := lt (var 0) (Syn.subst (fun k => var k.succ) r) :: List.map Fm.shift Γ
    have h1 := vecOffDiagBody_at (Γ := Δi)
      (transposeCell A_tbl) (var 0) (pairT (Syn.shift j) (Syn.shift zA))
    have h2 := vecOffDiagBody_at (Γ := Δi)
      A_sw (var 0) (pairT (Syn.shift j) (Syn.shift zSw))
    have hpt : Δi ⊢[PRAAx] inst2 (transposeCell A_tbl) (var 0) (pairT (Syn.shift j) (Syn.shift zA)) ≐
        inst2 A_sw (var 0) (pairT (Syn.shift j) (Syn.shift zSw)) :=
      (transposeCell_at A_tbl (var 0) (Syn.shift j) (Syn.shift zA)).eqTrans
        (by simpa only [A_tbl, A_sw, zA, zSw, cellVal, subst_twoFlagData, shift_eq_subst] using (twoFlag_cellDim_swap_eq hp hF hG hi hj).eqSymm)
    have hsum : Δi ⊢[PRAAx] vecSum (transposeCell A_tbl) (var 0) (pairT (Syn.shift j) (Syn.shift zA)) ≐
        vecSum A_sw (var 0) (pairT (Syn.shift j) (Syn.shift zSw)) := by
      refine sum_congr_bounded (transposeCell A_tbl) A_sw _ _ (var 0) ?_
      ipra_enter [hl] with [hp, hF, hG, hi, hj] using [subst_lt, subst_inst2, subst_pairT]
      exact (transposeCell_at A_tbl (var 0) _ _).eqTrans
        (by simpa only [A_tbl, A_sw, zA, zSw, cellVal, subst_twoFlagData, shift_eq_subst] using
          (twoFlag_cellDim_swap_eq hp hF hG (lt_of_lt_of_le hl (le_of_lt hi)) hj).eqSymm)
    exact h1.eqTrans ((congrMul hsum hpt).eqTrans h2.eqSymm)
  have hsplit_sw : Γ ⊢[PRAAx] neg (rowOffDiag A_sw r j zSw ≐ zero) :=
    .impI (hsplit.wk.impE (hcol_eq_row.wk.eqTrans Prf.hyp0))
  have hex := split_of_vecOffDiag_ne_zero A_sw hsplit_sw
  refine .exE hex ?_
  let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
  let c' : PTm (n + 1) := var 0
  let Δ := (lt c' (s1 r) ⋏ le one (vecSum A_sw c' (pairT (s1 j) (s1 zSw))) ⋏
    le one (inst2 A_sw c' (pairT (s1 j) (s1 zSw)))) :: List.map Fm.shift Γ
  have hc_lt : Δ ⊢[PRAAx] lt c' (s1 r) := Prf.hyp0.andE₁
  have hr1 : Δ ⊢[PRAAx] le one (s1 r) := lt_of_le_of_lt (zero_le c') hc_lt
  have hleft_eq : Δ ⊢[PRAAx] rowSplitLeft A_sw (s1 j) c' (s1 r) (s1 zSw) ≐
      vecSum A_sw c' (pairT (s1 j) (s1 zSw)) := by
    refine sum_congr_bounded (offB (lexCellWidth A_sw)) A_sw
      (pairT (s1 j * s1 r) (pairT (s1 r) (s1 zSw))) (pairT (s1 j) (s1 zSw)) c' ?_
    ipra_enter [hl] with [hc_lt] using [subst_lt, subst_inst2, subst_pairT]
    have hq := quo_add_mul_lt (a := Syn.shift (s1 j)) (lt_of_lt_of_le hl (le_of_lt hc_lt))
    exact (inst2_offB_pair (lexCellWidth A_sw) (var 0) _ _).eqTrans
      ((LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_sw _ _ _).eqTrans
        (cellVal_congr A_sw hq.andE₁ hq.andE₂ (.eqRefl _)))
  have hright_ge : Δ ⊢[PRAAx] le (inst2 A_sw c' (pairT (s1 j) (s1 zSw)))
      (rowSplitRight A_sw (s1 j) c' (s1 r) (s1 zSw)) := by
    have hterm := term_le_sum
      (offB (lexCellWidth A_sw)) (i := zero) (M := monus (s1 r) c')
      (x := pairT (s1 j * s1 r + c') (pairT (s1 r) (s1 zSw))) (pos_monus_of_lt_local hc_lt)
    have h0 := inst2_offB_pair (Γ := Δ) (lexCellWidth A_sw) zero (s1 j * s1 r + c') (pairT (s1 r) (s1 zSw))
    have hq := quo_add_mul_lt (a := s1 j) hc_lt
    have hval := h0.eqTrans ((congrInst2 (lexCellWidth A_sw) (add_zero _) (.eqRefl _)).eqTrans
      ((LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_sw _ _ _).eqTrans
        (cellVal_congr A_sw hq.andE₁ hq.andE₂ (.eqRefl _))))
    exact le_congr hval (.eqRefl _) hterm
  have hres := twoFlag_primary_pairing_split_col_zero (Γ := Δ) (dHF := dHF) (dHG := dHG)
    (p := s1 p) (N := s1 N) (r := s1 r) (s := s1 s) (zF := s1 zF) (zG := s1 zG)
    (j := s1 j) (c' := c') (zDF := s1 zDF) (zDG := s1 zDG)
    (by
      have h0 : Δ ⊢[PRAAx] (prime p).subst (fun k => var k.succ) := hp.shift.wk
      rwa [subst_prime_local] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (isFlag F p N r zF).subst (fun k => var k.succ) := hF.shift.wk
      rwa [subst_isFlag] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (isFlag G p N s zG).subst (fun k => var k.succ) := hG.shift.wk
      rwa [subst_isFlag] at h0)
    (by
      have h0 : Δ ⊢[PRAAx] (lt j s).subst (fun k => var k.succ) := hj.shift.wk
      rwa [subst_lt] at h0)
    (le_of_lt hc_lt) hr1
    (by
      have h0 : Δ ⊢[PRAAx] (valid p (fstT (inst2 dHG j zDG)) (sndT (inst2 dHG j zDG))).subst (fun k => var k.succ) := hv.shift.wk
      simpa only [subst_valid, subst_fstT, subst_sndT, subst_inst2] using h0)
    (le_congr (.eqRefl one) (by simpa only [A_sw, zSw, s1, subst_twoFlagData] using hleft_eq.eqSymm) Prf.hyp0.andE₂.andE₁)
    (le_trans Prf.hyp0.andE₂.andE₂ (by simpa only [A_sw, zSw, s1, subst_twoFlagData] using hright_ge))
  simpa only [Fm.shift, s1, ZT.subst_eq, ZT.subst_ofNat, ZB.subst_sum, subst_size, subst_pairT,
    subst_twoFlagJointStabData, subst_twoFlagPrimaryPairData, PTm.subst_zero, shift_eq_subst] using hres

/-- 11. Vanishing of the concrete two-flag primary pairing for an unsplit contingency table when
some matched pair `(i, rowMatch i)` carries distinct valid primary labels. -/
theorem twoFlag_primary_pairing_unsplit_mismatch_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG i zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hi : Γ ⊢[PRAAx] lt i r)
    (hvF : Γ ⊢[PRAAx] valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF)))
    (hvG : Γ ⊢[PRAAx] valid p
      (fstT (inst2 dHG (rowMatch (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG)) zDG))
      (sndT (inst2 dHG (rowMatch (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG)) zDG)))
    (hne : Γ ⊢[PRAAx] neg (
      fstT (inst2 dHF i zDF) ≐
        fstT (inst2 dHG (rowMatch (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG)) zDG) ⋏
      sndT (inst2 dHF i zDF) ≐
        sndT (inst2 dHG (rowMatch (cellDimBody (twoFlagDimTable F G)) s i (twoFlagData p N zF zG)) zDG))) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let zA := twoFlagData p N zF zG
  let j := rowMatch A_tbl s i zA
  have hrt := unsplit_row_col_roundtrip A_tbl hrows hcols hi
  have hj_lt : Γ ⊢[PRAAx] lt j s := hrt.andE₁
  have hs1 : Γ ⊢[PRAAx] le one s := lt_of_le_of_lt (zero_le j) hj_lt
  have hwF_pos : Γ ⊢[PRAAx] le one (flagStepWidthVal F p N zF i) :=
    le_congr (.eqRefl one) (twoFlag_rowSum_eq_flagStepWidth hp hF hG hi) (unsplitRows_at A_tbl hrows hi).andE₁
  have hw_eq : Γ ⊢[PRAAx] flagStepWidthVal F p N zF i ≐ flagStepWidthVal G p N zG j :=
    (unsplit_row_col_interval_eq hp hF hG hs1 hrows hcols hi).andE₂.andE₂.andE₁
  have hconj_match :
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one ⟶
        Fm.ex (Fm.ex (basisChange (Syn.shift (Syn.shift (Syn.shift p)))
            (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 1) (var 0) ⋏
          (flagDiagBlock G (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
              (Syn.shift (Syn.shift (Syn.shift s))) (Syn.shift (Syn.shift (Syn.shift zG)))
              (Syn.shift (Syn.shift (Syn.shift j))) (var 2) ≐
            conjugate (Syn.shift (Syn.shift (Syn.shift p)))
              (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 0) (var 1)
              (flagDiagBlock F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift zF)))
                (Syn.shift (Syn.shift (Syn.shift i))) (var 2)))))) := by
    ipra_enter [hA, hind] with [hp, hF, hG, hs1, hrows, hcols, hi]
      using [subst_lt, subst_size, subst_inst2, subst_twoFlagJointStabData, subst_prime_local,
        subst_isFlag, subst_unsplitRows, subst_unsplitCols, subst_flagStepWidthVal,
        subst_flagDiagBlock, subst_basisChange, subst_conjugate]
    have hst := (twoFlagJointStabInd_eq_one_iff hp hF hG hA).mp hind
    have hcc := unsplit_flagDiagBlock_F_G_conjugate hp hF hG hs1 hrows hcols hi hA
      hst.andE₂.andE₁ hst.andE₂.andE₂
    have hex := ex2_conj_intro hcc
    simpa only [j, A_tbl, zA, Fm.shift, subst_flagDiagBlock, subst_flagStepWidthVal, subst_rowMatch, subst_twoFlagData,
      subst_basisChange, subst_conjugate, Syn.subst_var, var_succ_succ_zero, shift_eq_subst, subst_up_shift_raw] using hex
  exact twoFlag_primary_pairing_distinct_matched_zero hp hF hG hi hj_lt hvF hvG hwF_pos hw_eq hconj_match hne

/-- Helper: collapse an `r * s` `zprod` row-by-row when each row `i < r` has `rowMatch i < s`
as its unique active factor and all other factors in row `i` equal `1`. -/
private theorem zprod_row_collapse (f g : ZB) (S : PTm 2) {r s xf zS yg : PTm n}
    (hmatch : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (inst2 S (var 0) (Syn.shift zS)) (Syn.shift s) ⋏
      ZT.eq (f.val (var 0 * Syn.shift s + inst2 S (var 0) (Syn.shift zS)) (Syn.shift xf))
            (g.val (var 0) (Syn.shift yg)) ⋏
      Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        neg (var 0 ≐ inst2 S (var 1) (Syn.shift (Syn.shift zS))) ⟶
        ZT.eq (f.val (var 1 * Syn.shift (Syn.shift s) + var 0) (Syn.shift (Syn.shift xf))) (ZT.ofNat one)))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f (r * s) xf) (zprod g r yg) := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶ ZT.eq (zprod f (k * s) xf) (zprod g k yg) := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, PTm.subst_mul,
      PTm.subst_zero, PTm.subst_succ]
    · refine .impI ?_
      exact zt_eq_trans (zt_eq_trans (zt_congr_zprod_len f (zero_mul _) _) (zprod_zero f _))
        (zt_eq_symm (zprod_zero g _))
    · ipra_step [ih] with [hmatch]
        using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, PTm.subst_mul,
          PTm.subst_zero, PTm.subst_succ]
      refine .impI ?_
      let k0 : PTm (n + 1) := var 0
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun i => var i.succ)
      let Δ := le (succ k0) (s1 r) ::
        (le k0 (s1 r) ⟶ ZT.eq (zprod f (k0 * s1 s) (s1 xf)) (zprod g k0 (s1 yg))) ::
        List.map Fm.shift Γ
      have hk_lt : Δ ⊢[PRAAx] lt k0 (s1 r) := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (zprod f (k0 * s1 s) (s1 xf)) (zprod g k0 (s1 yg)) :=
        ih.wk.impE (le_of_lt hk_lt)
      have hmatch1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (s1 r)) ⟶
          lt (inst2 S (var 0) (Syn.shift (s1 zS))) (Syn.shift (s1 s)) ⋏
          ZT.eq (f.val (var 0 * Syn.shift (s1 s) + inst2 S (var 0) (Syn.shift (s1 zS))) (Syn.shift (s1 xf)))
            (g.val (var 0) (Syn.shift (s1 yg))) ⋏
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (s1 s))) ⟶
            neg (var 0 ≐ inst2 S (var 1) (Syn.shift (Syn.shift (s1 zS)))) ⟶
            ZT.eq (f.val (var 1 * Syn.shift (Syn.shift (s1 s)) + var 0) (Syn.shift (Syn.shift (s1 xf))))
              (ZT.ofNat one))).all := by
        simpa only [s1, Fm.subst_all, Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq,
          subst_lt, subst_inst2, ZT.subst_eq, ZT.subst_ofNat, ZB.subst_val,
          PTm.subst_add, PTm.subst_mul, subst_one_local, Syn.subst_var,
          up_zero_raw, up_one_raw, up_succ_raw, var_succ_zero, subst_up_shift_raw, shift_eq_subst] using hmatch.wk
      have hmk0 := Prf.allE k0 hmatch1
      simp only [Fm.subst_and, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
        subst_lt, subst_inst2, ZT.subst_eq, ZT.subst_ofNat, ZB.subst_val,
        PTm.subst_add, PTm.subst_mul, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw,         subst_up_shift_raw, shift_eq_subst] at hmk0
      have hmk := hmk0.impE (by simpa [shift_eq_subst] using hk_lt)
      let j₀ := inst2 S k0 (s1 zS)
      have hj₀_lt : Δ ⊢[PRAAx] lt j₀ (s1 s) := hmk.andE₁
      have hfac_eq : Δ ⊢[PRAAx] ZT.eq (f.val (k0 * s1 s + j₀) (s1 xf)) (g.val k0 (s1 yg)) := hmk.andE₂.andE₁
      have hoth := hmk.andE₂.andE₂
      have hsplit := zprod_split_add (Γ := Δ) f (k0 * s1 s) (s1 s) (s1 xf)
      have hrow_ext := zprod_extract_factor (Γ := Δ) ⟨offB f.pos, offB f.neg⟩ hj₀_lt
        (x := pairT (k0 * s1 s) (s1 xf))
      have hskip_one : Δ ⊢[PRAAx] ZT.eq
          (zprod (skipFactorZB ⟨offB f.pos, offB f.neg⟩) (s1 s) (pairT j₀ (pairT (k0 * s1 s) (s1 xf))))
          (ZT.ofNat one) := by
        refine zprod_const_one_eq _ (s1 s) _ ?_
        ipra_enter [hj] with [hoth] using [subst_lt, ZT.subst_eq, ZB.subst_val, subst_pairT]
        let Δj := lt (var 0) (Syn.subst (fun k => var k.succ) (s1 s)) :: List.map Fm.shift Δ
        refine .orE (eq_or_ne (var 0) (Syn.shift j₀)) ?_ ?_
        · exact skipFactorZB_eq ⟨offB f.pos, offB f.neg⟩ Prf.hyp0
        · have hne : neg (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx] neg (var 0 ≐ Syn.shift j₀) := Prf.hyp0
          let k0s := Syn.subst (fun k => var k.succ) k0 * Syn.subst (fun k => var k.succ) (s1 s)
          have hs := skipFactorZB_ne (Γ := neg (var 0 ≐ Syn.shift j₀) :: Δj) ⟨offB f.pos, offB f.neg⟩
            (x := pairT k0s (Syn.shift (s1 xf))) hne
          have hq0 := Prf.allE (var 0) (hoth.wk (ψ := neg (var 0 ≐ Syn.shift j₀)))
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
            ZT.subst_eq, ZT.subst_ofNat, ZB.subst_val, PTm.subst_add, PTm.subst_mul,
            subst_one_local, Syn.subst_var, Syn.inst_zero,             subst_inst_shift_raw,             subst_up_shift_raw, shift_eq_subst] at hq0
          have hj0_eq : Syn.subst (fun k => var k.succ) j₀ =
              inst2 S (Syn.subst (fun k => var k.succ) k0) (Syn.subst (fun k => var k.succ) (s1 zS)) := by
            simp only [j₀, subst_inst2]
          rw [← hj0_eq] at hq0
          have hq := (hq0.impE (by simpa only [shift_eq_subst] using hj.wk)).impE
            (by simpa only [neg, shift_eq_subst] using hne)
          have hq' : neg (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx]
              ZT.eq (f.val (k0s + var 0) (Syn.shift (s1 xf))) (ZT.ofNat one) := hq
          refine zt_eq_trans hs (ZT.derive ?_)
          rw [offBZB_val f (var 0) _ _, ZT.toZ_eq hq']
      apply ZT.derive
      rw [ZT.toZ_eq (zt_congr_zprod_len f (succ_mul k0 (s1 s)) (s1 xf)),
        ZT.toZ_eq hsplit, ZT.toZ_mul, ZT.toZ_eq hih,
        ZT.toZ_eq hrow_ext, ZT.toZ_mul, offBZB_val f j₀ _ _, ZT.toZ_eq hfac_eq,
        ZT.toZ_eq hskip_one, zt_toZ_ofNat_one,
        ZT.toZ_eq (zprod_succ g k0 (s1 yg)), ZT.toZ_mul]
      ring
  exact (hupto r).impE (le_refl r)

/-- Helper: collapse an `r * s` natural `prodF` row-by-row when each row `i < r` has
`S(i, zS) < s` as its unique active factor matching `g(i, yg)` and all other factors equal `1`. -/
private theorem prod_row_collapse (f g S : PTm 2) {r s xf zS yg : PTm n}
    (hmatch : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (inst2 S (var 0) (Syn.shift zS)) (Syn.shift s) ⋏
      (inst2 f (var 0 * Syn.shift s + inst2 S (var 0) (Syn.shift zS)) (Syn.shift xf) ≐
        inst2 g (var 0) (Syn.shift yg)) ⋏
      Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        neg (var 0 ≐ inst2 S (var 1) (Syn.shift (Syn.shift zS))) ⟶
        inst2 f (var 1 * Syn.shift (Syn.shift s) + var 0) (Syn.shift (Syn.shift xf)) ≐ one))) :
    Γ ⊢[PRAAx] ap2 (prodF f) (r * s) xf ≐ ap2 (prodF g) r yg := by
  have hupto : ∀ (k : PTm n), Γ ⊢[PRAAx] le k r ⟶ ap2 (prodF f) (k * s) xf ≐ ap2 (prodF g) k yg := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_mul,
      PTm.subst_zero, PTm.subst_succ]
    · refine .impI ?_
      exact (congrAp2 (prodF f) (zero_mul _) (.eqRefl _)).eqTrans
        ((prod_zero f _).eqTrans (prod_zero g _).eqSymm)
    · ipra_step [ih] with [hmatch]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_mul,
          PTm.subst_zero, PTm.subst_succ]
      refine .impI ?_
      let k0 : PTm (n + 1) := var 0
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun i => var i.succ)
      let Δ := le (succ k0) (s1 r) ::
        (le k0 (s1 r) ⟶ ap2 (prodF f) (k0 * s1 s) (s1 xf) ≐ ap2 (prodF g) k0 (s1 yg)) ::
        List.map Fm.shift Γ
      have hk_lt : Δ ⊢[PRAAx] lt k0 (s1 r) := Prf.hyp0
      have hih := ih.wk.impE (le_of_lt hk_lt)
      have hmatch1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (s1 r)) ⟶
          lt (inst2 S (var 0) (Syn.shift (s1 zS))) (Syn.shift (s1 s)) ⋏
          inst2 f (var 0 * Syn.shift (s1 s) + inst2 S (var 0) (Syn.shift (s1 zS))) (Syn.shift (s1 xf)) ≐
            inst2 g (var 0) (Syn.shift (s1 yg)) ⋏
          Fm.all (lt (var 0) (Syn.shift (Syn.shift (s1 s))) ⟶
            neg (var 0 ≐ inst2 S (var 1) (Syn.shift (Syn.shift (s1 zS)))) ⟶
            inst2 f (var 1 * Syn.shift (Syn.shift (s1 s)) + var 0) (Syn.shift (Syn.shift (s1 xf))) ≐ one)).all := by
        simpa only [s1, Fm.subst_all, Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq,
          subst_lt, subst_inst2, PTm.subst_add, PTm.subst_mul, subst_one_local,
          Syn.subst_var, up_zero_raw, up_one_raw, up_succ_raw, var_succ_zero, subst_up_shift_raw, shift_eq_subst] using hmatch.wk
      have hmk0 := Prf.allE k0 hmatch1
      simp only [Fm.subst_and, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
        subst_lt, subst_inst2, PTm.subst_add, PTm.subst_mul, subst_one_local,
        Syn.subst_var, Syn.inst_zero,         subst_inst_shift_raw, subst_up_shift_raw, shift_eq_subst] at hmk0
      have hmk := hmk0.impE (by simpa [shift_eq_subst] using hk_lt)
      let j₀ := inst2 S k0 (s1 zS)
      have hsplit : Δ ⊢[PRAAx] ap2 (prodF f) (succ k0 * s1 s) (s1 xf) ≐
          ap2 (prodF f) (k0 * s1 s) (s1 xf) * ap2 (prodF (offB f)) (s1 s) (pairT (k0 * s1 s) (s1 xf)) :=
        (congrAp2 (prodF f) (succ_mul k0 (s1 s)) (.eqRefl (s1 xf))).eqTrans
          (prod_split_at f (k0 * s1 s) (s1 s) (s1 xf))
      have hext := prod_extract_factor (offB f) (x := pairT (k0 * s1 s) (s1 xf)) hmk.andE₁
      let skipF : PTm 2 :=
        let eqB := monus one (monus (var 0) (fstT (var 1)) + monus (fstT (var 1)) (var 0))
        eqB + monus one eqB * inst2 (offB f) (var 0) (sndT (var 1))
      have hskip1 : Δ ⊢[PRAAx] ap2 (prodF skipF) (s1 s) (pairT j₀ (pairT (k0 * s1 s) (s1 xf))) ≐ one := by
        refine prod_one_of_bounded skipF (pairT j₀ (pairT (k0 * s1 s) (s1 xf))) (s1 s) ?_
        ipra_enter [hj] with [hmk1 := hmk] using [subst_lt, subst_inst2, subst_pairT]
        let Δj := lt (var 0) (Syn.subst (fun k => var k.succ) (s1 s)) :: List.map Fm.shift Δ
        let k0s := Syn.subst (fun k => var k.succ) k0 * Syn.subst (fun k => var k.succ) (s1 s)
        let eqF := monus one (monus (var 0) (Syn.shift j₀) + monus (Syn.shift j₀) (var 0))
        have hfst := fst_pair (Γ := Δj) (Syn.shift j₀) (pairT k0s (Syn.shift (s1 xf)))
        have hsnd := snd_pair (Γ := Δj) (Syn.shift j₀) (pairT k0s (Syn.shift (s1 xf)))
        have hsk_at : Δj ⊢[PRAAx]
            inst2 skipF (var 0) (pairT (Syn.shift j₀) (pairT k0s (Syn.shift (s1 xf)))) ≐
              eqF + monus one eqF * inst2 (offB f) (var 0) (pairT k0s (Syn.shift (s1 xf))) := by
          change Δj ⊢[PRAAx] Syn.subst ![var 0, _] skipF ≐ _
          simp only [skipF, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_one_local,
            subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact congrAdd (by ipra_rw [hfst] using [PTm.subst_monus, PTm.subst_add])
            (congrMul (by ipra_rw [hfst] using [PTm.subst_monus, PTm.subst_add]) (congrInst2 (offB f) (.eqRefl _) hsnd))
        refine hsk_at.eqTrans (.orE (eq_or_ne (var 0) (Syn.shift j₀)) ?_ ?_)
        · have heq1 : (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx] eqF ≐ one := by
            have h0 : (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx] var 0 ≐ Syn.shift j₀ := Prf.hyp0
            dsimp only [eqF]
            ipra_rw [h0] using [PTm.subst_monus, PTm.subst_add]
            exact (monus_congr (.eqRefl one) ((congrAdd (monus_self _) (monus_self _)).eqTrans (add_zero zero))).eqTrans
              (monus_eq_of_right_zero (.eqRefl zero))
          exact (congrAdd heq1 (congrMul ((monus_congr (.eqRefl one) heq1).eqTrans (monus_self one)) (.eqRefl _))).eqTrans
            ((congrAdd (.eqRefl one) (zero_mul _)).eqTrans (add_zero one))
        · have hne : neg (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx] neg (var 0 ≐ Syn.shift j₀) := Prf.hyp0
          have hpos : neg (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx]
              le one (monus (var 0) (Syn.shift j₀) + monus (Syn.shift j₀) (var 0)) :=
            .orE (lt_or_le (var 0) (Syn.shift j₀))
              (le_trans (pos_monus_of_lt_local Prf.hyp0) (le_add_left _ _))
              (le_trans (pos_monus_of_lt_local (.orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 (.botE _ (hne.wk.wk.impE Prf.hyp0.eqSymm)))) (le_add_right _ _))
          have heq0 : neg (var 0 ≐ Syn.shift j₀) :: Δj ⊢[PRAAx] eqF ≐ zero := monus_eq_zero_of_le_local hpos
          have hq0 := Prf.allE (var 0) (hmk1.wk (ψ := neg (var 0 ≐ Syn.shift j₀))).andE₂.andE₂
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
            PTm.subst_add, PTm.subst_mul, subst_one_local, Syn.subst_var, Syn.inst_zero,
            subst_inst_shift_raw,
            subst_up_shift_raw, shift_eq_subst] at hq0
          have hj0_eq : Syn.subst (fun k => var k.succ) j₀ =
              inst2 S (Syn.subst (fun k => var k.succ) k0) (Syn.subst (fun k => var k.succ) (s1 zS)) := by
            simp only [j₀, subst_inst2]
          rw [← hj0_eq] at hq0
          have hf1 := (hq0.impE (by simpa only [shift_eq_subst] using hj.wk)).impE
            (by simpa only [neg, shift_eq_subst] using hne)
          have hoff := (inst2_offB_pair f (var 0) k0s (Syn.shift (s1 xf))).eqTrans hf1
          exact (congrAdd heq0 (congrMul ((monus_congr (.eqRefl one) heq0).eqTrans (monus_eq_of_right_zero (.eqRefl zero))) hoff)).eqTrans
            ((congrAdd (.eqRefl zero) (one_mul one)).eqTrans (zero_add one))
      have hfac := (inst2_offB_pair f j₀ (k0 * s1 s) (s1 xf)).eqTrans hmk.andE₂.andE₁
      exact hsplit.eqTrans ((congrMul hih (hext.eqTrans ((congrMul hfac hskip1).eqTrans (Common.mul_one_right _)))).eqTrans
        (prod_succ g k0 (s1 yg)).eqSymm)
  exact (hupto r).impE (le_refl r)

/-- 12. **Exact cleared evaluation of the concrete two-flag primary pairing on an unsplit matched
contingency table**: multiplying the pairing sum over `Stab(F) ∩ Stab(G)` by
`∏_{i<r} clearFactor (flagStepWidth F) i` equals `(∏_{i<r} multF i) · |Stab(F) ∩ Stab(G)|`. -/
theorem twoFlag_primary_pairing_unsplit_matched_cleared {F G dHF dHG multF : PTm 2}
    {p N r s zF zG zDF zDG zMF : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r s (twoFlagData p N zF zG))
    (hcompat : Γ ⊢[PRAAx] labelCompat (rowMatchBody (cellDimBody (twoFlagDimTable F G)))
      (canonPair dHF) (canonPair dHG) r (pairT s (twoFlagData p N zF zG)) zDF zDG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF))) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))) *
        (indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
          (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat (ap2 (prodF multF) r zMF *
        rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG))) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let zA := twoFlagData p N zF zG
  have hbij := unsplit_two_flag_bijection A_tbl r s zA hrows hcols
  have hrs : Γ ⊢[PRAAx] r ≐ s := hbij.andE₁
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ0 := (r ≐ zero) :: Γ
    have hr0 : Δ0 ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have hs0 : Δ0 ⊢[PRAAx] s ≐ zero := hrs.wk.eqSymm.eqTrans hr0
    have hF0 : Δ0 ⊢[PRAAx] isFlag F p N zero zF := by
      have h : Δ0 ⊢[PRAAx] isFlag F p N r zF := hF.wk
      ipra_rw [hr0] at h using [subst_isFlag]; exact h
    have hN0 : Δ0 ⊢[PRAAx] N ≐ zero := isFlag_imp_N_zero hp.wk hF0
    have hsz1 : Δ0 ⊢[PRAAx] size p N N ≐ one := by
      ipra_rw [hN0] using [subst_size]; exact pw_zero _
    have hcf1 : Δ0 ⊢[PRAAx] ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF)) ≐ one :=
      (congrAp2 _ hr0 (.eqRefl _)).eqTrans (prod_zero _ _)
    have hmf1 : Δ0 ⊢[PRAAx] ap2 (prodF multF) r zMF ≐ one :=
      (congrAp2 _ hr0 (.eqRefl _)).eqTrans (prod_zero _ _)
    have h0_lt : Δ0 ⊢[PRAAx] lt zero (size p N N) := lt_congr (.eqRefl zero) hsz1.eqSymm Order.zero_lt_one
    have hp0 : Δ0 ⊢[PRAAx] prime p := hp.wk
    have hgl0 : Δ0 ⊢[PRAAx] isGL p N zero := by
      have hu0 : Δ0 ⊢[PRAAx] unit p N ≐ zero :=
        Order.eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz1 (unit_lt N (le_trans Common.one_le_two hp0.andE₁)))
      exact LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular.isGL_of_left_inv h0_lt h0_lt
        ((mul_eq p N N N hu0.eqSymm hu0.eqSymm).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.basisChange_unit N hp0.andE₁).andE₂.andE₂)
    have hpres0 : Δ0 ⊢[PRAAx] preservesFlag F p N r zero zF ⋏ preservesFlag G p N s zero zG :=
      .andI (isFlag_preserves_of_N_zero hp0.andE₁ hF.wk hN0 h0_lt)
        (isFlag_preserves_of_N_zero hp0.andE₁ hG.wk hN0 h0_lt)
    have hind1 : Δ0 ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) zero (twoFlagJointStabData p N r s zF zG) ≐ one :=
      (twoFlagJointStabInd_eq_one_iff hp0 hF.wk hG.wk h0_lt).mpr (.andI hgl0 hpres0)
    have hsg1 : Δ0 ⊢[PRAAx] inst2 (LeanProofs.IPRA.Foundations.BoundedReflection.sgB (twoFlagJointStabInd F G))
        zero (twoFlagJointStabData p N r s zF zG) ≐ one := by
      rw [LeanProofs.IPRA.Foundations.BoundedReflection.inst2_sgB]
      exact sg_of_one_le (le_congr (.eqRefl one) hind1.eqSymm (le_refl one))
    have hrank1 : Δ0 ⊢[PRAAx] rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) ≐ one :=
      (congrAp2 _ hsz1 (.eqRefl _)).eqTrans ((sum_succ _ zero _).eqTrans
        ((congrAdd (sum_zero (LeanProofs.IPRA.Foundations.BoundedReflection.sgB (twoFlagJointStabInd F G))
          (twoFlagJointStabData p N r s zF zG)) hsg1).eqTrans (zero_add one)))
    have hpf0 : Δ0 ⊢[PRAAx] ZT.eq (flagPrimaryProd F dHF p N r zF zero zDF) (ZT.ofNat one) :=
      zt_eq_trans (zt_congr_zprod_len (flagStepPrimaryZB F dHF) hr0 _) (zprod_zero _ _)
    have hpg0 : Δ0 ⊢[PRAAx] ZT.eq (flagPrimaryProd G dHG p N s zG zero zDG) (ZT.ofNat one) :=
      zt_eq_trans (zt_congr_zprod_len (flagStepPrimaryZB G dHG) hs0 _) (zprod_zero _ _)
    have hpair0 := twoFlagPrimaryPairZB_val (Γ := Δ0) F G dHF dHG p N r zF s zG zDF zDG zero
    have hsc0 := indScaleZB_val (Γ := Δ0) (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)
      zero (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)
    let fsc := indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)
    let zsc := pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)
    have hsum_val : Δ0 ⊢[PRAAx] ZT.eq (fsc.sum (size p N N) zsc) (fsc.val zero zsc) := ZT.derive (by
      simp only [ZB.toZ_sum]
      rw [natEq (congrAp2 _ hsz1 (.eqRefl _)), natEq (congrAp2 _ hsz1 (.eqRefl _)),
        natEq (sum_succ _ zero _), natEq (sum_succ _ zero _),
        natEq (congrAdd (sum_zero _ _) (.eqRefl _)), natEq (congrAdd (sum_zero _ _) (.eqRefl _)),
        natEq (zero_add _), natEq (zero_add _)]
      rfl)
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_ofNat, natEq hcf1, ZT.toZ_eq hsum_val,
      ZT.toZ_eq hsc0, ZT.toZ_mul, ZT.toZ_ofNat, natEq hind1, ZT.toZ_eq hpair0, ZT.toZ_mul,
      ZT.toZ_eq hpf0, ZT.toZ_eq hpg0, zt_toZ_ofNat_one,
      ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq hmf1, natEq hrank1, Q.mk_one, map_one]
    ring
  · let Δ1 := (r ≐ succ (pred r)) :: Γ
    have hp1 : Δ1 ⊢[PRAAx] prime p := hp.wk
    have hF1 : Δ1 ⊢[PRAAx] isFlag F p N r zF := hF.wk
    have hG1 : Δ1 ⊢[PRAAx] isFlag G p N s zG := hG.wk
    have hrows1 : Δ1 ⊢[PRAAx] unsplitRows A_tbl r s zA := hrows.wk
    have hcols1 : Δ1 ⊢[PRAAx] unsplitCols A_tbl r s zA := hcols.wk
    have hcompat1 : Δ1 ⊢[PRAAx] labelCompat (rowMatchBody A_tbl) (canonPair dHF) (canonPair dHG) r (pairT s zA) zDF zDG := hcompat.wk
    have hspecF1 : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
        neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
        le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
        flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
          fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)) := hspecF.wk
    have hbij1 := hbij.wk (ψ := r ≐ succ (pred r))
    have hr1 : Δ1 ⊢[PRAAx] le one r := le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred r))
    have hs1 : Δ1 ⊢[PRAAx] le one s := le_congr (.eqRefl one) hrs.wk hr1
    let w := lexCellWidth A_tbl
    let x := pairT s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let dH_lex : PTm 2 := inst2 dHF (quo (var 0) (fstT (var 1))) (sndT (var 1))
    let mult_lex : PTm 2 := inst2 multF (quo (var 0) (fstT (var 1))) (sndT (var 1))
    let zD := pairT s zDF
    let zMlt := pairT s zMF
    have hspec_lex : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (r * s)) ⟶
        le one (inst2 w (var 0) (Syn.shift x)) ⟶
        valid (Syn.shift p) (fstT (inst2 dH_lex (var 0) (Syn.shift zD))) (sndT (inst2 dH_lex (var 0) (Syn.shift zD))) ⋏
        neg (fstT (inst2 dH_lex (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH_lex (var 0) (Syn.shift zD)) ≐ zero) ⋏
        le one (inst2 mult_lex (var 0) (Syn.shift zMlt)) ⋏
        inst2 w (var 0) (Syn.shift x) ≐
          fstT (inst2 dH_lex (var 0) (Syn.shift zD)) * inst2 mult_lex (var 0) (Syn.shift zMlt)) := by
      ipra_enter [ht, hpos] with [hp1, hF1, hG1, hrows1, hcols1, hspecF1, hs1]
        using [subst_lt, subst_le, subst_inst2, subst_pairT, subst_valid, subst_fstT, subst_sndT]
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
      let t : PTm (n + 1) := var 0
      let it := quo t (s1 s); let jt := rem t (s1 s)
      have hit := quo_lt_of_lt_mul ht
      have hjt := rem_lt_of_lt_mul ht
      let Δt := le one (inst2 w t (s1 x)) :: lt t (s1 r * s1 s) :: List.map Fm.shift Δ1
      have hcw := LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at (Γ := Δt) A_tbl t (s1 s) (s1 zA)
      have hx_eq : s1 x = pairT (s1 s) (s1 zA) := by simp only [x, s1, subst_pairT]
      rw [← hx_eq] at hcw
      have hcell_pos := le_congr (.eqRefl one) hcw hpos
      have hri := unsplit_row_col_roundtrip A_tbl hrows1 hcols1 hit
      have hzA_eq : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by simp only [zA, s1, subst_twoFlagData]
      have hjt_eq : Δt ⊢[PRAAx] jt ≐ rowMatch A_tbl (s1 s) it (s1 zA) := by
        have hoth := Prf.allE jt hri.andE₂.andE₂.andE₂.andE₂
        simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
          PTm.subst_zero, Syn.subst_var, Syn.inst_zero,           subst_inst_shift_raw, shift_eq_subst] at hoth
        exact .orE (eq_or_ne jt (rowMatch A_tbl (s1 s) it (s1 zA))) Prf.hyp0
          (.botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (le_antisymm
            (le_congr (.eqRefl one) ((hoth.impE hjt).wk.impE Prf.hyp0) hcell_pos.wk) (zero_le one))))
      have hrow_it := twoFlag_rowSum_eq_flagStepWidth hp1 hF1 hG1 hit
      rw [← hzA_eq] at hrow_it
      have hwt_eq : Δt ⊢[PRAAx] inst2 w t (s1 x) ≐ flagStepWidthVal F (s1 p) (s1 N) (s1 zF) it :=
        hcw.eqTrans ((cellVal_congr A_tbl (.eqRefl it) hjt_eq (.eqRefl _)).eqTrans
          (hri.andE₂.andE₂.andE₁.eqTrans hrow_it))
      have hd_eq : Δt ⊢[PRAAx] inst2 dH_lex t (s1 zD) ≐ inst2 dHF it (s1 zDF) := by
        change Δt ⊢[PRAAx] Syn.subst ![t, s1 zD] dH_lex ≐ _
        simp only [dH_lex, zD, s1, subst_inst2, subst_quo_local, subst_fstT, subst_sndT, subst_pairT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrInst2 dHF (quo_congr (.eqRefl t) (fst_pair (Γ := Δt) (s1 s) (s1 zDF)))
          (snd_pair (Γ := Δt) (s1 s) (s1 zDF))
      have hm_eq : Δt ⊢[PRAAx] inst2 mult_lex t (s1 zMlt) ≐ inst2 multF it (s1 zMF) := by
        change Δt ⊢[PRAAx] Syn.subst ![t, s1 zMlt] mult_lex ≐ _
        simp only [mult_lex, zMlt, s1, subst_inst2, subst_quo_local, subst_fstT, subst_sndT, subst_pairT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrInst2 multF (quo_congr (.eqRefl t) (fst_pair (Γ := Δt) (s1 s) (s1 zMF)))
          (snd_pair (Γ := Δt) (s1 s) (s1 zMF))
      have hsp := Prf.allE it hspecF1
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_inst_up_shift] at hsp
      have hspi := hsp.impE hit
      exact .andI (by ipra_rw [hd_eq] using [subst_valid, subst_fstT, subst_sndT]; exact hspi.andE₁)
        (.andI (.impI (by
            have h0 : (fstT (inst2 dH_lex t (s1 zD)) ≐ one ⋏ sndT (inst2 dH_lex t (s1 zD)) ≐ zero) :: Δt ⊢[PRAAx]
                fstT (inst2 dH_lex t (s1 zD)) ≐ one ⋏ sndT (inst2 dH_lex t (s1 zD)) ≐ zero := Prf.hyp0
            exact hspi.andE₂.andE₁.wk.impE
              (.andI ((fst_congr hd_eq.wk).eqSymm.eqTrans h0.andE₁)
                ((snd_congr hd_eq.wk).eqSymm.eqTrans h0.andE₂))))
          (.andI (le_congr (.eqRefl one) hm_eq.eqSymm hspi.andE₂.andE₂.andE₁)
            (hwt_eq.eqTrans (hspi.andE₂.andE₂.andE₂.eqTrans (congrMul (fst_congr hd_eq.eqSymm) hm_eq.eqSymm)))))
    have htr := twoFlag_jointStab_signed_sum_to_mbu (Γ := Δ1) (twoFlagPrimaryPairZB F G dHF dHG)
      (zf := twoFlagPrimaryPairData p N r zF s zG zDF zDG) hp1 hF1 hG1 hs1
    have hsumN : Δ1 ⊢[PRAAx] compSum w (r * s) x ≐ N :=
      (compSum_twoFlag_eq_iter hp1 hF1 hG1 hs1 (le_refl (r * s))).eqTrans
        (twoFlagBasis_spec hp1 hF1 hG1).andE₁
    have hpt_eq : Δ1 ⊢[PRAAx] ZT.eq
        ((indScaleZB (maskedBlockUpperGLInd w lexDomMask)
          (conjFuncZB (twoFlagPrimaryPairZB F G dHF dHG))).sum
          (size p (compSum w (r * s) x) (compSum w (r * s) x))
          (pairT (mbuData p (r * s) x s)
            (pairT (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.conjIndData p N P L)
              (twoFlagPrimaryPairData p N r zF s zG zDF zDG))))
        ((indScaleZB (maskedBlockUpperGLInd w lexDomMask)
          (mbuDiagProdZB w (mbuPrimarySqFactorZB w dH_lex))).sum
          (size p (compSum w (r * s) x) (compSum w (r * s) x))
          (pairT (mbuData p (r * s) x s) (pairT (pairT p (r * s)) (pairT x (pairT (pairT p x) zD))))) := by
      apply ZT.derive
      refine ZB.toZ_sum_congr _ _ _ _ _ ?_
      ipra_enter [hB] with [hp1, hF1, hG1, hs1, hrows1, hcols1, hcompat1, hspecF1, hsumN, hbij1]
        using [subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, subst_pairT]
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
      let B : PTm (n + 1) := var 0
      let ΔB := lt B (size (s1 p) (s1 (compSum w (r * s) x)) (s1 (compSum w (r * s) x))) ::
        List.map Fm.shift Δ1
      have hsc1 := indScaleZB_val (Γ := ΔB) (maskedBlockUpperGLInd w lexDomMask)
        (conjFuncZB (twoFlagPrimaryPairZB F G dHF dHG)) B
        (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s))
        (pairT (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.conjIndData (s1 p) (s1 N) (s1 P) (s1 L))
          (twoFlagPrimaryPairData (s1 p) (s1 N) (s1 r) (s1 zF) (s1 s) (s1 zG) (s1 zDF) (s1 zDG)))
      have hsc2 := indScaleZB_val (Γ := ΔB) (maskedBlockUpperGLInd w lexDomMask)
        (mbuDiagProdZB w (mbuPrimarySqFactorZB w dH_lex)) B
        (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s))
        (pairT (pairT (s1 p) (s1 r * s1 s)) (pairT (s1 x) (pairT (pairT (s1 p) (s1 x)) (s1 zD))))
      have hB_or : ΔB ⊢[PRAAx]
          inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ zero ⋎
          inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ one :=
        maskedBlockUpperGLInd_cases w lexDomMask (s1 p) (s1 r * s1 s) (s1 x) (s1 s) B
      refine .orE hB_or ?_ ?_
      · apply ZT.derive
        rw [ZT.toZ_eq hsc1.wk, ZT.toZ_eq hsc2.wk, ZT.toZ_mul, ZT.toZ_mul,
          ZT.toZ_ofNat, natEq Prf.hyp0, Q.mk_zero, map_zero]
        ring
      · let ΔB1 := (inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ one) :: ΔB
        have hB1 : ΔB1 ⊢[PRAAx] inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ one :=
          Prf.hyp0
        have hB_ltN : ΔB1 ⊢[PRAAx] lt B (size (s1 p) (s1 N) (s1 N)) :=
          lt_congr (.eqRefl B) (by ipra_rw [hsumN.wk] using [subst_size]) hB.wk
        have hbc := (twoFlagBasis_spec (Γ := ΔB1) hp1.wk hF1.wk hG1.wk).andE₂.andE₁
        have hP_eq : s1 P = twoFlagBasis F G (s1 p) (s1 N) (s1 r) (s1 s) (s1 zF) (s1 zG) := by
          simp only [P, s1, subst_twoFlagBasis]
        have hL_eq : s1 L = twoFlagBasisInv F G (s1 p) (s1 N) (s1 r) (s1 s) (s1 zF) (s1 zG) := by
          simp only [L, s1, subst_twoFlagBasisInv]
        rw [← hP_eq, ← hL_eq] at hbc
        let A := conjugate (s1 p) (s1 N) (s1 P) (s1 L) B
        have hA_lt : ΔB1 ⊢[PRAAx] lt A (size (s1 p) (s1 N) (s1 N)) :=
          conjugate_lt (s1 N) (s1 P) (s1 L) B (le_trans Common.one_le_two hp1.wk.andE₁)
        have hLA_eq : ΔB1 ⊢[PRAAx] conjugate (s1 p) (s1 N) (s1 L) (s1 P) A ≐ B :=
          conjugate_inverse hp1.wk.andE₁ hbc.andE₂.andE₂ hB_ltN
        have hcs_eq : s1 (compSum w (r * s) x) = compSum w (s1 r * s1 s) (s1 x) := by
          simp only [s1, subst_compSum_local, PTm.subst_mul]
        have hB_lt_cs : ΔB1 ⊢[PRAAx] lt B (size (s1 p) (compSum w (s1 r * s1 s) (s1 x)) (compSum w (s1 r * s1 s) (s1 x))) :=
          Eq.mp (congrArg (fun t => ΔB1 ⊢[PRAAx] lt B (size (s1 p) t t)) hcs_eq)
            (hB.wk (ψ := inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ one))
        have hB_isMBU := ((maskedBlockUpperGLInd_eq_one_iff_local (Γ := ΔB1) w lexDomMask hB_lt_cs).mp hB1).andE₂
        have hpres : ΔB1 ⊢[PRAAx] preservesFlag F (s1 p) (s1 N) (s1 r) A (s1 zF) ⋏ preservesFlag G (s1 p) (s1 N) (s1 s) A (s1 zG) := by
          have hp0 := (twoFlag_mbu_iff_preserves hp1.wk hF1.wk hG1.wk hs1.wk (by simpa only [A, hP_eq, hL_eq] using hA_lt)).mp
            (by ipra_rw [hLA_eq.eqSymm] at hB_isMBU using [subst_isMaskedBlockUpper]
                simpa only [A, hP_eq, hL_eq, w, x, zA, s1, subst_pairT, subst_twoFlagData] using hB_isMBU)
          simpa only [A, hP_eq, hL_eq] using hp0
        have hcfv := conjFuncZB_val (Γ := ΔB1) (twoFlagPrimaryPairZB F G dHF dHG) (s1 p) (s1 N) (s1 P) (s1 L)
          (s1 (twoFlagPrimaryPairData p N r zF s zG zDF zDG)) B
        have hpv := twoFlagPrimaryPairZB_val (Γ := ΔB1) F G dHF dHG (s1 p) (s1 N) (s1 r) (s1 zF) (s1 s) (s1 zG) (s1 zDF) (s1 zDG) A
        have hprod_mbu := mbuDiagProdZB_val (Γ := ΔB1) w (mbuPrimarySqFactorZB w dH_lex)
          (s1 p) (s1 r * s1 s) (s1 x) (pairT (pairT (s1 p) (s1 x)) (s1 zD)) B
        -- Collapse `zprod` over `r * s` to `flagPrimaryProd F * flagPrimaryProd G` via
        -- `zprod_row_collapse`, `zprod_mul_distrib`, and `zprod_reindex_bij`.
        let mbuFac := mbuDiagFactorZB w (mbuPrimarySqFactorZB w dH_lex)
        let zMbu := pairT (pairT (pairT (s1 p) (s1 r * s1 s)) (pairT (s1 x) B)) (pairT (pairT (s1 p) (s1 x)) (s1 zD))
        let zF_p := pairT (pairT (pairT (s1 p) (s1 N)) (pairT (s1 r) (s1 zF))) (pairT A (s1 zDF))
        let zG_p := pairT (pairT (pairT (s1 p) (s1 N)) (pairT (s1 s) (s1 zG))) (pairT A (s1 zDG))
        let zG_c := pairT (pairT (s1 s) (s1 zA)) zG_p
        let fZB : ZB := flagStepPrimaryZB F dHF
        let gZB : ZB := compZB (flagStepPrimaryZB G dHG) (rowMatchBody A_tbl)
        let fLift : ZB :=
          let v := fZB.val (var 0) (fstT (var 1))
          ⟨v.pos, v.neg⟩
        let gLift : ZB :=
          let v := gZB.val (var 0) (sndT (var 1))
          ⟨v.pos, v.neg⟩
        let fgPair : ZB :=
          let v := fLift.val (var 0) (var 1) * gLift.val (var 0) (var 1)
          ⟨v.pos, v.neg⟩
        have hfLift_eq : ΔB1 ⊢[PRAAx] ZT.eq (zprod fLift (s1 r) (pairT zF_p zG_c)) (zprod fZB (s1 r) zF_p) := by
          refine zprod_ext _ _ ?_
          ipra_enter [_hi] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
          have hfst := fst_pair
            (Γ := lt (var 0) (Syn.subst (fun i => var i.succ) (s1 r)) :: List.map Fm.shift ΔB1)
            (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c)
          apply ZT.derive
          have hs : ∀ (part : PTm 2),
              inst2 (inst2 part (var 0) (fstT (var 1))) (var 0) (pairT (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c)) =
                inst2 part (var 0) (fstT (pairT (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c))) := by
            intro part
            change Syn.subst ![var 0, _] _ = _
            rw [subst_inst2]; simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          simp only [fLift, ZB.val, ZT.toZ]
          rw [hs fZB.pos, hs fZB.neg, natEq (congrInst2 fZB.pos (.eqRefl _) hfst), natEq (congrInst2 fZB.neg (.eqRefl _) hfst)]
        have hgLift_eq : ΔB1 ⊢[PRAAx] ZT.eq (zprod gLift (s1 r) (pairT zF_p zG_c)) (zprod gZB (s1 r) zG_c) := by
          refine zprod_ext _ _ ?_
          ipra_enter [_hi] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
          have hsnd := snd_pair
            (Γ := lt (var 0) (Syn.subst (fun i => var i.succ) (s1 r)) :: List.map Fm.shift ΔB1)
            (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c)
          apply ZT.derive
          have hs : ∀ (part : PTm 2),
              inst2 (inst2 part (var 0) (sndT (var 1))) (var 0) (pairT (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c)) =
                inst2 part (var 0) (sndT (pairT (Syn.subst (fun i => var i.succ) zF_p) (Syn.subst (fun i => var i.succ) zG_c))) := by
            intro part
            change Syn.subst ![var 0, _] _ = _
            rw [subst_inst2]; simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          simp only [gLift, ZB.val, ZT.toZ]
          rw [hs gZB.pos, hs gZB.neg, natEq (congrInst2 gZB.pos (.eqRefl _) hsnd), natEq (congrInst2 gZB.neg (.eqRefl _) hsnd)]
        let wψ : Fm PTm (n + 1) :=
          inst2 (maskedBlockUpperGLInd w lexDomMask) B (mbuData (s1 p) (s1 r * s1 s) (s1 x) (s1 s)) ≐ one
        have hbijB1 := hbij1.wk (ψ := wψ)
        have hrow_match : ΔB1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (s1 r)) ⟶
            lt (inst2 (rowMatchBody A_tbl) (var 0) (Syn.shift (pairT (s1 s) (s1 zA)))) (Syn.shift (s1 s)) ⋏
            ZT.eq (mbuFac.val (var 0 * Syn.shift (s1 s) + inst2 (rowMatchBody A_tbl) (var 0) (Syn.shift (pairT (s1 s) (s1 zA)))) (Syn.shift zMbu))
                  (fgPair.val (var 0) (Syn.shift (pairT zF_p zG_c))) ⋏
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (s1 s))) ⟶
              neg (var 0 ≐ inst2 (rowMatchBody A_tbl) (var 1) (Syn.shift (Syn.shift (pairT (s1 s) (s1 zA))))) ⟶
              ZT.eq (mbuFac.val (var 1 * Syn.shift (Syn.shift (s1 s)) + var 0) (Syn.shift (Syn.shift zMbu))) (ZT.ofNat one))) := by
          have hp2 := hp1.wk (ψ := wψ)
          have hF2 := hF1.wk (ψ := wψ)
          have hG2 := hG1.wk (ψ := wψ)
          have hs12 := hs1.wk (ψ := wψ)
          have hrows2 := hrows1.wk (ψ := wψ)
          have hcols2 := hcols1.wk (ψ := wψ)
          have hcompat2 := hcompat1.wk (ψ := wψ)
          have hspecF2 := hspecF1.wk (ψ := wψ)
          have hsumN2 := hsumN.wk (ψ := wψ)
          ipra_enter [hi] with [hp2, hF2, hG2, hs12, hrows2, hcols2, hcompat2, hspecF2, hsumN2, hpres, hA_lt, hLA_eq]
            using [subst_lt, subst_inst2, subst_pairT, ZT.subst_eq, ZB.subst_val]
          let s2 : PTm (n + 1) → PTm (n + 2) := Syn.subst (fun k => var k.succ)
          let i0 : PTm (n + 2) := var 0
          let Δi : List (Fm PTm (n + 2)) := lt i0 (s2 (s1 r)) :: List.map Fm.shift ΔB1
          have hzA_eq : s2 (s1 zA) = twoFlagData (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) (s2 (s1 zG)) := by
            simp only [zA, s1, s2, subst_twoFlagData]
          have hx_eq : s2 (s1 x) = pairT (s2 (s1 s)) (twoFlagData (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) (s2 (s1 zG))) := by
            simp only [x, zA, s1, s2, subst_pairT, subst_twoFlagData]
          have hrows2' := by simpa only [zA, subst_twoFlagData] using hrows2
          have hcols2' := by simpa only [zA, subst_twoFlagData] using hcols2
          have hsumN2' : Δi ⊢[PRAAx] compSum w (s2 (s1 r * s1 s)) (s2 (s1 x)) ≐ s2 (s1 N) := by
            simpa only [s1, s2, subst_compSum_local, PTm.subst_mul] using hsumN2
          have hri := unsplit_row_col_roundtrip A_tbl hrows2 hcols2 hi
          let j₀ := rowMatch A_tbl (s2 (s1 s)) i0 (s2 (s1 zA))
          have hjm_eq := inst2_rowMatchBody (Γ := Δi) A_tbl i0 (s2 (s1 s)) (s2 (s1 zA))
          have hj₀_lt := lt_congr hjm_eq.eqSymm (.eqRefl _) hri.andE₁
          have hinv := unsplit_row_col_interval_eq hp2 hF2 hG2 hs12 hrows2' hcols2' hi
          have hsp := Prf.allE i0 hspecF2
          simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
            subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
            PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
            subst_inst_shift_raw, subst_up_shift_raw] at hsp
          have hsi := hsp.impE hi
          have hvF_i := hsi.andE₁
          have hw_pos : Δi ⊢[PRAAx] le one (flagStepWidthVal F (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) i0) :=
            le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hvF_i.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
          have hidx_eq : Δi ⊢[PRAAx] i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA))) ≐
              i0 * s2 (s1 s) + j₀ := congrAdd (.eqRefl _) hjm_eq
          have hw_eq : Δi ⊢[PRAAx]
              inst2 w (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 (s1 x)) ≐
              flagStepWidthVal F (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) i0 :=
            (congrInst2 w hidx_eq (.eqRefl _)).eqTrans
              (by simpa only [hx_eq, hzA_eq, w, A_tbl, j₀] using hinv.andE₂.andE₁)
          have hcomp_eq : Δi ⊢[PRAAx]
              compSum w (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 (s1 x)) ≐
              rowSplitPre A_tbl i0 (s2 (s1 s)) (s2 (s1 zA)) :=
            (congrAp2 (sumF w) hidx_eq (.eqRefl _)).eqTrans
              (by simpa only [compSum, hx_eq, hzA_eq, w, A_tbl, j₀] using hinv.andE₁)
          have hrb := twoFlag_row_bounds_eq_flagStep hp2 hF2 hG2 hs12 hi
          have hrb' := by simpa only [A_tbl, zA, s1, s2, i0, subst_twoFlagData] using hrb
          have hrb_p : Δi ⊢[PRAAx]
              rowSplitLeft A_tbl i0 (s2 (s1 s)) (s2 (s1 s)) (s2 (s1 zA)) ≐
              flagStepWidthVal F (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) i0 := by
            simpa only [hzA_eq, A_tbl, s1, s2, i0] using hrb'.andE₂.andE₁
          have hrb_post : Δi ⊢[PRAAx]
              rowSplitPost A_tbl (s2 (s1 r)) i0 (s2 (s1 s)) (s2 (s1 zA)) ≐
              monus (s2 (s1 N)) (rowSplitPre A_tbl i0 (s2 (s1 s)) (s2 (s1 zA)) +
                rowSplitLeft A_tbl i0 (s2 (s1 s)) (s2 (s1 s)) (s2 (s1 zA))) := by
            simpa only [hzA_eq, A_tbl, s1, s2, i0] using hrb'.andE₂.andE₂.andE₁
          have hblk_eq : Δi ⊢[PRAAx]
              mbuDiagBlock w (s2 (s1 p)) (s2 (s1 r * s1 s)) (s2 (s1 x))
                (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 B) ≐
              diagBlock (s2 (s1 p)) (s2 (s1 N))
                (rowSplitPre A_tbl i0 (s2 (s1 s)) (s2 (s1 zA)))
                (flagStepWidthVal F (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zF)) i0)
                (rowSplitPost A_tbl (s2 (s1 r)) i0 (s2 (s1 s)) (s2 (s1 zA))) (s2 B) :=
            diagBlock_congr_all (.eqRefl _) hsumN2' hcomp_eq hw_eq
              ((monus_congr hsumN2' (congrAdd hcomp_eq hw_eq)).eqTrans
                ((monus_congr (.eqRefl _) (congrAdd (.eqRefl _) hrb_p.eqSymm)).eqTrans hrb_post.eqSymm))
              (.eqRefl _)
          have hfacL := zt_eq_trans (mbuDiagFactorZB_val (Γ := Δi) w (mbuPrimarySqFactorZB w dH_lex)
              (s2 (s1 p)) (s2 (s1 r * s1 s)) (s2 (s1 x)) (s2 B) (pairT (pairT (s2 (s1 p)) (s2 (s1 x))) (s2 (s1 zD))) _)
            (mbuPrimarySqFactorZB_val_pos w dH_lex (le_congr (.eqRefl one) hw_eq.eqSymm hw_pos))
          have hd_eq : Δi ⊢[PRAAx]
              inst2 dH_lex (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 (s1 zD)) ≐
              inst2 dHF i0 (s2 (s1 zDF)) := by
            have hd_unfold : inst2 dH_lex (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 (s1 zD)) =
                inst2 dHF (quo (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (fstT (pairT (s2 (s1 s)) (s2 (s1 zDF)))))
                  (sndT (pairT (s2 (s1 s)) (s2 (s1 zDF)))) := by
              change Syn.subst ![_, _] (inst2 dHF (quo (var 0) (fstT (var 1))) (sndT (var 1))) = _
              rw [subst_inst2]; simp only [zD, s1, s2, subst_quo_local, subst_fstT, subst_sndT, subst_pairT,
                Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hd_unfold]
            exact congrInst2 dHF
              ((quo_congr hidx_eq (fst_pair (Γ := Δi) (s2 (s1 s)) (s2 (s1 zDF)))).eqTrans (quo_add_mul_lt (a := i0) hri.andE₁).andE₁)
              (snd_pair (Γ := Δi) (s2 (s1 s)) (s2 (s1 zDF)))
          have hcompat_i := labelCompat_at (rowMatchBody A_tbl) (canonPair dHF) (canonPair dHG) hcompat2 hi
          rw [inst2_canonPair, inst2_canonPair] at hcompat_i
          have hcompat_p := pair_components hcompat_i
          have hLA_eq' : Δi ⊢[PRAAx]
              conjugate (s2 (s1 p)) (s2 (s1 N))
                (twoFlagBasisInv F G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 r)) (s2 (s1 s)) (s2 (s1 zF)) (s2 (s1 zG)))
                (twoFlagBasis F G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 r)) (s2 (s1 s)) (s2 (s1 zF)) (s2 (s1 zG))) (s2 A) ≐ s2 B := by
            simpa only [s1, s2, hP_eq, hL_eq, subst_twoFlagBasis, subst_twoFlagBasisInv] using hLA_eq
          have hpvF := primaryValue_flagDiagBlock_eq_twoFlag hp2 hF2 hG2 hs12 hvF_i hi hA_lt hpres.andE₁
          have hpvF' := by dsimp only at hpvF; rw [← hzA_eq] at hpvF; exact hpvF
          have hpvG := unsplit_primaryValue_flagDiagBlock_G_eq_twoFlag hp2 hF2 hG2 hs12 hrows2' hcols2' hvF_i hi hA_lt hpres.andE₁ hpres.andE₂
          have hpvG' := by dsimp only at hpvG; rw [← hzA_eq] at hpvG; exact hpvG
          have hpvF_B := zt_eq_trans
            (primaryValue_congr_all (.eqRefl _) hrb_p.eqSymm (.eqRefl _) (.eqRefl _)
              (diagBlock_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) hrb_p.eqSymm (.eqRefl _) hLA_eq'.eqSymm))
            hpvF'
          have hpvG_B := zt_eq_trans
            (primaryValue_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
              (diagBlock_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) hLA_eq'.eqSymm))
            (zt_eq_symm hpvG')
          have hfg_eq : Δi ⊢[PRAAx] ZT.eq (fgPair.val i0 (s2 (pairT zF_p zG_c)))
              (fZB.val i0 (s2 zF_p) * gZB.val i0 (s2 zG_c)) := ZT.derive (by
            have h1 := fst_pair (Γ := Δi) (s2 zF_p) (s2 zG_c)
            have h2 := snd_pair (Γ := Δi) (s2 zF_p) (s2 zG_c)
            have hs_f : ∀ (part : PTm 2),
                inst2 (inst2 part (var 0) (fstT (var 1))) i0 (pairT (s2 zF_p) (s2 zG_c)) =
                  inst2 part i0 (fstT (pairT (s2 zF_p) (s2 zG_c))) := by
              intro part; change Syn.subst ![i0, _] _ = _
              rw [subst_inst2]; simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
            have hs_g : ∀ (part : PTm 2),
                inst2 (inst2 part (var 0) (sndT (var 1))) i0 (pairT (s2 zF_p) (s2 zG_c)) =
                  inst2 part i0 (sndT (pairT (s2 zF_p) (s2 zG_c))) := by
              intro part; change Syn.subst ![i0, _] _ = _
              rw [subst_inst2]; simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
            change ZT.toZ _ (ZT.subst ![i0, s2 (pairT zF_p zG_c)] (fLift.val (var 0) (var 1) * gLift.val (var 0) (var 1))) = _
            rw [ZT.subst_mul, ZT.toZ_mul, ZT.toZ_mul]
            congr 1
            · simp only [ZT.subst, fLift, ZB.val, ZT.toZ, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, s2, subst_pairT]
              rw [hs_f fZB.pos, hs_f fZB.neg, natEq (congrInst2 fZB.pos (.eqRefl _) h1), natEq (congrInst2 fZB.neg (.eqRefl _) h1)]
            · simp only [ZT.subst, gLift, ZB.val, ZT.toZ, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, s2, subst_pairT]
              rw [hs_g gZB.pos, hs_g gZB.neg, natEq (congrInst2 gZB.pos (.eqRefl _) h2), natEq (congrInst2 gZB.neg (.eqRefl _) h2)])
          have hf_val := flagStepPrimaryZB_val (Γ := Δi) F dHF (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 r)) (s2 (s1 zF)) (s2 A) (s2 (s1 zDF)) i0
          have hg_val := zt_eq_trans (compZB_val (Γ := Δi) (flagStepPrimaryZB G dHG) (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA))) (s2 zG_p))
            (by
              have hv := flagStepPrimaryZB_val (Γ := Δi) G dHG (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 s)) (s2 (s1 zG)) (s2 A) (s2 (s1 zDG))
                (inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA))))
              simpa only [zG_p, s2, subst_pairT, LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.flagPrimaryProdData] using hv)
          have hmatch_val : Δi ⊢[PRAAx] ZT.eq (mbuFac.val (i0 * s2 (s1 s) + inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 zMbu))
              (fgPair.val i0 (s2 (pairT zF_p zG_c))) := ZT.derive (by
            have hp_eq := primaryValue_congr_all (.eqRefl (s2 (s1 p))) hw_eq (fst_congr hd_eq) (snd_congr hd_eq) hblk_eq
            have hGw_eq : Δi ⊢[PRAAx]
                flagStepWidthVal G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zG)) (inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) ≐
                flagStepWidthVal G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 zG)) j₀ := by
              ipra_rw [hjm_eq] using [subst_flagStepWidthVal]
            have hGb_eq : Δi ⊢[PRAAx]
                flagDiagBlock G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 s)) (s2 (s1 zG)) (inst2 (rowMatchBody A_tbl) i0 (pairT (s2 (s1 s)) (s2 (s1 zA)))) (s2 A) ≐
                flagDiagBlock G (s2 (s1 p)) (s2 (s1 N)) (s2 (s1 s)) (s2 (s1 zG)) j₀ (s2 A) := by
              ipra_rw [hjm_eq] using [subst_flagDiagBlock]
            have hG_to_F := primaryValue_congr_all (.eqRefl (s2 (s1 p))) hGw_eq hcompat_p.andE₁.eqSymm hcompat_p.andE₂.eqSymm hGb_eq
            have hfg_eq' := by simpa only [s2, subst_pairT] using hfg_eq
            have hf_val' := by
              simpa only [fZB, zF_p, s2, subst_pairT, LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.flagPrimaryProdData] using hf_val
            simp only [mbuFac, zMbu, s2, subst_pairT]
            rw [ZT.toZ_eq hfacL, ZT.toZ_sq, ZT.toZ_eq hp_eq, ZT.toZ_eq hfg_eq', ZT.toZ_mul]
            simp only [fZB, gZB, zF_p, zG_c, s2, subst_pairT]
            rw [ZT.toZ_eq hf_val', ZT.toZ_eq hg_val, ZT.toZ_eq hG_to_F,
              ZT.toZ_eq (zt_eq_symm hpvF_B), ZT.toZ_eq (zt_eq_symm hpvG_B)]
            ring)
          refine .andI hj₀_lt (.andI (by simpa only [s2, subst_pairT] using hmatch_val) ?_)
          ipra_enter [hj, hne] with [hri, hjm_eq] using [subst_lt, subst_inst2, subst_pairT, ZT.subst_eq, ZB.subst_val]
          let j₀' : PTm (n + 3) :=
            rowMatch A_tbl (Syn.subst (fun i => var i.succ) (s2 (s1 s))) (var 1) (Syn.subst (fun i => var i.succ) (s2 (s1 zA)))
          have hne' := Prf.impI (φ := (var 0 : PTm (n + 3)) ≐ j₀')
            (Prf.hyp1.impE ((Prf.hyp0 : ((var 0 : PTm (n + 3)) ≐ j₀') :: _ ⊢[PRAAx] _).eqTrans
              (hjm_eq.wk (ψ := (var 0 : PTm (n + 3)) ≐ j₀')).eqSymm))
          have hoth0 := Prf.allE (var 0) hri.andE₂.andE₂.andE₂.andE₂
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
            subst_rowMatch, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            subst_inst_shift_raw, subst_up_shift_raw] at hoth0
          have hoth := (hoth0.impE hj).impE hne'
          have hq := quo_add_mul_lt (a := Syn.shift i0) hj
          have hwz := (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl _ _ _).eqTrans
            ((cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _)).eqTrans hoth)
          simp only [mbuFac, zMbu, subst_pairT]
          exact zt_eq_trans (mbuDiagFactorZB_val w (mbuPrimarySqFactorZB w dH_lex) _ _ _ _ _ _)
            (mbuPrimarySqFactorZB_val_zero w dH_lex (by simpa only [w, x, zA, s1, s2, i0, shift_eq_subst, subst_pairT, subst_twoFlagData, Syn.subst_var, var_succ_zero] using hwz))
        have hrow_collapse1 := zprod_row_collapse (Γ := ΔB1) mbuFac fgPair (rowMatchBody A_tbl)
          (r := s1 r) (s := s1 s) (xf := zMbu) (zS := pairT (s1 s) (s1 zA)) (yg := pairT zF_p zG_c) hrow_match
        have hreidx_G := zprod_reindex_bij (flagStepPrimaryZB G dHG) (rowMatchBody A_tbl) (colMatchBody A_tbl) (xf := zG_p)
          (by have h := hbijB1.andE₂.andE₁; ipra_rw [hbijB1.andE₁] at h using [subst_boundedInto]; exact h)
          (by have h := hbijB1.andE₂.andE₂.andE₁; ipra_rw [hbijB1.andE₁] at h using [subst_boundedInto]; exact h)
          (by have h := hbijB1.andE₂.andE₂.andE₂.andE₁; ipra_rw [hbijB1.andE₁] at h using [subst_boundedLeftInv]; exact h)
          (by have h := hbijB1.andE₂.andE₂.andE₂.andE₂.andE₁; ipra_rw [hbijB1.andE₁] at h using [subst_boundedLeftInv]; exact h)
        have hg_bound : ΔB1 ⊢[PRAAx] ZT.eq (zprod gZB (s1 r) zG_c) (zprod gZB (s1 s) zG_c) := by
          ipra_rw [hbijB1.andE₁] using [ZT.subst_eq, subst_zprod]
          exact zt_eq_refl
        have hrow_collapse : ΔB1 ⊢[PRAAx] ZT.eq (zprod mbuFac (s1 r * s1 s) zMbu)
            (flagPrimaryProd F dHF (s1 p) (s1 N) (s1 r) (s1 zF) A (s1 zDF) *
             flagPrimaryProd G dHG (s1 p) (s1 N) (s1 s) (s1 zG) A (s1 zDG)) := ZT.derive (by
          rw [ZT.toZ_eq hrow_collapse1, ZT.toZ_eq (zprod_mul_distrib fLift gLift (s1 r) (pairT zF_p zG_c)),
            ZT.toZ_mul, ZT.toZ_eq hfLift_eq, ZT.toZ_eq hgLift_eq, ZT.toZ_eq hg_bound, ZT.toZ_eq hreidx_G,
            ZT.toZ_mul]
          rfl)
        apply ZT.derive
        have hcfv' := by
          simpa only [s1, LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.twoFlagPrimaryPairData, subst_pairT] using hcfv
        have hpv' := by
          simpa only [s1, LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.twoFlagPrimaryPairData, subst_pairT] using hpv
        rw [ZT.toZ_eq hsc1.wk, ZT.toZ_eq hsc2.wk, ZT.toZ_mul, ZT.toZ_mul,
          ZT.toZ_ofNat, natEq hB1]
        simp only [s1, LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing.twoFlagPrimaryPairData]
        rw [ZT.toZ_eq hcfv', ZT.toZ_eq hpv', ZT.toZ_eq hprod_mbu]
        exact congrArg (fun z => _ * z) (ZT.toZ_eq (zt_eq_symm hrow_collapse))
    have hmain := maskedBlockUpper_primary_sq_sum_cleared w lexDomMask dH_lex mult_lex hp1
      (lexDomMask_isBool (r * s) s) hspec_lex
    have hcomp_tot : Δ1 ⊢[PRAAx] compSum w (r * s) x ≐
        LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows A_tbl r s zA :=
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.compSum_lexCellWidth_row A_tbl r zA hs1
    have hcard_eq : Δ1 ⊢[PRAAx]
        rank (maskedBlockUpperGLInd w lexDomMask) (size p (compSum w (r * s) x) (compSum w (r * s) x))
          (mbuData p (r * s) x s) ≐
        rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) :=
      (congrAp2 _ (by ipra_rw [hcomp_tot] using [subst_size]) (.eqRefl _)).eqTrans
        ((maskedBlockUpper_twoFlag_card A_tbl zA hp1 hs1).eqTrans
          (twoFlag_joint_stabilizer_card hp1 hF1 hG1).eqSymm)
    have hcf_collapse : Δ1 ⊢[PRAAx]
        ap2 (prodF (clearFactor w)) (r * s) (pairT p x) ≐
        ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF)) := by
      refine prod_row_collapse (clearFactor w) (clearFactor (flagStepWidth F)) (rowMatchBody A_tbl)
        (r := r) (s := s) (xf := pairT p x) (zS := pairT s zA) (yg := pairT p (flagData p N zF)) ?_
      ipra_enter [hi] with [hp1, hF1, hG1, hrows1, hcols1, hspecF1]
        using [subst_lt, subst_inst2, subst_pairT]
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
      let i0 : PTm (n + 1) := var 0
      let Δi := lt i0 (s1 r) :: List.map Fm.shift Δ1
      have hri := unsplit_row_col_roundtrip A_tbl hrows1 hcols1 hi
      have hjm_eq := inst2_rowMatchBody (Γ := Δi) A_tbl i0 (s1 s) (s1 zA)
      have hj₀_lt := lt_congr hjm_eq.eqSymm (.eqRefl _) hri.andE₁
      have hrow_w := twoFlag_rowSum_eq_flagStepWidth hp1 hF1 hG1 hi
      have hzA_eq : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by simp only [zA, s1, subst_twoFlagData]
      rw [← hzA_eq] at hrow_w
      have hsp := Prf.allE i0 hspecF1
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, subst_up_shift_raw] at hsp
      have hsi := hsp.impE hi
      have hw_pos : Δi ⊢[PRAAx] le one (flagStepWidthVal F (s1 p) (s1 N) (s1 zF) i0) :=
        le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
      have hq0 := quo_add_mul_lt (a := i0) hri.andE₁
      have hx_eq : s1 x = pairT (s1 s) (s1 zA) := by simp only [x, s1, subst_pairT]
      have hcw0 := LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at (Γ := Δi) A_tbl
        (i0 * s1 s + rowMatch A_tbl (s1 s) i0 (s1 zA)) (s1 s) (s1 zA)
      rw [← hx_eq] at hcw0
      have hw0 : Δi ⊢[PRAAx] inst2 w (i0 * s1 s + inst2 (rowMatchBody A_tbl) i0 (pairT (s1 s) (s1 zA))) (s1 x) ≐
          flagStepWidthVal F (s1 p) (s1 N) (s1 zF) i0 :=
        (congrInst2 w (congrAdd (.eqRefl _) hjm_eq) (.eqRefl _)).eqTrans
          (hcw0.eqTrans
            ((cellVal_congr A_tbl hq0.andE₁ hq0.andE₂ (.eqRefl _)).eqTrans (hri.andE₂.andE₂.andE₁.eqTrans hrow_w)))
      have hcfL := clearFactor_at_pos w (p := s1 p) (le_congr (.eqRefl one) hw0.eqSymm hw_pos)
      have hcfR := clearFactor_at_pos (flagStepWidth F) (p := s1 p) hw_pos
      refine .andI hj₀_lt (.andI (hcfL.eqTrans ((monus_congr (congrAp2 powF hw0 (.eqRefl (s1 p))) (.eqRefl one)).eqTrans hcfR.eqSymm)) ?_)
      ipra_enter [hj, hne] with [hri, hjm_eq] using [subst_lt, subst_inst2, subst_pairT]
      let j₀' : PTm (n + 2) :=
        rowMatch A_tbl (Syn.subst (fun i => var i.succ) (s1 s)) (var 1) (Syn.subst (fun i => var i.succ) (s1 zA))
      have hne' := Prf.impI (φ := (var 0 : PTm (n + 2)) ≐ j₀')
        (Prf.hyp1.impE ((Prf.hyp0 : ((var 0 : PTm (n + 2)) ≐ j₀') :: _ ⊢[PRAAx] _).eqTrans
          (hjm_eq.wk (ψ := (var 0 : PTm (n + 2)) ≐ j₀')).eqSymm))
      have hoth0 := Prf.allE (var 0) hri.andE₂.andE₂.andE₂.andE₂
      simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
        subst_rowMatch, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, subst_up_shift_raw] at hoth0
      have hoth := (hoth0.impE hj).impE hne'
      have hq := quo_add_mul_lt (a := Syn.shift i0) hj
      have hwz := (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl _ _ _).eqTrans
        ((cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _)).eqTrans hoth)
      exact clearFactor_at_zero w (p := Syn.shift (s1 p))
        (by simpa only [w, x, zA, s1, i0, shift_eq_subst, subst_pairT, subst_twoFlagData, Syn.subst_var, var_succ_zero] using hwz)
    have hmf_collapse : Δ1 ⊢[PRAAx]
        ap2 (prodF (multFactor w mult_lex)) (r * s) (pairT x zMlt) ≐
        ap2 (prodF multF) r zMF := by
      refine prod_row_collapse (multFactor w mult_lex) multF (rowMatchBody A_tbl)
        (r := r) (s := s) (xf := pairT x zMlt) (zS := pairT s zA) (yg := zMF) ?_
      ipra_enter [hi] with [hp1, hF1, hG1, hrows1, hcols1, hspecF1]
        using [subst_lt, subst_inst2, subst_pairT]
      let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
      let i0 : PTm (n + 1) := var 0
      let Δi := lt i0 (s1 r) :: List.map Fm.shift Δ1
      have hri := unsplit_row_col_roundtrip A_tbl hrows1 hcols1 hi
      have hjm_eq := inst2_rowMatchBody (Γ := Δi) A_tbl i0 (s1 s) (s1 zA)
      have hj₀_lt := lt_congr hjm_eq.eqSymm (.eqRefl _) hri.andE₁
      have hrow_w := twoFlag_rowSum_eq_flagStepWidth hp1 hF1 hG1 hi
      have hzA_eq : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by simp only [zA, s1, subst_twoFlagData]
      rw [← hzA_eq] at hrow_w
      have hsp := Prf.allE i0 hspecF1
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, subst_up_shift_raw] at hsp
      have hsi := hsp.impE hi
      have hw_pos : Δi ⊢[PRAAx] le one (flagStepWidthVal F (s1 p) (s1 N) (s1 zF) i0) :=
        le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
      have hq0 := quo_add_mul_lt (a := i0) hri.andE₁
      have hx_eq : s1 x = pairT (s1 s) (s1 zA) := by simp only [x, s1, subst_pairT]
      have hcw0 := LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at (Γ := Δi) A_tbl
        (i0 * s1 s + rowMatch A_tbl (s1 s) i0 (s1 zA)) (s1 s) (s1 zA)
      rw [← hx_eq] at hcw0
      have hw0 : Δi ⊢[PRAAx] inst2 w (i0 * s1 s + inst2 (rowMatchBody A_tbl) i0 (pairT (s1 s) (s1 zA))) (s1 x) ≐
          flagStepWidthVal F (s1 p) (s1 N) (s1 zF) i0 :=
        (congrInst2 w (congrAdd (.eqRefl _) hjm_eq) (.eqRefl _)).eqTrans
          (hcw0.eqTrans
            ((cellVal_congr A_tbl hq0.andE₁ hq0.andE₂ (.eqRefl _)).eqTrans (hri.andE₂.andE₂.andE₁.eqTrans hrow_w)))
      have hmfL := multFactor_at_pos w mult_lex (zMlt := s1 zMlt) (le_congr (.eqRefl one) hw0.eqSymm hw_pos)
      have hml_eq : Δi ⊢[PRAAx] inst2 mult_lex (i0 * s1 s + inst2 (rowMatchBody A_tbl) i0 (pairT (s1 s) (s1 zA))) (s1 zMlt) ≐
          inst2 multF i0 (s1 zMF) := by
        change Δi ⊢[PRAAx] Syn.subst ![_, s1 zMlt] mult_lex ≐ _
        simp only [mult_lex, zMlt, s1, subst_inst2, subst_quo_local, subst_fstT, subst_sndT, subst_pairT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrInst2 multF
          ((quo_congr (congrAdd (.eqRefl _) hjm_eq) (fst_pair (Γ := Δi) (s1 s) (s1 zMF))).eqTrans hq0.andE₁)
          (snd_pair (Γ := Δi) (s1 s) (s1 zMF))
      refine .andI hj₀_lt (.andI (hmfL.eqTrans hml_eq) ?_)
      ipra_enter [hj, hne] with [hri, hjm_eq] using [subst_lt, subst_inst2, subst_pairT]
      let j₀' : PTm (n + 2) :=
        rowMatch A_tbl (Syn.subst (fun i => var i.succ) (s1 s)) (var 1) (Syn.subst (fun i => var i.succ) (s1 zA))
      have hne' := Prf.impI (φ := (var 0 : PTm (n + 2)) ≐ j₀')
        (Prf.hyp1.impE ((Prf.hyp0 : ((var 0 : PTm (n + 2)) ≐ j₀') :: _ ⊢[PRAAx] _).eqTrans
          (hjm_eq.wk (ψ := (var 0 : PTm (n + 2)) ≐ j₀')).eqSymm))
      have hoth0 := Prf.allE (var 0) hri.andE₂.andE₂.andE₂.andE₂
      simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
        subst_rowMatch, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift_raw, subst_up_shift_raw] at hoth0
      have hoth := (hoth0.impE hj).impE hne'
      have hq := quo_add_mul_lt (a := Syn.shift i0) hj
      have hwz := (LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer.lexCellWidth_at A_tbl _ _ _).eqTrans
        ((cellVal_congr A_tbl hq.andE₁ hq.andE₂ (.eqRefl _)).eqTrans hoth)
      exact multFactor_at_zero w mult_lex (zMlt := Syn.shift (s1 zMlt))
        (by simpa only [w, x, zA, s1, i0, shift_eq_subst, subst_pairT, subst_twoFlagData, Syn.subst_var, var_succ_zero] using hwz)
    apply ZT.derive
    have hcf_zt : Δ1 ⊢[PRAAx]
        ZT.eq (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))))
          (ZT.ofNat (ap2 (prodF (clearFactor w)) (r * s) (pairT p x))) :=
      ZT.derive (by simp only [ZT.ofNat, ZT.toZ, natEq hcf_collapse])
    rw [ZT.toZ_mul, ZT.toZ_eq htr, ZT.toZ_eq hpt_eq, ZT.toZ_eq hcf_zt,
      ← ZT.toZ_mul, ZT.toZ_eq hmain, ZT.toZ_ofNat, ZT.toZ_ofNat,
      Q.mk_mul, map_mul, natEq hmf_collapse, natEq hcard_eq, ← map_mul, ← Q.mk_mul]

/-! ## Section 4 — Full concrete dichotomy & squarefree self-pairing collapse (2 theorems) -/

/-- 13. **Full concrete two-flag primary-pairing dichotomy on `Stab(F) ∩ Stab(G)`**:
either the pairing sum vanishes identically, or the intersection table is unsplit and
label-compatible and the cleared pairing equals `(∏_{i<r} multF i) · |Stab(F) ∩ Stab(G)|`. -/
theorem twoFlag_primary_pairing_dichotomy {F G dHF dHG multF : PTm 2}
    {p N r s zF zG zDF zDG zMF : PTm n}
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
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let S := (indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
      (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
    Γ ⊢[PRAAx]
      ZT.eq S (ZT.ofNat zero) ⋎
      (unsplitRows A_tbl r s zA ⋏
       unsplitCols A_tbl r s zA ⋏
       labelCompat (rowMatchBody A_tbl) (canonPair dHF) (canonPair dHG) r (pairT s zA) zDF zDG ⋏
       ZT.eq
         (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))) * S)
         (ZT.ofNat (ap2 (prodF multF) r zMF *
           rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG)))) := by
  intro A_tbl zA S
  have hrow_pos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (rowSum A_tbl (Syn.shift s) (var 0) (Syn.shift zA))) := by
    ipra_enter [hi] with [hp, hF, hG, hspecF] using [subst_lt, subst_le, subst_rowSum]
    have hsp := Prf.allE (var 0) hspecF
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_inst_up_shift] at hsp
    have hsi := hsp.impE hi
    have hw1 : _ ⊢[PRAAx] le one (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0)) :=
      le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁)
    let Δi := lt (var 0) (Syn.subst (fun k => var k.succ) r) :: List.map Fm.shift Γ
    have hr_eq : Δi ⊢[PRAAx] rowSum A_tbl (Syn.shift s) (var 0) (Syn.shift zA) ≐
        flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) := by
      simpa only [A_tbl, zA, flagStepWidthVal, subst_twoFlagData, shift_eq_subst] using twoFlag_rowSum_eq_flagStepWidth hp hF hG hi
    exact le_congr (.eqRefl one) hr_eq.eqSymm hw1
  have hcol_pos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (colSum A_tbl (Syn.shift r) (var 0) (Syn.shift zA))) := by
    ipra_enter [hj] with [hp, hF, hG, hposG] using [subst_lt, subst_le, subst_colSum]
    have hgj := Prf.allE (var 0) hposG
    simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hgj
    let Δj := lt (var 0) (Syn.subst (fun k => var k.succ) s) :: List.map Fm.shift Γ
    have hc_eq : Δj ⊢[PRAAx] colSum A_tbl (Syn.shift r) (var 0) (Syn.shift zA) ≐
        flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0) := by
      simpa only [A_tbl, zA, flagStepWidthVal, subst_twoFlagData, shift_eq_subst] using twoFlag_colSum_eq_flagStepWidth hp hF hG hj
    exact le_congr (.eqRefl one) hc_eq.eqSymm (hgj.impE hj)
  let roffB : PTm 2 := vecOffDiag A_tbl (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
  refine .orE (ex_cases roffB r (pairT s zA)) ?_ ?_
  · let Δ1 := (exB roffB r (pairT s zA) ≐ zero) :: Γ
    have hrows : Δ1 ⊢[PRAAx] unsplitRows A_tbl r s zA := by
      have hrow_pos1 := hrow_pos.wk (ψ := exB roffB r (pairT s zA) ≐ zero)
      have hro0 : Δ1 ⊢[PRAAx] exB roffB r (pairT s zA) ≐ zero := Prf.hyp0
      unfold unsplitRows
      ipra_enter [hi] with [hrow_pos1, hro0] using [subst_lt, subst_le, subst_rowSum, subst_rowOffDiag]
      let Δ1i := lt (var 0) (Syn.subst (fun k => var k.succ) r) :: List.map Fm.shift Δ1
      have hpos := Prf.allE (var 0) hrow_pos1
      have hz := ex_none roffB hro0 hi
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_rowSum, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hpos
      have hz' : Δ1i ⊢[PRAAx] rowOffDiag A_tbl (Syn.shift s) (var 0) (Syn.shift zA) ≐ zero := by
        change Δ1i ⊢[PRAAx] Syn.subst ![var 0, pairT (Syn.shift s) (Syn.shift zA)]
          (rowOffDiag A_tbl (fstT (var 1)) (var 0) (sndT (var 1))) ≐ zero at hz
        simp only [subst_rowOffDiag, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hz
        ipra_rw [fst_pair (Γ := Δ1i) (Syn.shift s) (Syn.shift zA),
          snd_pair (Γ := Δ1i) (Syn.shift s) (Syn.shift zA)] at hz using [subst_rowOffDiag]
        exact hz
      exact .andI (hpos.impE hi) hz'
    let coffB : PTm 2 := colOffDiag A_tbl (fstT (var 1)) (var 0) (sndT (var 1))
    refine .orE (ex_cases coffB s (pairT r zA)) ?_ ?_
    · let Δ2 := (exB coffB s (pairT r zA) ≐ zero) :: Δ1
      have hcols : Δ2 ⊢[PRAAx] unsplitCols A_tbl r s zA := by
        have hcol_pos1 := (hcol_pos.wk (ψ := exB roffB r (pairT s zA) ≐ zero)).wk (ψ := exB coffB s (pairT r zA) ≐ zero)
        have hco0 : Δ2 ⊢[PRAAx] exB coffB s (pairT r zA) ≐ zero := Prf.hyp0
        unfold unsplitCols
        ipra_enter [hj] with [hcol_pos1, hco0] using [subst_lt, subst_le, subst_colSum, subst_colOffDiag]
        let Δ2j := lt (var 0) (Syn.subst (fun k => var k.succ) s) :: List.map Fm.shift Δ2
        have hpos := Prf.allE (var 0) hcol_pos1
        have hz := ex_none coffB hco0 hj
        simp only [Fm.subst_imp, subst_lt, subst_le, subst_colSum, subst_one_local,
          Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hpos
        have hz' : Δ2j ⊢[PRAAx] colOffDiag A_tbl (Syn.shift r) (var 0) (Syn.shift zA) ≐ zero := by
          simp only [coffB, inst2, subst_colOffDiag, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
          ipra_rw [fst_pair (Γ := Δ2j) (Syn.shift r) (Syn.shift zA),
            snd_pair (Γ := Δ2j) (Syn.shift r) (Syn.shift zA)] at hz using [subst_colOffDiag]
          exact hz
        exact .andI (hpos.impE hj) hz'
      let misB : PTm 2 :=
        monus one (eqb (inst2 (canonPair dHF) (var 0) (fstT (sndT (var 1))))
          (inst2 (canonPair dHG) (rowMatch A_tbl (fstT (fstT (var 1))) (var 0) (sndT (fstT (var 1)))) (sndT (sndT (var 1)))))
      refine .orE (ex_cases misB r (pairT (pairT s zA) (pairT zDF zDG))) ?_ ?_
      · let Δ3 := (exB misB r (pairT (pairT s zA) (pairT zDF zDG)) ≐ zero) :: Δ2
        have hcompat : Δ3 ⊢[PRAAx] labelCompat (rowMatchBody A_tbl) (canonPair dHF) (canonPair dHG) r (pairT s zA) zDF zDG := by
          have hmo0 : Δ3 ⊢[PRAAx] exB misB r (pairT (pairT s zA) (pairT zDF zDG)) ≐ zero := Prf.hyp0
          unfold labelCompat
          ipra_enter [hi] with [hmo0] using [subst_lt, subst_canonPair, subst_inst2, subst_pairT]
          let Δ3i := lt (var 0) (Syn.subst (fun k => var k.succ) r) :: List.map Fm.shift Δ3
          have hz := ex_none misB hmo0 hi
          have heq : Δ3i ⊢[PRAAx] inst2 (canonPair dHF) (var 0) (Syn.shift zDF) ≐
              inst2 (canonPair dHG) (rowMatch A_tbl (Syn.shift s) (var 0) (Syn.shift zA)) (Syn.shift zDG) := by
            let lhs := inst2 (canonPair dHF) (var 0) (Syn.shift zDF)
            let rhs := inst2 (canonPair dHG) (rowMatch A_tbl (Syn.shift s) (var 0) (Syn.shift zA)) (Syn.shift zDG)
            refine .orE (eq_or_ne lhs rhs) Prf.hyp0 ?_
            have hz1 := eqb_of_ne (Γ := neg (lhs ≐ rhs) :: Δ3i) (a := lhs) (b := rhs) Prf.hyp0
            exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (by
              have h0 := hz.wk (ψ := neg (lhs ≐ rhs))
              let p1 := pairT (Syn.shift s) (Syn.shift zA)
              let p2 := pairT (Syn.shift zDF) (Syn.shift zDG)
              change neg (lhs ≐ rhs) :: Δ3i ⊢[PRAAx] Syn.subst ![var 0, pairT p1 p2] misB ≐ zero at h0
              simp only [misB, PTm.subst_monus, subst_one_local, subst_eqb, subst_inst2,
                subst_rowMatch, subst_fstT, subst_sndT, Syn.subst_var,
                Matrix.cons_val_zero, Matrix.cons_val_one] at h0
              have hfst1 := fst_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) p1 p2
              have hsnd1 := snd_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) p1 p2
              ipra_rw [hfst1, hsnd1] at h0 using [PTm.subst_monus, subst_eqb, subst_inst2, subst_rowMatch, subst_fstT, subst_sndT]
              have hfs := fst_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) (Syn.shift s) (Syn.shift zA)
              have hsz := snd_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) (Syn.shift s) (Syn.shift zA)
              have hfd := fst_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) (Syn.shift zDF) (Syn.shift zDG)
              have hsg := snd_pair (Γ := neg (lhs ≐ rhs) :: Δ3i) (Syn.shift zDF) (Syn.shift zDG)
              ipra_rw [hfs, hsz, hfd, hsg] at h0 using [PTm.subst_monus, subst_eqb, subst_inst2, subst_rowMatch]
              exact (monus_eq_of_right_zero (.eqRefl zero)).eqSymm.eqTrans ((monus_congr (.eqRefl one) hz1.eqSymm).eqTrans h0)))
          exact heq.eqTrans (congrInst2 (canonPair dHG) (inst2_rowMatchBody A_tbl _ _ _).eqSymm (.eqRefl _))
        have heval := twoFlag_primary_pairing_unsplit_matched_cleared
          hp.wk.wk.wk hF.wk.wk.wk hG.wk.wk.wk hrows.wk.wk hcols.wk hcompat hspecF.wk.wk.wk
        exact .orI₂ (.andI hrows.wk.wk (.andI hcols.wk (.andI hcompat heval)))
      · let zM := pairT (pairT s zA) (pairT zDF zDG)
        let Δ3' := (exB misB r zM ≐ one) :: Δ2
        have hw := ex_elim (Γ := Δ3') misB (N := r) (x := zM) Prf.hyp0
        let i0 := wit misB r zM
        have hi0 : Δ3' ⊢[PRAAx] lt i0 r := hw.andE₁
        have hj0 : Δ3' ⊢[PRAAx] lt (rowMatch A_tbl s i0 zA) s :=
          (unsplit_row_col_roundtrip A_tbl hrows.wk.wk hcols.wk hi0).andE₁
        have hvF0 : Δ3' ⊢[PRAAx] valid p (fstT (inst2 dHF i0 zDF)) (sndT (inst2 dHF i0 zDF)) := by
          have hsf3 : Δ3' ⊢[PRAAx] _ := ((hspecF.wk (ψ := exB roffB r (pairT s zA) ≐ zero)).wk
            (ψ := exB coffB s (pairT r zA) ≐ zero)).wk (ψ := exB misB r zM ≐ one)
          have hsp := Prf.allE i0 hsf3
          simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
            subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
            PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
            Syn.subst_inst_shift] at hsp
          exact (hsp.impE hi0).andE₁
        have hvG0 : Δ3' ⊢[PRAAx] valid p (fstT (inst2 dHG (rowMatch A_tbl s i0 zA) zDG))
            (sndT (inst2 dHG (rowMatch A_tbl s i0 zA) zDG)) := by
          have hvG3 : Δ3' ⊢[PRAAx] _ := ((hvG_all.wk (ψ := exB roffB r (pairT s zA) ≐ zero)).wk
            (ψ := exB coffB s (pairT r zA) ≐ zero)).wk (ψ := exB misB r zM ≐ one)
          have hq := Prf.allE (rowMatch A_tbl s i0 zA) hvG3
          simp only [Fm.subst_imp, subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
          exact hq.impE hj0
        let misP := fstT (inst2 dHF i0 zDF) ≐ fstT (inst2 dHG (rowMatch A_tbl s i0 zA) zDG) ⋏
          sndT (inst2 dHF i0 zDF) ≐ sndT (inst2 dHG (rowMatch A_tbl s i0 zA) zDG)
        have hne0 : Δ3' ⊢[PRAAx] neg misP := by
          refine .impI (hw.andE₂.wk.impE ?_)
          let Δm := misP :: Δ3'
          have hcp : Δm ⊢[PRAAx] inst2 (canonPair dHF) i0 zDF ≐
              inst2 (canonPair dHG) (rowMatch A_tbl s i0 zA) zDG := by
            rw [inst2_canonPair, inst2_canonPair]
            exact congrPairT (Prf.hyp0 : Δm ⊢[PRAAx] misP).andE₁ (Prf.hyp0 : Δm ⊢[PRAAx] misP).andE₂
          have heq1 := eqb_of_eq hcp
          change Δm ⊢[PRAAx] Syn.subst ![i0, pairT (pairT s zA) (pairT zDF zDG)] misB ≐ zero
          simp only [misB, PTm.subst_monus, subst_one_local, subst_eqb, subst_inst2,
            subst_rowMatch, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hfst1 := fst_pair (Γ := Δm) (pairT s zA) (pairT zDF zDG)
          have hsnd1 := snd_pair (Γ := Δm) (pairT s zA) (pairT zDF zDG)
          ipra_rw [hfst1, hsnd1] using [PTm.subst_monus, subst_eqb, subst_inst2, subst_rowMatch, subst_fstT, subst_sndT]
          have hfs := fst_pair (Γ := Δm) s zA
          have hsz := snd_pair (Γ := Δm) s zA
          have hfd := fst_pair (Γ := Δm) zDF zDG
          have hsg := snd_pair (Γ := Δm) zDF zDG
          ipra_rw [hfs, hsz, hfd, hsg] using [PTm.subst_monus, subst_eqb, subst_inst2, subst_rowMatch]
          exact (monus_congr (.eqRefl one) heq1).eqTrans (monus_self one)
        exact .orI₁ (twoFlag_primary_pairing_unsplit_mismatch_zero
          hp.wk.wk.wk hF.wk.wk.wk hG.wk.wk.wk hrows.wk.wk hcols.wk hi0 hvF0 hvG0 hne0)
    · let Δ2' := (exB coffB s (pairT r zA) ≐ one) :: Δ1
      have hw := ex_elim (Γ := Δ2') coffB (N := s) (x := pairT r zA) Prf.hyp0
      let j0 := wit coffB s (pairT r zA)
      have hj0 : Δ2' ⊢[PRAAx] lt j0 s := hw.andE₁
      have hvG0 : Δ2' ⊢[PRAAx] valid p (fstT (inst2 dHG j0 zDG)) (sndT (inst2 dHG j0 zDG)) := by
        have hvG2 : Δ2' ⊢[PRAAx] _ := (hvG_all.wk (ψ := exB roffB r (pairT s zA) ≐ zero)).wk
          (ψ := exB coffB s (pairT r zA) ≐ one)
        have hq := Prf.allE j0 hvG2
        simp only [Fm.subst_imp, subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
        exact hq.impE hj0
      have hne0 : Δ2' ⊢[PRAAx] neg (colOffDiag A_tbl r j0 zA ≐ zero) := by
        have h2 := hw.andE₂
        simp only [coffB, inst2, subst_colOffDiag, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
        ipra_rw [fst_pair (Γ := Δ2') r zA, snd_pair (Γ := Δ2') r zA] at h2 using [subst_colOffDiag]
        exact h2
      exact .orI₁ (twoFlag_primary_pairing_split_col_offDiag_zero
        hp.wk.wk hF.wk.wk hG.wk.wk hj0 hvG0 hne0)
  · let Δ1' := (exB roffB r (pairT s zA) ≐ one) :: Γ
    have hw := ex_elim (Γ := Δ1') roffB (N := r) (x := pairT s zA) Prf.hyp0
    let i0 := wit roffB r (pairT s zA)
    have hi0 : Δ1' ⊢[PRAAx] lt i0 r := hw.andE₁
    have hvF0 : Δ1' ⊢[PRAAx] valid p (fstT (inst2 dHF i0 zDF)) (sndT (inst2 dHF i0 zDF)) := by
      have hsp := Prf.allE i0 (hspecF.wk (ψ := exB roffB r (pairT s zA) ≐ one))
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] at hsp
      exact (hsp.impE hi0).andE₁
    have hne0 : Δ1' ⊢[PRAAx] neg (rowOffDiag A_tbl s i0 zA ≐ zero) := by
      have h2 := hw.andE₂
      change Δ1' ⊢[PRAAx] neg (Syn.subst ![i0, pairT s zA] (rowOffDiag A_tbl (fstT (var 1)) (var 0) (sndT (var 1))) ≐ zero) at h2
      simp only [subst_rowOffDiag, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      ipra_rw [fst_pair (Γ := Δ1') s zA, snd_pair (Γ := Δ1') s zA] at h2 using [subst_rowOffDiag]
      exact h2
    exact .orI₁ (twoFlag_primary_pairing_split_row_offDiag_zero
      hp.wk hF.wk hG.wk hi0 hvF0 hne0)

/-- When a squarefree flag pair `(F, G)` of equal length `r` induces an unsplit label-compatible
intersection table, the two flags agree subspace-by-subspace (`F_k = G_k` for all `k ≤ r`) and
their joint stabilizer order equals `|Stab(F)|`. -/
private theorem twoFlag_eq_of_squarefree_diagonal {F G dH : PTm 2}
    {p N r zF zG zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hsqf : Γ ⊢[PRAAx] boundedInjective (canonPair dH) r zD)
    (hrows : Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r r (twoFlagData p N zF zG))
    (hcols : Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r r (twoFlagData p N zF zG))
    (hcompat : Γ ⊢[PRAAx] labelCompat (rowMatchBody (cellDimBody (twoFlagDimTable F G)))
      (canonPair dH) (canonPair dH) r (pairT r (twoFlagData p N zF zG)) zD zD) :
    Γ ⊢[PRAAx]
      Fm.all (le (var 0) (Syn.shift r) ⟶
        subOf F G (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zF)) (pairT (var 0) (Syn.shift zG)) ⋏
        subOf G F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zG)) (pairT (var 0) (Syn.shift zF))) ⋏
      (rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r r zF zG) ≐
        rank (flagStabInd F) (size p N N) (flagStabData p N r zF)) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let zA := twoFlagData p N zF zG
  have hdiag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        neg (var 1 ≐ var 0) ⟶
        cellVal A_tbl (var 1) (var 0) (Syn.shift (Syn.shift zA)) ≐ zero)) := by
    ipra_enter [hi, hj, hne] with [hrows, hcols, hcompat, hsqf]
      using [subst_lt, subst_cellVal, subst_unsplitRows, subst_unsplitCols, subst_labelCompat, subst_boundedInjective]
    have hsf := squarefree_self_matching_id A_tbl (canonPair dH) hrows hcols hcompat hsqf hi
    have hq := Prf.allE (var 0) hsf.andE₂.andE₂.andE₂.andE₂
    simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
    simpa only [zA, subst_twoFlagData, neg] using (hq.impE hj).impE (.impI (hne.wk.impE Prf.hyp0.eqSymm))
  have hdiag_stab := twoFlag_diagonal_stabilizer A_tbl (le_trans Common.one_le_two hp.andE₁) hdiag
  have hrank_eq := (twoFlag_joint_stabilizer_card hp hF hG).eqTrans
    (hdiag_stab.andE₂.andE₂.andE₂.andE₂.eqTrans (flag_stabilizer_card_eq_rowParabolic hp hF hG).eqSymm)
  have hfeq : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift r) ⟶
      subOf F G (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zF)) (pairT (var 0) (Syn.shift zG)) ⋏
      subOf G F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zG)) (pairT (var 0) (Syn.shift zF))) := by
    ipra_enter [hk] with [hp, hF, hG, hrows, hcols, hcompat, hsqf]
      using [subst_le, subst_subOf, subst_pairT, subst_prime_local, subst_isFlag,
        subst_unsplitRows, subst_unsplitCols, subst_labelCompat, subst_boundedInjective]
    let s1 : PTm n → PTm (n + 1) := Syn.subst (fun k => var k.succ)
    let k : PTm (n + 1) := var 0
    have hsup := twoFlag_gridSupermod hp hF hG
    have hzl := twoFlag_gridZeroLeft hp hF hG
    have hzt := twoFlag_gridZeroTop hp hF hG
    have hrect := cellDim_rectSum (twoFlagDimTable F G) hsup hzl hzt hk hk
    let Δk := le (var 0) (s1 r) :: List.map Fm.shift Γ
    have hdiag_dim : Δk ⊢[PRAAx]
        cellVal (twoFlagDimTable F G) k k (s1 zA) ≐ subspaceDim F (s1 p) (s1 N) (pairT k (s1 zF)) := by
      have hrect' : Δk ⊢[PRAAx]
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows A_tbl k k (s1 zA) ≐
          cellVal (twoFlagDimTable F G) k k (s1 zA) := by
        simpa only [A_tbl, zA, s1, subst_twoFlagData] using hrect
      refine hrect'.eqSymm.eqTrans (?_ : Δk ⊢[PRAAx] _ ≐ _)
      have hstep : Δk ⊢[PRAAx]
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows A_tbl k k (s1 zA) ≐
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows A_tbl k (s1 r) (s1 zA) := by
        unfold LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows
        refine sum_congr_bounded _ _ _ _ k ?_
        ipra_enter [hi] with [hk, hrows, hcols, hcompat, hsqf] using [subst_lt, subst_inst2, subst_pairT]
        let Δi := lt (var 0) (Syn.subst (fun m => var m.succ) k) :: List.map Fm.shift Δk
        have hsf := squarefree_self_matching_id A_tbl (canonPair dH) hrows hcols hcompat hsqf (lt_of_lt_of_le hi hk)
        have h1 := LeanProofs.IPRA.Combinatorics.TwoFlagMatching.rowSumBody_at (Γ := Δi) A_tbl (var 0) (Syn.shift k) (Syn.shift (s1 zA))
        have h2 := LeanProofs.IPRA.Combinatorics.TwoFlagMatching.rowSumBody_at (Γ := Δi) A_tbl (var 0) (Syn.shift (s1 r)) (Syn.shift (s1 zA))
        have hcut : Δi ⊢[PRAAx] rowSum A_tbl (Syn.shift (s1 r)) (var 0) (Syn.shift (s1 zA)) ≐
            rowSum A_tbl (Syn.shift k) (var 0) (Syn.shift (s1 zA)) := by
          unfold rowSum vecSum
          refine LeanProofs.IPRA.SumTactics.sum_cut_at_bounded A_tbl hk ?_
          ipra_enter [hl] with [hi, hk, hsf] using [subst_lt, subst_inst2, subst_pairT]
          have hlt_r : _ ⊢[PRAAx] lt (Syn.shift (Syn.shift k) + var 0) (Syn.shift (Syn.shift (s1 r))) :=
            lt_congr (.eqRefl _) (eq_add_of_le hk).eqSymm (Order.add_lt_add_left _ hl)
          have hne : _ ⊢[PRAAx] neg (Syn.shift (Syn.shift k) + var 0 ≐ Syn.shift (var 0)) :=
            .impI (lt_irrefl _ _ (lt_congr (.eqRefl _)
              (by simpa only [shift_eq_subst, Syn.subst_var, var_succ_zero] using Prf.hyp0)
              (lt_of_lt_of_le hi.wk (le_add_right _ _))))
          have hq := Prf.allE (Syn.shift (Syn.shift k) + var 0) hsf.andE₂.andE₂.andE₂.andE₂
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
            subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, inst_two_raw,
            subst_inst_shift_raw, subst_up_shift_raw, shift_eq_subst] at hq
          have hzA_eq2 : Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zA)) =
              twoFlagData (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 p)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 N)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zF)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zG))) := by
            simp only [zA, s1, subst_twoFlagData]
          rw [← hzA_eq2] at hq
          exact (hq.impE (by simpa only [shift_eq_subst] using hlt_r)).impE
            (by simpa only [neg, shift_eq_subst, Syn.subst_var, var_succ_zero] using hne)
        exact h1.eqTrans (hcut.eqSymm.eqTrans h2.eqSymm)
      exact hstep.eqTrans (by
        simpa only [A_tbl, zA, s1, subst_twoFlagData] using
          (cellDim_rectSum (twoFlagDimTable F G) hsup hzl hzt hk (le_refl (s1 r))).eqTrans
            (twoFlag_dimTable_right_edge hp hF hG hk))
    have hdiag_dimG : Δk ⊢[PRAAx]
        cellVal (twoFlagDimTable F G) k k (s1 zA) ≐ subspaceDim G (s1 p) (s1 N) (pairT k (s1 zG)) := by
      have hrect' : Δk ⊢[PRAAx]
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByRows A_tbl k k (s1 zA) ≐
          cellVal (twoFlagDimTable F G) k k (s1 zA) := by
        simpa only [A_tbl, zA, s1, subst_twoFlagData] using hrect
      refine hrect'.eqSymm.eqTrans (?_ : Δk ⊢[PRAAx] _ ≐ _)
      have hfub := LeanProofs.IPRA.Combinatorics.TwoFlagMatching.contingency_fubini (Γ := Δk) A_tbl k k (s1 zA)
      have hstep : Δk ⊢[PRAAx]
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByCols A_tbl k k (s1 zA) ≐
          LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByCols A_tbl (s1 r) k (s1 zA) := by
        unfold LeanProofs.IPRA.Combinatorics.TwoFlagMatching.totalByCols
        refine sum_congr_bounded _ _ _ _ k ?_
        ipra_enter [hj] with [hk, hrows, hcols, hcompat, hsqf] using [subst_lt, subst_inst2, subst_pairT]
        let Δj := lt (var 0) (Syn.subst (fun m => var m.succ) k) :: List.map Fm.shift Δk
        have h1 := LeanProofs.IPRA.Combinatorics.TwoFlagMatching.colSumBody_at (Γ := Δj) A_tbl (var 0) (Syn.shift k) (Syn.shift (s1 zA))
        have h2 := LeanProofs.IPRA.Combinatorics.TwoFlagMatching.colSumBody_at (Γ := Δj) A_tbl (var 0) (Syn.shift (s1 r)) (Syn.shift (s1 zA))
        have hcut : Δj ⊢[PRAAx] colSum A_tbl (Syn.shift (s1 r)) (var 0) (Syn.shift (s1 zA)) ≐
            colSum A_tbl (Syn.shift k) (var 0) (Syn.shift (s1 zA)) := by
          unfold colSum vecSum
          refine LeanProofs.IPRA.SumTactics.sum_cut_at_bounded (transposeCell A_tbl) hk ?_
          ipra_enter [hl] with [hj, hk, hrows, hcols, hcompat, hsqf] using [subst_lt, subst_inst2, subst_pairT]
          have hi_r : _ ⊢[PRAAx] lt (Syn.shift (Syn.shift k) + var 0) (Syn.shift (Syn.shift (s1 r))) :=
            lt_congr (.eqRefl _) (eq_add_of_le hk).eqSymm (Order.add_lt_add_left _ hl)
          have hsf := squarefree_self_matching_id A_tbl (canonPair dH) hrows hcols hcompat hsqf hi_r
          have hne : _ ⊢[PRAAx] neg (Syn.shift (var 0) ≐ Syn.shift (Syn.shift k) + var 0) :=
            .impI (lt_irrefl _ _ (lt_congr (.eqRefl _)
              (by simpa only [shift_eq_subst, Syn.subst_var, var_succ_zero] using Prf.hyp0.eqSymm)
              (lt_of_lt_of_le hj.wk (le_add_right _ _))))
          have hq := Prf.allE (Syn.shift (var 0)) hsf.andE₂.andE₂.andE₂.andE₂
          simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
            subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,             subst_inst_shift_raw, shift_eq_subst] at hq
          have hzA_eq2 : Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zA)) =
              twoFlagData (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 p)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 N)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zF)))
                (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (s1 zG))) := by
            simp only [zA, s1, subst_twoFlagData]
          rw [← hzA_eq2] at hq
          have hj_r : _ ⊢[PRAAx] lt (var 1)
              (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) (Syn.subst (fun m => var m.succ) r))) :=
            lt_of_lt_of_le
              (by simpa only [k, shift_eq_subst, Syn.subst_var, var_succ_zero, var_succ_one] using hj) hk
          exact (transposeCell_at A_tbl _ _ _).eqTrans ((hq.impE (by simpa only [var_succ_zero] using hj_r)).impE
            (by simpa only [neg, shift_eq_subst, Syn.subst_var, var_succ_zero] using hne))
        exact h1.eqTrans (hcut.eqSymm.eqTrans h2.eqSymm)
      have hbot := (cellDim_rectSum (twoFlagDimTable F G) hsup hzl hzt (le_refl (s1 r)) hk).eqTrans
        (twoFlag_dimTable_bottom_edge hp hF hG hk)
      exact hfub.eqTrans (hstep.eqTrans
        ((LeanProofs.IPRA.Combinatorics.TwoFlagMatching.contingency_fubini (Γ := Δk) A_tbl (s1 r) k (s1 zA)).eqSymm.eqTrans
          (by simpa only [A_tbl, zA, s1, subst_twoFlagData] using hbot)))
    have hFk := isFlag_subspace hF hk
    have hGk := isFlag_subspace hG hk
    have hIk := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.interInd_isSubspace hFk hGk
    have hsubIF : Δk ⊢[PRAAx] subOf (interInd F G) F (s1 p) (s1 N) (pairT (pairT k (s1 zF)) (pairT k (s1 zG))) (pairT k (s1 zF)) := by
      unfold subOf; ipra_enter [hv]; exact .impI (((interInd_ne_zero_iff F G _ _ _).mp Prf.hyp0).andE₁)
    have hsubIG : Δk ⊢[PRAAx] subOf (interInd F G) G (s1 p) (s1 N) (pairT (pairT k (s1 zF)) (pairT k (s1 zG))) (pairT k (s1 zG)) := by
      unfold subOf; ipra_enter [hv]; exact .impI (((interInd_ne_zero_iff F G _ _ _).mp Prf.hyp0).andE₂)
    have hzA_eq_dim : s1 zA = twoFlagData (s1 p) (s1 N) (s1 zF) (s1 zG) := by
      simp only [zA, s1, subst_twoFlagData]
    rw [hzA_eq_dim] at hdiag_dim hdiag_dimG
    have hdimI := twoFlagDimTable_at (Γ := Δk) F G (s1 p) (s1 N) (s1 zF) (s1 zG) k k
    have hFI := subspace_eq_of_subset_dim_eq hp hIk hFk hsubIF (hdimI.eqSymm.eqTrans hdiag_dim)
    have hGI := subspace_eq_of_subset_dim_eq hp hIk hGk hsubIG (hdimI.eqSymm.eqTrans hdiag_dimG)
    refine .andI ?_ ?_
    · unfold subOf; ipra_enter [hv] with [hFI, hsubIG]
      exact .impI (subOf_at hsubIG.wk hv.wk (subOf_at hFI.wk hv.wk Prf.hyp0))
    · unfold subOf; ipra_enter [hv] with [hGI, hsubIF]
      exact .impI (subOf_at hsubIF.wk hv.wk (subOf_at hGI.wk hv.wk Prf.hyp0))
  exact .andI hfeq hrank_eq

/-- 14. **Squarefree self-pairing dichotomy**: for a squarefree label list `dH`
(`boundedInjective dH r zD`), pairing `F` against `G` over `Stab(F) ∩ Stab(G)` yields
`(∏_{i<r} multF i) · |Stab(F)|` (after clearing by `∏_{i<r} clearFactor (flagStepWidth F) i`)
whenever `F` and `G` coincide step-by-step, and vanishes identically whenever `F` and `G` differ. -/
theorem twoFlag_squarefree_self_pairing_dichotomy {F G dH multF : PTm 2}
    {p N r zF zG zD zMF : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N r zG)
    (hsqf : Γ ⊢[PRAAx] boundedInjective (canonPair dH) r zD)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
      neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
        fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hposG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0)))) :
    let flagsEq := Fm.all (le (var 0) (Syn.shift r) ⟶
      subOf F G (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zF)) (pairT (var 0) (Syn.shift zG)) ⋏
      subOf G F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift zG)) (pairT (var 0) (Syn.shift zF)))
    let S := (indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dH dH)).sum (size p N N)
      (pairT (twoFlagJointStabData p N r r zF zG) (twoFlagPrimaryPairData p N r zF r zG zD zD))
    Γ ⊢[PRAAx]
      (flagsEq ⟶
        ZT.eq
          (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth F))) r (pairT p (flagData p N zF))) * S)
          (ZT.ofNat (ap2 (prodF multF) r zMF *
            rank (flagStabInd F) (size p N N) (flagStabData p N r zF)))) ⋏
      (neg flagsEq ⟶ ZT.eq S (ZT.ofNat zero)) := by
  intro flagsEq S
  have hvG_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))) := by
    ipra_enter [hi] with [hspecF] using [subst_lt, subst_valid, subst_fstT, subst_sndT, subst_inst2]
    have hsp := Prf.allE (var 0) hspecF
    simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
      subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
      PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_inst_up_shift] at hsp
    exact (hsp.impE hi).andE₁
  have hdich := twoFlag_primary_pairing_dichotomy hp hF hG hspecF hposG hvG_all
  refine .andI (.impI ?_) (.impI ?_)
  · have heq_FG : flagsEq :: Γ ⊢[PRAAx] flagsEq := Prf.hyp0
    have hp1 : flagsEq :: Γ ⊢[PRAAx] prime p := hp.wk
    have hF1 : flagsEq :: Γ ⊢[PRAAx] isFlag F p N r zF := hF.wk
    have hG1 : flagsEq :: Γ ⊢[PRAAx] isFlag G p N r zG := hG.wk
    have hspecF1 : flagsEq :: Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD))) ⋏
        neg (fstT (inst2 dH (var 0) (Syn.shift zD)) ≐ one ⋏ sndT (inst2 dH (var 0) (Syn.shift zD)) ≐ zero) ⋏
        le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
        flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (var 0) ≐
          fstT (inst2 dH (var 0) (Syn.shift zD)) * inst2 multF (var 0) (Syn.shift zMF)) := hspecF.wk
    have hposG1 : flagsEq :: Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        le one (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (var 0))) := hposG.wk
    have hdiag_cell : flagsEq :: Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
          neg (var 1 ≐ var 0) ⟶
          cellVal (cellDimBody (twoFlagDimTable F G)) (var 1) (var 0) (Syn.shift (Syn.shift (twoFlagData p N zF zG))) ≐ zero)) := by
      ipra_enter [hi, hj, hne] with [heq_FG, hp1, hF1, hG1]
        using [subst_lt, subst_cellVal, subst_prime_local, subst_isFlag]
      let s2 : PTm n → PTm (n + 2) := fun t => Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) t)
      let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
      have hcell := cellDim_at
        (Γ := neg (i ≐ j) :: lt j (s2 r) :: lt i (s2 r) :: List.map (Fm.shift ∘ Fm.shift) (flagsEq :: Γ))
        (twoFlagDimTable F G) i j (twoFlagData (s2 p) (s2 N) (s2 zF) (s2 zG))
      have htab_min : ∀ {Δ' : List (Fm PTm (n + 2))} {a b : PTm (n + 2)},
          (Δ' ⊢[PRAAx] flagsEq.shift.shift) → (Δ' ⊢[PRAAx] prime (s2 p)) →
          (Δ' ⊢[PRAAx] isFlag F (s2 p) (s2 N) (s2 r) (s2 zF)) →
          (Δ' ⊢[PRAAx] isFlag G (s2 p) (s2 N) (s2 r) (s2 zG)) →
          (Δ' ⊢[PRAAx] le a (s2 r)) → (Δ' ⊢[PRAAx] le b (s2 r)) →
          (Δ' ⊢[PRAAx] le a b) →
          (Δ' ⊢[PRAAx] cellVal (twoFlagDimTable F G) a b (twoFlagData (s2 p) (s2 N) (s2 zF) (s2 zG)) ≐
            subspaceDim F (s2 p) (s2 N) (pairT a (s2 zF))) := by
        intro Δ' a b hfg' hp' hF' hG' ha' hb' hab'
        have hq := Prf.allE a hfg'
        simp only [Fm.subst_imp, Fm.subst_and, subst_le, subst_subOf, subst_pairT,
          Syn.subst_var, up_zero_raw, Syn.inst_zero,           subst_inst_shift_raw,           subst_up_shift_raw, shift_eq_subst] at hq
        have hFG_a : Δ' ⊢[PRAAx] subOf F G (s2 p) (s2 N) (pairT a (s2 zF)) (pairT a (s2 zG)) := by
          simpa only [s2, subst_shift_shift_raw, shift_eq_subst] using (hq.impE (by simpa only [s2, subst_shift_shift_raw, shift_eq_subst] using ha')).andE₁
        have hG_ab := isFlag_le hG' hab' hb'
        have hsub1 : Δ' ⊢[PRAAx] subOf F (interInd F G) (s2 p) (s2 N) (pairT a (s2 zF)) (pairT (pairT a (s2 zF)) (pairT b (s2 zG))) := by
          unfold subOf; ipra_enter [hv, hm] with [hFG_a, hG_ab]
          exact (interInd_ne_zero_iff F G (var 0) _ _).mpr
            (.andI hm (subOf_at hG_ab hv (subOf_at hFG_a hv hm)))
        have hsub2 : Δ' ⊢[PRAAx] subOf (interInd F G) F (s2 p) (s2 N) (pairT (pairT a (s2 zF)) (pairT b (s2 zG))) (pairT a (s2 zF)) := by
          unfold subOf; ipra_enter [hv, hm]
          exact ((interInd_ne_zero_iff F G (var 0) _ _).mp hm).andE₁
        have hFa := isFlag_subspace hF' ha'
        have hIab := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.interInd_isSubspace hFa (isFlag_subspace hG' hb')
        exact (twoFlagDimTable_at (Γ := Δ') F G _ _ _ _ a b).eqTrans
          (le_antisymm (subspace_dim_le_of_subset hp' hIab hFa hsub2) (subspace_dim_le_of_subset hp' hFa hIab hsub1))
      have htab_min' : ∀ {Δ' : List (Fm PTm (n + 2))} {a b : PTm (n + 2)},
          (Δ' ⊢[PRAAx] flagsEq.shift.shift) → (Δ' ⊢[PRAAx] prime (s2 p)) →
          (Δ' ⊢[PRAAx] isFlag F (s2 p) (s2 N) (s2 r) (s2 zF)) →
          (Δ' ⊢[PRAAx] isFlag G (s2 p) (s2 N) (s2 r) (s2 zG)) →
          (Δ' ⊢[PRAAx] le a (s2 r)) → (Δ' ⊢[PRAAx] le b (s2 r)) →
          (Δ' ⊢[PRAAx] le b a) →
          (Δ' ⊢[PRAAx] cellVal (twoFlagDimTable F G) a b (twoFlagData (s2 p) (s2 N) (s2 zF) (s2 zG)) ≐
            subspaceDim G (s2 p) (s2 N) (pairT b (s2 zG))) := by
        intro Δ' a b hfg' hp' hF' hG' ha' hb' hba'
        have hq := Prf.allE b hfg'
        simp only [Fm.subst_imp, Fm.subst_and, subst_le, subst_subOf, subst_pairT,
          Syn.subst_var, up_zero_raw, Syn.inst_zero,           subst_inst_shift_raw,           subst_up_shift_raw, shift_eq_subst] at hq
        have hGF_b : Δ' ⊢[PRAAx] subOf G F (s2 p) (s2 N) (pairT b (s2 zG)) (pairT b (s2 zF)) := by
          simpa only [s2, subst_shift_shift_raw, shift_eq_subst] using (hq.impE (by simpa only [s2, subst_shift_shift_raw, shift_eq_subst] using hb')).andE₂
        have hF_ba := isFlag_le hF' hba' ha'
        have hsub1 : Δ' ⊢[PRAAx] subOf G (interInd F G) (s2 p) (s2 N) (pairT b (s2 zG)) (pairT (pairT a (s2 zF)) (pairT b (s2 zG))) := by
          unfold subOf; ipra_enter [hv, hm] with [hGF_b, hF_ba]
          exact (interInd_ne_zero_iff F G (var 0) _ _).mpr
            (.andI (subOf_at hF_ba hv (subOf_at hGF_b hv hm)) hm)
        have hsub2 : Δ' ⊢[PRAAx] subOf (interInd F G) G (s2 p) (s2 N) (pairT (pairT a (s2 zF)) (pairT b (s2 zG))) (pairT b (s2 zG)) := by
          unfold subOf; ipra_enter [hv, hm]
          exact ((interInd_ne_zero_iff F G (var 0) _ _).mp hm).andE₂
        have hGb := isFlag_subspace hG' hb'
        have hIab := LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting.interInd_isSubspace (isFlag_subspace hF' ha') hGb
        exact (twoFlagDimTable_at (Γ := Δ') F G _ _ _ _ a b).eqTrans
          (le_antisymm (subspace_dim_le_of_subset hp' hIab hGb hsub2) (subspace_dim_le_of_subset hp' hGb hIab hsub1))
      let Δij := neg (i ≐ j) :: lt j (s2 r) :: lt i (s2 r) ::
        ((flagsEq.subst (fun k => var k.succ)).subst (fun k => var k.succ)) :: List.map (Fm.shift ∘ Fm.shift) Γ
      refine .orE (lt_or_le i j) ?_ ?_
      · have hij : lt i j :: Δij ⊢[PRAAx] lt i j := Prf.hyp0
        have hfg1 : lt i j :: Δij ⊢[PRAAx] flagsEq.shift.shift := by simpa only [Fm.shift, shift_eq_subst] using heq_FG.wk
        have d00 := htab_min hfg1 hp1.wk hF1.wk hG1.wk (le_of_lt hi.wk) (le_of_lt hj.wk) (le_of_lt hij)
        have d01 := htab_min hfg1 hp1.wk hF1.wk hG1.wk (le_of_lt hi.wk) hj.wk (le_of_lt (lt_of_lt_of_le hij (le_succ_self j)))
        have d10 := htab_min hfg1 hp1.wk hF1.wk hG1.wk hi.wk (le_of_lt hj.wk) hij
        have d11 := htab_min hfg1 hp1.wk hF1.wk hG1.wk hi.wk hj.wk (le_trans hij (le_succ_self j))
        exact hcell.wk.eqTrans ((monus_congr (congrAdd d11 d00) ((congrAdd d01 d10).eqTrans (add_comm _ _))).eqTrans (monus_self _))
      · have hji : le j i :: Δij ⊢[PRAAx] lt j i :=
          .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 (.botE _ (hne.wk.wk.impE Prf.hyp0.eqSymm))
        have hfg1 : le j i :: Δij ⊢[PRAAx] flagsEq.shift.shift := by simpa only [Fm.shift, shift_eq_subst] using heq_FG.wk
        have d00 := htab_min' hfg1 hp1.wk hF1.wk hG1.wk (le_of_lt hi.wk) (le_of_lt hj.wk) (le_of_lt hji)
        have d01 := htab_min' hfg1 hp1.wk hF1.wk hG1.wk (le_of_lt hi.wk) hj.wk hji
        have d10 := htab_min' hfg1 hp1.wk hF1.wk hG1.wk hi.wk (le_of_lt hj.wk) (le_of_lt (lt_of_lt_of_le hji (le_succ_self i)))
        have d11 := htab_min' hfg1 hp1.wk hF1.wk hG1.wk hi.wk hj.wk (le_trans hji (le_succ_self i))
        exact hcell.wk.eqTrans ((monus_congr (congrAdd d11 d00) (congrAdd d01 d10)).eqTrans (monus_self _))
    have hdiag_stab := twoFlag_diagonal_stabilizer (cellDimBody (twoFlagDimTable F G))
      (le_trans Common.one_le_two hp1.andE₁) hdiag_cell
    have hrows : flagsEq :: Γ ⊢[PRAAx] unsplitRows (cellDimBody (twoFlagDimTable F G)) r r (twoFlagData p N zF zG) := by
      unfold unsplitRows
      ipra_enter [hi] with [hp1, hF1, hG1, hspecF1, hdiag_cell]
        using [subst_lt, subst_le, subst_rowSum, subst_rowOffDiag]
      have hsp := Prf.allE (var 0) hspecF1
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        PTm.subst_mul, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_inst_up_shift] at hsp
      have hsi := hsp.impE hi
      have hpos := le_congr (.eqRefl one) (twoFlag_rowSum_eq_flagStepWidth hp1 hF1 hG1 hi).eqSymm
        (le_congr (one_mul one) hsi.andE₂.andE₂.andE₂.eqSymm (Common.mul_le_mul hsi.andE₁.andE₂.andE₁ hsi.andE₂.andE₂.andE₁))
      refine .andI hpos ?_
      refine (sum_const_of _ _ zero _ ?_).eqTrans (mul_zero _)
      ipra_enter [hj] with [hi, hdiag_cell] using [subst_lt, subst_inst2, subst_pairT]
      have hv := vecOffDiagBody_at
        (Γ := lt (var 0) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          lt (var 1) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          List.map (Fm.shift ∘ Fm.shift) (flagsEq :: Γ))
        (cellDimBody (twoFlagDimTable F G)) (var 0 : PTm (n + 2))
        (pairT (Syn.shift (var 0))
          (twoFlagData (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG))))
      refine hv.eqTrans (.orE (eq_or_ne (var 0) (Syn.shift (var 0))) ?_ ?_)
      · let zA2 := twoFlagData (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF))
            (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG))
        let Δr := (var 0 ≐ Syn.shift (var 0)) ::
          lt (var 0) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          lt (var 1) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          ((flagsEq.subst (fun k => var k.succ)).subst (fun k => var k.succ)) ::
          List.map (Fm.shift ∘ Fm.shift) Γ
        have hi_r := hi.wk (ψ := var 0 ≐ Syn.shift (var 0))
        have hj_r := hj.wk (ψ := var 0 ≐ Syn.shift (var 0))
        have hdiag_r := hdiag_cell.wk (ψ := var 0 ≐ Syn.shift (var 0))
        have heq_r : Δr ⊢[PRAAx] var 0 ≐ var 1 := Prf.hyp0
        have hz_sum : Δr ⊢[PRAAx] vecSum (cellDimBody (twoFlagDimTable F G)) (var 0 : PTm (n + 2)) (pairT (var 1) zA2) ≐ zero := by
          refine (sum_const_of _ (var 0 : PTm (n + 2)) zero (pairT (var 1) zA2) ?_).eqTrans (mul_zero _)
          ipra_enter [hl] with [hi_r, hj_r, hdiag_r, heq_r] using [subst_lt, subst_inst2, subst_pairT]
          have hne : lt (var 0) (var 1) :: List.map Fm.shift Δr ⊢[PRAAx] neg (var 2 ≐ var 0) := by
            refine .impI ?_
            have heq_r1 : (var 2 ≐ var 0) :: lt (var 0) (var 1) :: List.map Fm.shift Δr ⊢[PRAAx] var 1 ≐ var 2 := by
              simpa only [var_succ_zero, var_succ_one] using heq_r.wk (ψ := (var 2 : PTm (n + 3)) ≐ var 0)
            exact lt_irrefl _ _ (lt_congr (.eqRefl (var 0)) (heq_r1.eqTrans Prf.hyp0) hl.wk)
          have hd1 := Prf.allE (var 2) hdiag_r
          simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
            subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            up_zero_raw, subst_inst_shift_raw, subst_up_shift_raw] at hd1
          have hd2 := Prf.allE (var 0) (hd1.impE (by simpa only [var_succ_zero, var_succ_one] using hi_r))
          simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
            subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            up_inst_one, Syn.subst_inst_shift, subst_inst_shift_raw] at hd2
          simpa only [zA2, subst_twoFlagData, cellVal] using (hd2.impE (lt_of_lt_of_le hl (le_of_lt hj_r))).impE hne
        exact (congrMul hz_sum (.eqRefl _)).eqTrans (zero_mul _)
      · have hd1 := Prf.allE (var 1) hdiag_cell
        simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          up_zero_raw, subst_inst_shift_raw, subst_up_shift_raw] at hd1
        have hd2 := Prf.allE (var 0) (hd1.impE hi)
        simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          up_inst_one, Syn.subst_inst_shift, subst_inst_shift_raw] at hd2
        have hne_ij : (neg ((var 0 : PTm (n + 2)) ≐ var 1)) ::
            lt (var 0) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
            lt (var 1) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
            ((flagsEq.subst (fun k => var k.succ)).subst (fun k => var k.succ)) ::
            List.map (Fm.shift ∘ Fm.shift) Γ ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) :=
          .impI (Prf.hyp1.impE Prf.hyp0.eqSymm)
        have hcz := ((hd2.wk (ψ := neg ((var 0 : PTm (n + 2)) ≐ var 1))).impE
          (hj.wk (ψ := neg ((var 0 : PTm (n + 2)) ≐ var 1)))).impE hne_ij
        exact (congrMul (.eqRefl _) hcz).eqTrans (mul_zero _)
    have hcols : flagsEq :: Γ ⊢[PRAAx] unsplitCols (cellDimBody (twoFlagDimTable F G)) r r (twoFlagData p N zF zG) := by
      unfold unsplitCols
      ipra_enter [hj] with [hp1, hF1, hG1, hposG1, hdiag_cell]
        using [subst_lt, subst_le, subst_colSum, subst_colOffDiag]
      have hgj := Prf.allE (var 0) hposG1
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_flagStepWidthVal, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hgj
      have hpos := le_congr (.eqRefl one) (twoFlag_colSum_eq_flagStepWidth hp1 hF1 hG1 hj).eqSymm (hgj.impE hj)
      refine .andI hpos ?_
      refine (sum_const_of _ _ zero _ ?_).eqTrans (mul_zero _)
      ipra_enter [hi] with [hj, hdiag_cell] using [subst_lt, subst_inst2, subst_pairT]
      let zA2 := twoFlagData (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) p))
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) N))
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zF))
          (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) zG))
      have hv := vecOffDiagBody_at
        (Γ := lt (var 0) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          lt (var 1) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          ((flagsEq.subst (fun k => var k.succ)).subst (fun k => var k.succ)) ::
          List.map (Fm.shift ∘ Fm.shift) Γ)
        (transposeCell (cellDimBody (twoFlagDimTable F G))) (var 0 : PTm (n + 2))
        (pairT (var 1) zA2)
      refine hv.eqTrans (.orE (eq_or_ne (var 0) (var 1)) ?_ ?_)
      · let Δc := (var 0 ≐ var 1) ::
          lt (var 0) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          lt (var 1) (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) r)) ::
          ((flagsEq.subst (fun k => var k.succ)).subst (fun k => var k.succ)) ::
          List.map (Fm.shift ∘ Fm.shift) Γ
        have hi_c := hi.wk (ψ := var 0 ≐ var 1)
        have hj_c := hj.wk (ψ := var 0 ≐ var 1)
        have hdiag_c := hdiag_cell.wk (ψ := var 0 ≐ var 1)
        have heq_c : Δc ⊢[PRAAx] var 0 ≐ var 1 := Prf.hyp0
        have hz_sum : Δc ⊢[PRAAx] vecSum (transposeCell (cellDimBody (twoFlagDimTable F G))) (var 0 : PTm (n + 2)) (pairT (var 1) zA2) ≐ zero := by
          refine (sum_const_of _ (var 0 : PTm (n + 2)) zero (pairT (var 1) zA2) ?_).eqTrans (mul_zero _)
          ipra_enter [hl] with [hi_c, hj_c, hdiag_c, heq_c] using [subst_lt, subst_inst2, subst_pairT]
          have hne : lt (var 0) (var 1) :: List.map Fm.shift Δc ⊢[PRAAx] neg (var 0 ≐ var 2) := by
            refine .impI ?_
            have heq_c1 : (var 0 ≐ var 2) :: lt (var 0) (var 1) :: List.map Fm.shift Δc ⊢[PRAAx] var 1 ≐ var 2 := by
              simpa only [var_succ_zero, var_succ_one] using heq_c.wk (ψ := (var 0 : PTm (n + 3)) ≐ var 2)
            exact lt_irrefl _ _ (lt_congr (.eqRefl (var 0)) (heq_c1.eqTrans Prf.hyp0.eqSymm) hl.wk)
          have hd1 := Prf.allE (var 0) hdiag_c
          simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
            subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            up_zero_raw, subst_inst_shift_raw, subst_up_shift_raw] at hd1
          have hd2 := Prf.allE (var 2) (hd1.impE (lt_of_lt_of_le hl (le_of_lt hi_c)))
          simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
            subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            up_inst_one, Syn.subst_inst_shift, subst_inst_shift_raw] at hd2
          exact (transposeCell_at _ _ _ _).eqTrans (by simpa only [zA2, subst_twoFlagData] using (hd2.impE hj_c).impE hne)
        exact (congrMul hz_sum (.eqRefl _)).eqTrans (zero_mul _)
      · have hd1 := Prf.allE (var 0) hdiag_cell
        simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          up_zero_raw, subst_inst_shift_raw, subst_up_shift_raw] at hd1
        have hd2 := Prf.allE (var 1) (hd1.impE hi)
        simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          subst_inst_shift_raw] at hd2
        have hcz := (transposeCell_at _ _ _ _).eqTrans ((hd2.wk.impE hj.wk).impE Prf.hyp0)
        exact (congrMul (.eqRefl _) hcz).eqTrans (mul_zero _)
    have hcompat : flagsEq :: Γ ⊢[PRAAx]
        labelCompat (rowMatchBody (cellDimBody (twoFlagDimTable F G))) (canonPair dH) (canonPair dH) r
          (pairT r (twoFlagData p N zF zG)) zD zD := by
      unfold labelCompat
      ipra_enter [hi] with [hrows, hcols, hdiag_cell] using [subst_labelCompat]
      have hrt := unsplit_row_col_roundtrip (cellDimBody (twoFlagDimTable F G)) hrows hcols hi
      let zA1 := twoFlagData (Syn.subst (fun k => var k.succ) p) (Syn.subst (fun k => var k.succ) N)
        (Syn.subst (fun k => var k.succ) zF) (Syn.subst (fun k => var k.succ) zG)
      let rm := rowMatch (cellDimBody (twoFlagDimTable F G)) (Syn.subst (fun k => var k.succ) r) (var 0) zA1
      let Δhi : List (Fm PTm (n + 1)) :=
        lt (var 0) (Syn.subst (fun k => var k.succ) r) :: (flagsEq.subst (fun k => var k.succ)) :: List.map Fm.shift Γ
      have hjm_eq : Δhi ⊢[PRAAx] rm ≐ var 0 := by
        refine .orE (eq_or_ne rm (var 0)) Prf.hyp0 ?_
        have hd1 := Prf.allE (var 0) hdiag_cell
        simp only [Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          up_zero_raw, subst_inst_shift_raw, subst_up_shift_raw] at hd1
        have hd2 := Prf.allE rm (hd1.impE hi)
        simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt,
          subst_cellVal, subst_twoFlagData, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          subst_inst_shift_raw] at hd2
        have hne_rm : neg (rm ≐ var 0) :: Δhi ⊢[PRAAx] neg (var 0 ≐ rm) :=
          .impI (Prf.hyp1.impE Prf.hyp0.eqSymm)
        have hz := ((hd2.wk (ψ := neg (rm ≐ var 0))).impE (hrt.andE₁.wk (ψ := neg (rm ≐ var 0)))).impE hne_rm
        have hpos := le_congr (.eqRefl one) hrt.andE₂.andE₂.andE₁.eqSymm (unsplitRows_at _ hrows hi).andE₁
        exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
          (le_antisymm (le_congr (.eqRefl one) hz (hpos.wk (ψ := neg (rm ≐ var 0)))) (zero_le one)))
      exact congrInst2 (canonPair dH) ((inst2_rowMatchBody _ _ _ _).eqTrans hjm_eq).eqSymm (.eqRefl _)
    have heval := twoFlag_primary_pairing_unsplit_matched_cleared
      hp.wk hF.wk hG.wk hrows hcols hcompat hspecF.wk
    have hrank_eq := (twoFlag_joint_stabilizer_card hp.wk hF.wk hG.wk).eqTrans
      (hdiag_stab.andE₂.andE₂.andE₂.andE₂.eqTrans (flag_stabilizer_card_eq_rowParabolic hp.wk hF.wk hG.wk).eqSymm)
    exact zt_eq_trans heval (ZT.derive (by simp only [ZT.ofNat, ZT.toZ, natEq (congrMul (.eqRefl _) hrank_eq)]))
  · have hd1 := hdich.wk (ψ := neg flagsEq)
    refine .orE hd1 Prf.hyp0 ?_
    refine .botE _ (Prf.hyp1.impE ?_)
    exact (twoFlag_eq_of_squarefree_diagonal
      (hp.wk (ψ := neg flagsEq)).wk (hF.wk (ψ := neg flagsEq)).wk
      (hG.wk (ψ := neg flagsEq)).wk (hsqf.wk (ψ := neg flagsEq)).wk
      Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁).andE₁

#print axioms zprod_reindex_bij
#print axioms subBlock_lt
#print axioms subBlock_at
#print axioms subBlock_mul_of_support
#print axioms twoFlag_cellDim_swap_eq
#print axioms unsplit_row_col_interval_eq
#print axioms unsplit_flagDiagBlock_G_conjugate_twoFlag
#print axioms unsplit_flagDiagBlock_F_G_conjugate
#print axioms twoFlag_primary_pairing_split_row_offDiag_zero
#print axioms twoFlag_primary_pairing_split_col_offDiag_zero
#print axioms twoFlag_primary_pairing_unsplit_mismatch_zero
#print axioms twoFlag_primary_pairing_unsplit_matched_cleared
#print axioms twoFlag_primary_pairing_dichotomy
#print axioms twoFlag_squarefree_self_pairing_dichotomy

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation
