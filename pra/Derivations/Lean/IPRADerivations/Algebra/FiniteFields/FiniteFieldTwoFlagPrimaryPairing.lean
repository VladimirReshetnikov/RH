import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation
import IPRADerivations.Combinatorics.PrimaryFlagContraction

/-! # Concrete two-flag primary-weighted product pairing & cancellation in `GL_N(𝔽_p)`

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
bridging `FiniteFieldTwoFlagCancellation`, `FiniteFieldStrictBlockCancellation`,
`FiniteFieldParabolicOrbit`, `FiniteFieldTwoFlagStabilizer`, `FiniteFieldTwoFlagRectangles`,
`FiniteFieldTwoFlagBruhat`, `Combinatorics.SubspaceMobius` (`zprod`), and
`Combinatorics.PrimaryFlagContraction` (`zprod_zero_of_zero_factor`):

1. **Section 1 — `zprod` factor extraction & flag diagonal-block algebra** (5 theorems):
   - `zprod_extract_factor`
   - `flagDiagBlock_unit`
   - `flagDiagBlock_mul`
   - `flagDiagBlock_conjugate_twoFlagBasis`
   - `primaryValue_flagDiagBlock_eq_twoFlag`
2. **Section 2 — Unipotent row-split shear invariance on `G`-blocks & `F`-blocks** (4 theorems):
   - `twoFlag_row_split_midUnipotent_flagDiagBlock_G_unit`
   - `twoFlag_row_split_midUnipotent_flagDiagBlock_G_unchanged`
   - `flagPrimaryProd_val`
   - `twoFlag_row_split_midUnipotent_flagPrimary_factor`
3. **Section 3 — Concrete two-flag primary pairing vanishing** (3 theorems):
   - `twoFlag_primary_pairing_split_row_zero`
   - `twoFlag_primary_pairing_split_col_zero`
   - `twoFlag_primary_pairing_distinct_matched_zero` -/

set_option autoImplicit false

open private subst_rowSplitPre subst_rowSplitLeft subst_rowSplitRight subst_rowSplitPost
  subst_prime_local indScaleZB_val twoFlagJointStabInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCancellation
open private twoFlag_mbu_iff_preserves
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
open private entry_zero_mat
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagBruhat

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry entry_lt unit subst_unit unit_at unit_lt
   mul subst_mul mul_unit unit_mul mul_eq mul_lt mul_assoc mul_at factor_at factor args
   conjugate subst_conjugate conjugate_lt conjugate_inverse
   basisChange basisChange_reverse
   frameTest frameInverse subst_frameInverse subst_frameTest
   agree sameColumn ext dot horizontal horizontal_parts subst_horizontal
   lowerPart lowerPart_at)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL isGL_conjugate_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf blockOf_lt
   mbuData subst_mbuData maskedBlockUpperInd maskedBlockUpperInd_eq_one_iff
   maskedBlockUpper_mul subst_isMaskedBlockUpper)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (subspaceDim subst_subspaceDim interInd interInd_ne_zero_iff
   colVec subst_colVec colVec_lt
   spansSubspace subst_spansSubspace spansSubspace_iff
   colsInSubspace subst_colsInSubspace inFrameSpan inFrameSpan_iff_coord
   subOf_at)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag preservesFlag isFlag_le isFlag_dim_top isFlag_top
   entry_colVec_eq colVec_mul_eq coord_lower_zero_iff
   flagBasisIter subst_flagBasisIter flagBasis_spec flag_stabilizer_entry_zero)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagDimTable twoFlagData subst_twoFlagData
   twoFlagBasisIter twoFlagBasis_row_prefix_spans
   twoFlagBasis subst_twoFlagBasis twoFlagBasisInv subst_twoFlagBasisInv
   twoFlagBasis_spec colCellIdx colCellIdx_spec)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles
  (twoFlag_rect_coord_vanish)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (lexCellWidth lexDomMask lexDomMask_isTransitive conjugate_mul_compat
   twoFlagJointStabData twoFlagJointStabInd
   compSum_twoFlag_eq_iter blockOf_twoFlag_eq_colCellIdx
   twoFlagJointStabInd_eq_one_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagData subst_flagData flagStepWidth compSum_flagStepWidth_eq_dim compSum_flagStepWidth_eq_iter)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (diagBlock subst_diagBlock diagBlock_lt diagBlock_at diagBlock_unit
   diagBlock_mul_of_blockUpper
   midUnipotent subst_midUnipotent midUnipotent_isGL midUnipotent_entry_cases primary_conjugate_eq
   primary_distinct_mul_zero)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
  (indScaleZB rowSplitPre rowSplitLeft rowSplitRight rowSplitPost
   twoFlag_row_split_sum_eq twoFlag_row_split_blockOf_bounds
   twoFlag_row_split_midUnipotent_mem twoFlag_row_split_other_rows_unchanged
   twoFlag_split_row_stabilizer_cancel)
open LeanProofs.IPRA.Algebra.FiniteFields (primaryValue subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (compSum)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_succ zprod_ext)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_eta)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and helper lemmas -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [compSum, subst_ap2]

private theorem shift_pairT_local {k : ℕ} (a b : PTm k) :
    Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) :=
  subst_pairT (fun i => var i.succ) a b

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem shift_eq_subst {k : ℕ} (t : PTm k) :
    Syn.shift t = Syn.subst (fun i : Fin k => var i.succ) t := rfl

private theorem allE_shift_var0 {φ : Fm PTm (n + 1)}
    (h : Γ ⊢[PRAAx] Fm.all φ) : List.map Fm.shift Γ ⊢[PRAAx] φ := by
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

private theorem pos_of_le_one {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] c ≐ succ (pred c) :=
  Common.pos_of_one_le hc

private theorem rem_lt_of_one_le {a c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] lt (rem a c) c :=
  (div_mod_at (x := a) (pos_of_le_one hc)).andE₂

private theorem succ_le_of_lt_local {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le (succ a) b := h

private theorem eq_zero_of_le_zero_local {a : PTm n} (h : Γ ⊢[PRAAx] le a zero) :
    Γ ⊢[PRAAx] a ≐ zero :=
  Order.eq_zero_of_lt_one (lt_of_le_of_lt h Order.zero_lt_one)

private theorem eq_or_lt_of_le_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] (a ≐ b) ⋎ lt a b := by
  refine .orE (eq_or_ne a b) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  refine .orE (lt_or_le a b) Prf.hyp0 ?_
  have hba : le b a :: neg (a ≐ b) :: Γ ⊢[PRAAx] le b a := Prf.hyp0
  have hne : le b a :: neg (a ≐ b) :: Γ ⊢[PRAAx] neg (a ≐ b) := Prf.hyp1
  exact .botE _ (hne.impE (le_antisymm h.wk.wk hba))

private theorem monus_add_self_local (a b : PTm n) :
    Γ ⊢[PRAAx] monus (a + b) a ≐ b := by
  have h1 : Γ ⊢[PRAAx] a + monus (a + b) a ≐ a + b := (eq_add_of_le (le_add_right a b)).eqSymm
  exact add_left_cancel h1

private theorem lt_monus_of_lt_add_local {a b c : PTm n}
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] lt b (a + c)) :
    Γ ⊢[PRAAx] lt (monus b a) c := by
  have hb : Γ ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le h1
  refine .orE (lt_or_le (monus b a) c) Prf.hyp0 ?_
  have hcm : le c (monus b a) :: Γ ⊢[PRAAx] le c (monus b a) := Prf.hyp0
  have hle : le c (monus b a) :: Γ ⊢[PRAAx] le (a + c) (a + monus b a) :=
    add_le_add_left a hcm
  have hlt : le c (monus b a) :: Γ ⊢[PRAAx] lt (a + monus b a) (a + c) :=
    lt_congr hb.wk (.eqRefl (a + c)) h2.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt hle))

private theorem basisChange_swap {p N P L : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx] basisChange p N L P :=
  .andI hbc.andE₂.andE₁ (.andI hbc.andE₁ (basisChange_reverse hp hbc))

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem monus_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_monus]

private theorem entry_congr_all {p₁ p₂ N₁ N₂ M₁ M₂ r₁ r₂ c₁ c₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p₁ N₁ M₁ r₁ c₁ ≐ entry p₂ N₂ M₂ r₂ c₂ := by
  ipra_rw [hp, hN, hM, hr, hc] using [subst_entry]

private theorem diagBlock_congr_all {p₁ p₂ N₁ N₂ a₁ a₂ w₁ w₂ b₁ b₂ M₁ M₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hw : Γ ⊢[PRAAx] w₁ ≐ w₂)
    (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] diagBlock p₁ N₁ a₁ w₁ b₁ M₁ ≐ diagBlock p₂ N₂ a₂ w₂ b₂ M₂ := by
  ipra_rw [hp, hN, ha, hw, hb, hM] using [subst_diagBlock]

private theorem primaryValue_congr_all {p₁ p₂ N₁ N₂ d₁ d₂ H₁ H₂ A₁ A₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hH : Γ ⊢[PRAAx] H₁ ≐ H₂) (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p₁ N₁ d₁ H₁ A₁) (primaryValue p₂ N₂ d₂ H₂ A₂) := by
  ipra_rw [hp, hN, hd, hH, hA] using [ZT.subst_eq, subst_primaryValue]
  exact ZT.derive rfl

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

private theorem zt_toZ_ofNat_zero : ZT.toZ Γ (ZT.ofNat zero) = 0 := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, sub_self]

private theorem zt_toZ_ofNat_one : ZT.toZ Γ (ZT.ofNat one) = 1 := by
  simp only [ZT.ofNat, ZT.toZ, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
    map_add, map_zero, map_one, sub_zero]
  ring

private theorem conjugate_congr_mat {p N L P A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] conjugate p N L P A₁ ≐ conjugate p N L P A₂ := by
  ipra_rw [h] using [subst_conjugate]

private theorem conj_mul_reassoc {p N LG P U L PG : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] conjugate p N LG PG (conjugate p N P L U) ≐
      mul p N N N (mul p N N N (mul p N N N LG P) U) (mul p N N N L PG) := by
  unfold conjugate
  have h1' := mul_eq p N N N
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
      N N N N LG (mul p N N N P U) L h1).eqSymm (.eqRefl PG)
  have h2' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
    N N N N (mul p N N N LG (mul p N N N P U)) L PG h1
  have h3' := mul_eq p N N N
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
      N N N N LG P U h1).eqSymm (.eqRefl (mul p N N N L PG))
  exact h1'.eqTrans (h2'.eqTrans h3')

private theorem mul_congr_dims {p d d' A B : PTm n} (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] mul p d d d A B ≐ mul p d' d' d' A B := by
  ipra_rw [hd] using [subst_mul]

private theorem isMaskedBlockUpper_congr_mat {w M : PTm 2} {p k x zM A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B)
    (hA : Γ ⊢[PRAAx] MaskedBlockTriangular.isMaskedBlockUpper w M p k x zM A) :
    Γ ⊢[PRAAx] MaskedBlockTriangular.isMaskedBlockUpper w M p k x zM B := by
  ipra_rw [h.eqSymm] using [subst_isMaskedBlockUpper]
  exact hA

private theorem colVec_congr_mat {p N M₁ M₂ j : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] colVec p N M₁ j ≐ colVec p N M₂ j := by
  ipra_rw [h] using [subst_colVec]

private theorem inst2_congr_left {body : PTm 2} {a₁ a₂ b : PTm n} (h : Γ ⊢[PRAAx] a₁ ≐ a₂) :
    Γ ⊢[PRAAx] inst2 body a₁ b ≐ inst2 body a₂ b := by
  ipra_rw [h] using [subst_inst2]

private theorem horizontal_congr_left {p N k B₁ B₂ C : PTm n} (h : Γ ⊢[PRAAx] B₁ ≐ B₂) :
    Γ ⊢[PRAAx] horizontal p N k B₁ C ≐ horizontal p N k B₂ C := by
  ipra_rw [h] using [subst_horizontal]

private theorem colVec_mul_eq_rect {p N d k A P c : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] lt c k) :
    Γ ⊢[PRAAx] colVec p N (mul p N d k A P) c ≐ mul p N d one A (colVec p d P c) := by
  refine ext hp (colVec_lt p N _ c hp) (mul_lt N d one A _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj, hr] with [hp, hc] using [subst_entry, subst_colVec, subst_mul]
  have hj0 := Order.eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_colVec, subst_mul]
  let p' := Syn.shift (Syn.shift p)
  let N' := Syn.shift (Syn.shift N)
  let d' := Syn.shift (Syn.shift d)
  let A' := Syn.shift (Syn.shift A)
  let P' := Syn.shift (Syn.shift P)
  let c' := Syn.shift (Syn.shift c)
  let r : PTm (n + 2) := var 0
  have hL := (entry_colVec_eq hp hr).eqTrans (mul_at d' A' P' hp hr hc)
  have hR := mul_at d' A' (colVec p' d' P' c') hp hr Order.zero_lt_one
  refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
  unfold dot
  refine congrAp2 remF ?_ (.eqRefl p')
  refine LeanProofs.IPRA.sum_congr_bounded factor factor _ _ d' ?_
  ipra_enter [hs] with [hp, hr] using [subst_inst2]
  let p'' := Syn.shift p'
  let N'' := Syn.shift N'
  let d'' := Syn.shift d'
  let A'' := Syn.shift A'
  let P'' := Syn.shift P'
  let c'' := Syn.shift c'
  let r' := Syn.shift r
  let s : PTm (n + 3) := var 0
  exact (factor_at p'' N'' d'' A'' P'' r' c'' s).eqTrans
    ((congrMul (.eqRefl _)
      (entry_colVec_eq (p := p'') (N := d'') (M := P'') (r := s) (c := c'') hp hs).eqSymm).eqTrans
      (factor_at p'' N'' d'' A'' (colVec p'' d'' P'' c'') r' zero s).eqSymm)

private theorem rem_zero_of_sum_zero {f : PTm 2} {p m x : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) m x) p ≐ zero := by
  have hind : ∀ (m₀ : PTm n), Γ ⊢[PRAAx] le m₀ m ⟶
      rem (ap2 (sumF f) m₀ x) p ≐ zero := fun m₀ => by
    ipra_induct m₀ using [subst_le, subst_rem_local, subst_ap2]
    · refine .impI ?_
      have hs0 := sum_zero (Γ := le zero m :: Γ) f x
      ipra_rw [hs0] using [subst_rem_local]
      exact rem_zero p
    · refine .impI ?_
      let k : PTm (n + 1) := var 0
      let m1 := Syn.shift m; let x1 := Syn.shift x; let p1 := Syn.shift p
      let Δ1 := le (succ k) m1 :: (le k m1 ⟶ rem (ap2 (sumF f) k x1) p1 ≐ zero) ::
        List.map Fm.shift Γ
      have hsucc : Δ1 ⊢[PRAAx] le (succ k) m1 := Prf.hyp0
      have hih : Δ1 ⊢[PRAAx] rem (ap2 (sumF f) k x1) p1 ≐ zero :=
        Prf.hyp1.impE (le_trans (le_succ_self k) hsucc)
      have hfk : Δ1 ⊢[PRAAx] rem (inst2 f k x1) p1 ≐ zero := by
        have hz' := ((hz.subst (fun i => var i.succ)).wk (ψ := le k m1 ⟶ rem (ap2 (sumF f) k x1) p1 ≐ zero)).wk (ψ := le (succ k) m1)
        have h1' := Prf.allE k hz'
        have heq_m : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift m)) = m1 := by
          change Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ))
            (Syn.subst (fun i : Fin n => var i.succ) m)) = m1
          rw [subst_up_shift_raw, subst_inst_shift_raw]; rfl
        have heq_x : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift x)) = x1 := by
          change Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ))
            (Syn.subst (fun i : Fin n => var i.succ) x)) = x1
          rw [subst_up_shift_raw, subst_inst_shift_raw]; rfl
        have heq_p : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift p)) = p1 := by
          change Syn.subst (Syn.inst k) (Syn.subst (Syn.up (fun i : Fin n => var i.succ))
            (Syn.subst (fun i : Fin n => var i.succ) p)) = p1
          rw [subst_up_shift_raw, subst_inst_shift_raw]; rfl
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rem_local, subst_inst2,
          Syn.subst_var, Syn.up_zero, Syn.inst_zero, heq_m, heq_x, heq_p,
          ConciseIPRA.PTm.subst_zero] at h1'
        exact h1'.impE hsucc
      have hsum_eq : Δ1 ⊢[PRAAx] ap2 (sumF f) (succ k) x1 ≐
          ap2 (sumF f) k x1 + inst2 f k x1 :=
        sum_succ f k x1
      have hrem1 : Δ1 ⊢[PRAAx] rem (ap2 (sumF f) (succ k) x1) p1 ≐
          rem (ap2 (sumF f) k x1 + inst2 f k x1) p1 := by
        ipra_rw [hsum_eq] using [subst_rem_local]
      have h1_sh : Δ1 ⊢[PRAAx] le one p1 := by
        have h' := (h1.subst (fun i => var i.succ)).wk (ψ := le k m1 ⟶ rem (ap2 (sumF f) k x1) p1 ≐ zero)
        have h'' := h'.wk (ψ := le (succ k) m1)
        simp only [subst_le, subst_one_local] at h''
        exact h''
      have hp1_pos : Δ1 ⊢[PRAAx] p1 ≐ succ (pred p1) := pos_of_le_one h1_sh
      have hrem2 := LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_add_rems
        (ap2 (sumF f) k x1) (inst2 f k x1) hp1_pos
      have hrem3 : Δ1 ⊢[PRAAx] rem (rem (ap2 (sumF f) k x1) p1 + rem (inst2 f k x1) p1) p1 ≐
          rem (zero + zero) p1 := by
        ipra_rw [hih, hfk] using [subst_rem_local, PTm.subst_add]
      have hrem4 : Δ1 ⊢[PRAAx] rem (zero + zero) p1 ≐ zero := by
        ipra_rw [add_zero zero] using [subst_rem_local]
        exact rem_zero p1
      exact hrem1.eqTrans (hrem2.eqTrans (hrem3.eqTrans hrem4))
  exact (hind m).impE (le_refl m)

private theorem eqb_add_left_cancel (a b c : PTm n) :
    Γ ⊢[PRAAx] eqb (a + b) (a + c) ≐ eqb b c := by
  refine .orE (eq_or_ne b c) ?_ ?_
  · have hbc : (b ≐ c) :: Γ ⊢[PRAAx] b ≐ c := Prf.hyp0
    exact (eqb_of_eq (congrAdd (.eqRefl a) hbc)).eqTrans (eqb_of_eq hbc).eqSymm
  · have hne : neg (b ≐ c) :: Γ ⊢[PRAAx] neg (b ≐ c) := Prf.hyp0
    have hne' : neg (b ≐ c) :: Γ ⊢[PRAAx] neg (a + b ≐ a + c) :=
      .impI (hne.wk.impE (add_left_cancel Prf.hyp0))
    exact (eqb_of_ne hne').eqTrans (eqb_of_ne hne).eqSymm

private theorem fst_fst_fst_pair {a b c d : PTm n} :
    Γ ⊢[PRAAx] fstT (fstT (fstT (pairT (pairT (pairT a b) c) d))) ≐ a :=
  (fst_congr (fst_congr (fst_pair _ d))).eqTrans ((fst_congr (fst_pair _ c)).eqTrans (fst_pair a b))

private theorem snd_fst_fst_pair {a b c d : PTm n} :
    Γ ⊢[PRAAx] sndT (fstT (fstT (pairT (pairT (pairT a b) c) d))) ≐ b :=
  (snd_congr (fst_congr (fst_pair _ d))).eqTrans ((snd_congr (fst_pair _ c)).eqTrans (snd_pair a b))

private theorem fst_snd_fst_pair {a b c d : PTm n} :
    Γ ⊢[PRAAx] fstT (sndT (fstT (pairT (pairT a (pairT b c)) d))) ≐ b :=
  (fst_congr (snd_congr (fst_pair _ d))).eqTrans ((fst_congr (snd_pair a _)).eqTrans (fst_pair b c))

private theorem snd_snd_fst_pair {a b c d : PTm n} :
    Γ ⊢[PRAAx] sndT (sndT (fstT (pairT (pairT a (pairT b c)) d))) ≐ c :=
  (snd_congr (snd_congr (fst_pair _ d))).eqTrans ((snd_congr (snd_pair a _)).eqTrans (snd_pair b c))

/-! ## Public definitions -/

/-- Width `dim(F_{i+1}) ∸ dim(F_i)` of the `i`-th step of flag `F`. -/
def flagStepWidthVal (F : PTm 2) (p N z i : PTm n) : PTm n :=
  inst2 (flagStepWidth F) i (flagData p N z)

@[simp] theorem subst_flagStepWidthVal {k : ℕ} (σ : Fin n → PTm k)
    (F : PTm 2) (p N z i : PTm n) :
    Syn.subst σ (flagStepWidthVal F p N z i) =
      flagStepWidthVal F (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ z) (Syn.subst σ i) := by
  simp only [flagStepWidthVal, subst_inst2, subst_flagData]

/-- The `i`-th diagonal block of `A` written in the flag basis `flagBasisIter F p N z s`. -/
def flagDiagBlock (F : PTm 2) (p N s z i A : PTm n) : PTm n :=
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  let a := compSum (flagStepWidth F) i (flagData p N z)
  let w := flagStepWidthVal F p N z i
  let b := monus N (a + w)
  diagBlock p N a w b (conjugate p N L P A)

@[simp] theorem subst_flagDiagBlock {k : ℕ} (σ : Fin n → PTm k)
    (F : PTm 2) (p N s z i A : PTm n) :
    Syn.subst σ (flagDiagBlock F p N s z i A) =
      flagDiagBlock F (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ s)
        (Syn.subst σ z) (Syn.subst σ i) (Syn.subst σ A) := by
  simp only [flagDiagBlock, subst_diagBlock, subst_conjugate, subst_frameInverse,
    subst_sndT, subst_flagBasisIter, subst_compSum_local, subst_flagStepWidthVal,
    subst_flagData, PTm.subst_monus, PTm.subst_add]

private theorem congr_flagDiagBlock {F : PTm 2} {p N r zF i A₁ A₂ : PTm n}
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] flagDiagBlock F p N r zF i A₁ ≐ flagDiagBlock F p N r zF i A₂ := by
  ipra_rw [hA] using [subst_flagDiagBlock]

/-- Signed body skipping index `skip`: returns `1` when `k = skip` and `f(k, x)` otherwise,
under parameter `pairT skip x`. -/
def skipFactorZB (f : ZB) : ZB :=
  let skip := fstT (var 1)
  let x := sndT (var 1)
  let eqF := monus one (monus (var 0) skip + monus skip (var 0))
  let neF := monus one eqF
  ⟨eqF + neF * inst2 f.pos (var 0) x, neF * inst2 f.neg (var 0) x⟩

/-- Packed parameter `⟨⟨⟨p, N⟩, ⟨r, zF⟩⟩, ⟨A, zD⟩⟩` for `flagStepPrimaryZB`. -/
def flagPrimaryProdData (p N r zF A zD : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r zF)) (pairT A zD)

ipra_subst flagPrimaryProdData

/-- Signed body evaluating `primaryValue p w_i d_i H_i (flagDiagBlock F p N r zF i A)`
where `⟨d_i, H_i⟩ = inst2 dH i zD`, under parameter `flagPrimaryProdData p N r zF A zD`. -/
def flagStepPrimaryZB (F dH : PTm 2) : ZB :=
  let x := var 1
  let p := fstT (fstT (fstT x))
  let N := sndT (fstT (fstT x))
  let r := fstT (sndT (fstT x))
  let zF := sndT (sndT (fstT x))
  let A := fstT (sndT x)
  let zD := sndT (sndT x)
  let i := var 0
  let w := flagStepWidthVal F p N zF i
  let dHi := inst2 dH i zD
  let M := flagDiagBlock F p N r zF i A
  let v := primaryValue p w (fstT dHi) (sndT dHi) M
  ⟨v.pos, v.neg⟩

/-- Product `∏_{i < r} primaryValue p w_i d_i H_i (flagDiagBlock F p N r zF i A)`. -/
def flagPrimaryProd (F dH : PTm 2) (p N r zF A zD : PTm n) : ZT n :=
  zprod (flagStepPrimaryZB F dH) r (flagPrimaryProdData p N r zF A zD)

@[simp] theorem subst_flagPrimaryProd {k : ℕ} (σ : Fin n → PTm k)
    (F dH : PTm 2) (p N r zF A zD : PTm n) :
    (flagPrimaryProd F dH p N r zF A zD).subst σ =
      flagPrimaryProd F dH (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ zF) (Syn.subst σ A) (Syn.subst σ zD) := by
  simp only [flagPrimaryProd, subst_zprod, subst_flagPrimaryProdData]

/-- Packed parameter `⟨⟨⟨⟨p, N⟩, ⟨r, zF⟩⟩, ⟨s, zG⟩⟩, ⟨zDF, zDG⟩⟩` for `twoFlagPrimaryPairZB`. -/
def twoFlagPrimaryPairData (p N r zF s zG zDF zDG : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT p N) (pairT r zF)) (pairT s zG)) (pairT zDF zDG)

ipra_subst twoFlagPrimaryPairData

/-- Signed body evaluating
`(∏_{i < r} primary_{dF_i, HF_i}(flagDiagBlock F ... i A)) *
 (∏_{j < s} primary_{dG_j, HG_j}(flagDiagBlock G ... j A))`
as a function of `A` (`var 0`) under parameter `twoFlagPrimaryPairData`. -/
def twoFlagPrimaryPairZB (F G dHF dHG : PTm 2) : ZB :=
  let A := var 0
  let z := var 1
  let p := fstT (fstT (fstT (fstT z)))
  let N := sndT (fstT (fstT (fstT z)))
  let r := fstT (sndT (fstT (fstT z)))
  let zF := sndT (sndT (fstT (fstT z)))
  let s := fstT (sndT (fstT z))
  let zG := sndT (sndT (fstT z))
  let zDF := fstT (sndT z)
  let zDG := sndT (sndT z)
  let v := flagPrimaryProd F dHF p N r zF A zDF * flagPrimaryProd G dHG p N s zG A zDG
  ⟨v.pos, v.neg⟩

/-- Signed body evaluating the `F`-product with index `skip` omitted, times the full `G`-product,
under parameter `pairT skip (twoFlagPrimaryPairData p N r zF s zG zDF zDG)`. -/
def twoFlagSkipProdZB (F G dHF dHG : PTm 2) : ZB :=
  let A := var 0
  let skip := fstT (var 1)
  let z := sndT (var 1)
  let p := fstT (fstT (fstT (fstT z)))
  let N := sndT (fstT (fstT (fstT z)))
  let r := fstT (sndT (fstT (fstT z)))
  let zF := sndT (sndT (fstT (fstT z)))
  let s := fstT (sndT (fstT z))
  let zG := sndT (sndT (fstT z))
  let zDF := fstT (sndT z)
  let zDG := sndT (sndT z)
  let pFskip := zprod (skipFactorZB (flagStepPrimaryZB F dHF)) r
    (pairT skip (flagPrimaryProdData p N r zF A zDF))
  let pG := flagPrimaryProd G dHG p N s zG A zDG
  let v := pFskip * pG
  ⟨v.pos, v.neg⟩

/-! ## Private evaluation helpers for `skipFactorZB`, `flagStepPrimaryZB`, and `twoFlagPrimaryPairZB` -/

private theorem zb_val_mk_eq (pbody nbody : PTm 2) (k x : PTm n) :
    (ZB.mk pbody nbody).val k x =
      ⟨Syn.subst ![k, x] pbody, Syn.subst ![k, x] nbody⟩ := rfl

private theorem skipFactorZB_eval (f : ZB) (k skip x : PTm n) :
    (skipFactorZB f).val k (pairT skip x) =
      ⟨monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k) +
         monus one (monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k)) *
           inst2 f.pos k (sndT (pairT skip x)),
       monus one (monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k)) *
         inst2 f.neg k (sndT (pairT skip x))⟩ := by
  unfold skipFactorZB
  rw [zb_val_mk_eq]
  simp only [PTm.subst_monus, PTm.subst_add, PTm.subst_mul, subst_one_local,
    subst_fstT, subst_sndT, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem skipFactorZB_eq (f : ZB) {k skip x : PTm n} (h : Γ ⊢[PRAAx] k ≐ skip) :
    Γ ⊢[PRAAx] ZT.eq ((skipFactorZB f).val k (pairT skip x)) (ZT.ofNat one) := by
  rw [skipFactorZB_eval]
  have hf : Γ ⊢[PRAAx] fstT (pairT skip x) ≐ skip := fst_pair skip x
  have hd : Γ ⊢[PRAAx] monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k ≐ zero := by
    ipra_rw [hf, h] using [PTm.subst_add, PTm.subst_monus]
    exact (congrAdd (monus_self skip) (monus_self skip)).eqTrans (add_zero zero)
  have heqF : Γ ⊢[PRAAx]
      monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k) ≐ one := by
    ipra_rw [hd] using [PTm.subst_monus]
    exact monus_zero one
  have hneF : Γ ⊢[PRAAx]
      monus one (monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k)) ≐ zero := by
    ipra_rw [heqF] using [PTm.subst_monus]
    exact monus_self one
  apply ZT.derive
  simp only [ZT.toZ, ZT.ofNat, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul,
    LeanProofs.IPRA.Q.mk_zero, map_add, map_mul, map_zero,
    natEq heqF, natEq hneF]
  ring

private theorem skipFactorZB_ne (f : ZB) {k skip x : PTm n} (h : Γ ⊢[PRAAx] neg (k ≐ skip)) :
    Γ ⊢[PRAAx] ZT.eq ((skipFactorZB f).val k (pairT skip x)) (f.val k x) := by
  rw [skipFactorZB_eval]
  have hf : Γ ⊢[PRAAx] fstT (pairT skip x) ≐ skip := fst_pair skip x
  have hs : Γ ⊢[PRAAx] sndT (pairT skip x) ≐ x := snd_pair skip x
  have hpos_d : Γ ⊢[PRAAx] le one (monus k skip + monus skip k) := by
    refine .orE (lt_or_le k skip) ?_ ?_
    · exact le_trans (Common.one_le_monus_of_lt k skip Prf.hyp0) (le_add_left (monus skip k) (monus k skip))
    · have hlt : le skip k :: Γ ⊢[PRAAx] lt skip k :=
        .orE (eq_or_lt_of_le_local Prf.hyp0) (.botE _ (h.wk.wk.impE Prf.hyp0.eqSymm)) Prf.hyp0
      exact le_trans (Common.one_le_monus_of_lt skip k hlt) (le_add_right (monus k skip) (monus skip k))
  have heqF : Γ ⊢[PRAAx]
      monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k) ≐ zero := by
    ipra_rw [hf] using [PTm.subst_monus, PTm.subst_add]
    exact hpos_d
  have hneF : Γ ⊢[PRAAx]
      monus one (monus one (monus k (fstT (pairT skip x)) + monus (fstT (pairT skip x)) k)) ≐ one := by
    ipra_rw [heqF] using [PTm.subst_monus]
    exact monus_zero one
  have hfp : Γ ⊢[PRAAx] inst2 f.pos k (sndT (pairT skip x)) ≐ inst2 f.pos k x := by
    ipra_rw [hs] using [subst_inst2]
  have hfn : Γ ⊢[PRAAx] inst2 f.neg k (sndT (pairT skip x)) ≐ inst2 f.neg k x := by
    ipra_rw [hs] using [subst_inst2]
  apply ZT.derive
  change _ = ZT.toZ Γ ⟨inst2 f.pos k x, inst2 f.neg k x⟩
  simp only [ZT.toZ, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul,
    LeanProofs.IPRA.Q.mk_zero, map_add, map_mul, map_zero,
    natEq heqF, natEq hneF, natEq hfp, natEq hfn, one, LeanProofs.IPRA.Q.mk_one, map_one]
  ring

private theorem flagStepPrimaryZB_val (F dH : PTm 2) (p N r zF A zD i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((flagStepPrimaryZB F dH).val i (flagPrimaryProdData p N r zF A zD))
      (primaryValue p (flagStepWidthVal F p N zF i)
        (fstT (inst2 dH i zD)) (sndT (inst2 dH i zD))
        (flagDiagBlock F p N r zF i A)) := by
  let x := flagPrimaryProdData p N r zF A zD
  have hev : (flagStepPrimaryZB F dH).val i x =
      primaryValue (fstT (fstT (fstT x))) (flagStepWidthVal F (fstT (fstT (fstT x)))
          (sndT (fstT (fstT x))) (sndT (sndT (fstT x))) i)
        (fstT (inst2 dH i (sndT (sndT x)))) (sndT (inst2 dH i (sndT (sndT x))))
        (flagDiagBlock F (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
          (fstT (sndT (fstT x))) (sndT (sndT (fstT x))) i (fstT (sndT x))) := by
    unfold flagStepPrimaryZB
    rw [zb_val_mk_eq]
    have hs := subst_primaryValue ![i, x]
      (fstT (fstT (fstT (var 1))))
      (flagStepWidthVal F (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (sndT (sndT (fstT (var 1)))) (var 0))
      (fstT (inst2 dH (var 0) (sndT (sndT (var 1)))))
      (sndT (inst2 dH (var 0) (sndT (sndT (var 1)))))
      (flagDiagBlock F (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (var 0) (fstT (sndT (var 1))))
    simp only [subst_flagStepWidthVal, subst_flagDiagBlock, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    exact hs
  rw [hev]
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT x)) ≐ p := fst_fst_fst_pair
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT x)) ≐ N := snd_fst_fst_pair
  have hr : Γ ⊢[PRAAx] fstT (sndT (fstT x)) ≐ r := fst_snd_fst_pair
  have hzF : Γ ⊢[PRAAx] sndT (sndT (fstT x)) ≐ zF := snd_snd_fst_pair
  have hA : Γ ⊢[PRAAx] fstT (sndT x) ≐ A := (fst_congr (snd_pair _ _)).eqTrans (fst_pair A zD)
  have hzD : Γ ⊢[PRAAx] sndT (sndT x) ≐ zD := (snd_congr (snd_pair _ _)).eqTrans (snd_pair A zD)
  have hw : Γ ⊢[PRAAx] flagStepWidthVal F (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
      (sndT (sndT (fstT x))) i ≐ flagStepWidthVal F p N zF i := by
    ipra_rw [hp, hN, hzF] using [subst_flagStepWidthVal]
  have hd : Γ ⊢[PRAAx] fstT (inst2 dH i (sndT (sndT x))) ≐ fstT (inst2 dH i zD) := by
    ipra_rw [hzD] using [subst_fstT, subst_inst2]
  have hH : Γ ⊢[PRAAx] sndT (inst2 dH i (sndT (sndT x))) ≐ sndT (inst2 dH i zD) := by
    ipra_rw [hzD] using [subst_sndT, subst_inst2]
  have hM : Γ ⊢[PRAAx] flagDiagBlock F (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
      (fstT (sndT (fstT x))) (sndT (sndT (fstT x))) i (fstT (sndT x)) ≐
      flagDiagBlock F p N r zF i A := by
    ipra_rw [hp, hN, hr, hzF, hA] using [subst_flagDiagBlock]
  exact primaryValue_congr_all hp hw hd hH hM

private theorem twoFlagPrimaryPairZB_val (F G dHF dHG : PTm 2)
    (p N r zF s zG zDF zDG A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((twoFlagPrimaryPairZB F G dHF dHG).val A (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
      (flagPrimaryProd F dHF p N r zF A zDF * flagPrimaryProd G dHG p N s zG A zDG) := by
  let z := twoFlagPrimaryPairData p N r zF s zG zDF zDG
  have hev : (twoFlagPrimaryPairZB F G dHF dHG).val A z =
      flagPrimaryProd F dHF (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z)))) A (fstT (sndT z)) *
      flagPrimaryProd G dHG (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) A (sndT (sndT z)) := by
    unfold twoFlagPrimaryPairZB
    rw [zb_val_mk_eq]
    have hs := @ZT.subst_mul _ _ ![A, z]
      (flagPrimaryProd F dHF (fstT (fstT (fstT (fstT (var 1))))) (sndT (fstT (fstT (fstT (var 1)))))
        (fstT (sndT (fstT (fstT (var 1))))) (sndT (sndT (fstT (fstT (var 1))))) (var 0) (fstT (sndT (var 1))))
      (flagPrimaryProd G dHG (fstT (fstT (fstT (fstT (var 1))))) (sndT (fstT (fstT (fstT (var 1)))))
        (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (var 0) (sndT (sndT (var 1))))
    simp only [subst_flagPrimaryProd, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    exact hs
  rw [hev]
  have hf : Γ ⊢[PRAAx] fstT z ≐ pairT (pairT (pairT p N) (pairT r zF)) (pairT s zG) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT (fstT z))) ≐ p :=
    (fst_congr (fst_congr (fst_congr hf))).eqTrans fst_fst_fst_pair
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT (fstT z))) ≐ N :=
    (snd_congr (fst_congr (fst_congr hf))).eqTrans snd_fst_fst_pair
  have hr : Γ ⊢[PRAAx] fstT (sndT (fstT (fstT z))) ≐ r :=
    (fst_congr (snd_congr (fst_congr hf))).eqTrans fst_snd_fst_pair
  have hzF : Γ ⊢[PRAAx] sndT (sndT (fstT (fstT z))) ≐ zF :=
    (snd_congr (snd_congr (fst_congr hf))).eqTrans snd_snd_fst_pair
  have hs : Γ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ s :=
    (fst_congr (snd_congr hf)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair s zG))
  have hzG : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ zG :=
    (snd_congr (snd_congr hf)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair s zG))
  have hzDF : Γ ⊢[PRAAx] fstT (sndT z) ≐ zDF := (fst_congr (snd_pair _ _)).eqTrans (fst_pair zDF zDG)
  have hzDG : Γ ⊢[PRAAx] sndT (sndT z) ≐ zDG := (snd_congr (snd_pair _ _)).eqTrans (snd_pair zDF zDG)
  have h1 : Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd F dHF (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z)))) A (fstT (sndT z)))
      (flagPrimaryProd F dHF p N r zF A zDF) := by
    ipra_rw [hp, hN, hr, hzF, hzDF] using [ZT.subst_eq, subst_flagPrimaryProd]
    exact zt_eq_refl
  have h2 : Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd G dHG (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) A (sndT (sndT z)))
      (flagPrimaryProd G dHG p N s zG A zDG) := by
    ipra_rw [hp, hN, hs, hzG, hzDG] using [ZT.subst_eq, subst_flagPrimaryProd]
    exact zt_eq_refl
  exact zt_mul_congr h1 h2

private theorem twoFlagSkipProdZB_val (F G dHF dHG : PTm 2)
    (p N r zF s zG zDF zDG skip A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((twoFlagSkipProdZB F G dHF dHG).val A
        (pairT skip (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) r
          (pairT skip (flagPrimaryProdData p N r zF A zDF)) *
        flagPrimaryProd G dHG p N s zG A zDG) := by
  let z := twoFlagPrimaryPairData p N r zF s zG zDF zDG
  let w := pairT skip z
  have hev : (twoFlagSkipProdZB F G dHF dHG).val A w =
      zprod (skipFactorZB (flagStepPrimaryZB F dHF)) (fstT (sndT (fstT (fstT (sndT w)))))
        (pairT (fstT w) (flagPrimaryProdData (fstT (fstT (fstT (fstT (sndT w)))))
          (sndT (fstT (fstT (fstT (sndT w))))) (fstT (sndT (fstT (fstT (sndT w)))))
          (sndT (sndT (fstT (fstT (sndT w))))) A (fstT (sndT (sndT w))))) *
      flagPrimaryProd G dHG (fstT (fstT (fstT (fstT (sndT w)))))
        (sndT (fstT (fstT (fstT (sndT w))))) (fstT (sndT (fstT (sndT w))))
        (sndT (sndT (fstT (sndT w)))) A (sndT (sndT (sndT w))) := by
    unfold twoFlagSkipProdZB
    rw [zb_val_mk_eq]
    have hs := @ZT.subst_mul _ _ ![A, w]
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) (fstT (sndT (fstT (fstT (sndT (var 1))))))
        (pairT (fstT (var 1)) (flagPrimaryProdData (fstT (fstT (fstT (fstT (sndT (var 1))))))
          (sndT (fstT (fstT (fstT (sndT (var 1)))))) (fstT (sndT (fstT (fstT (sndT (var 1))))))
          (sndT (sndT (fstT (fstT (sndT (var 1)))))) (var 0) (fstT (sndT (sndT (var 1)))))))
      (flagPrimaryProd G dHG (fstT (fstT (fstT (fstT (sndT (var 1))))))
        (sndT (fstT (fstT (fstT (sndT (var 1)))))) (fstT (sndT (fstT (sndT (var 1)))))
        (sndT (sndT (fstT (sndT (var 1))))) (var 0) (sndT (sndT (sndT (var 1)))))
    simp only [subst_zprod, subst_pairT, subst_flagPrimaryProdData, subst_flagPrimaryProd,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    exact hs
  rw [hev]
  have hsk : Γ ⊢[PRAAx] fstT w ≐ skip := fst_pair skip z
  have hf : Γ ⊢[PRAAx] fstT (sndT w) ≐ pairT (pairT (pairT p N) (pairT r zF)) (pairT s zG) :=
    (fst_congr (snd_pair skip z)).eqTrans (fst_pair _ _)
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT (fstT (sndT w)))) ≐ p :=
    (fst_congr (fst_congr (fst_congr hf))).eqTrans fst_fst_fst_pair
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT (fstT (sndT w)))) ≐ N :=
    (snd_congr (fst_congr (fst_congr hf))).eqTrans snd_fst_fst_pair
  have hr : Γ ⊢[PRAAx] fstT (sndT (fstT (fstT (sndT w)))) ≐ r :=
    (fst_congr (snd_congr (fst_congr hf))).eqTrans fst_snd_fst_pair
  have hzF : Γ ⊢[PRAAx] sndT (sndT (fstT (fstT (sndT w)))) ≐ zF :=
    (snd_congr (snd_congr (fst_congr hf))).eqTrans snd_snd_fst_pair
  have hs : Γ ⊢[PRAAx] fstT (sndT (fstT (sndT w))) ≐ s :=
    (fst_congr (snd_congr hf)).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair s zG))
  have hzG : Γ ⊢[PRAAx] sndT (sndT (fstT (sndT w))) ≐ zG :=
    (snd_congr (snd_congr hf)).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair s zG))
  have hzDF : Γ ⊢[PRAAx] fstT (sndT (sndT w)) ≐ zDF :=
    (fst_congr (snd_congr (snd_pair skip z))).eqTrans ((fst_congr (snd_pair _ _)).eqTrans (fst_pair zDF zDG))
  have hzDG : Γ ⊢[PRAAx] sndT (sndT (sndT w)) ≐ zDG :=
    (snd_congr (snd_congr (snd_pair skip z))).eqTrans ((snd_congr (snd_pair _ _)).eqTrans (snd_pair zDF zDG))
  have h1 : Γ ⊢[PRAAx] ZT.eq
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) (fstT (sndT (fstT (fstT (sndT w)))))
        (pairT (fstT w) (flagPrimaryProdData (fstT (fstT (fstT (fstT (sndT w)))))
          (sndT (fstT (fstT (fstT (sndT w))))) (fstT (sndT (fstT (fstT (sndT w)))))
          (sndT (sndT (fstT (fstT (sndT w))))) A (fstT (sndT (sndT w))))))
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) r
        (pairT skip (flagPrimaryProdData p N r zF A zDF))) := by
    ipra_rw [hsk, hp, hN, hr, hzF, hzDF] using [ZT.subst_eq, subst_zprod, subst_pairT, subst_flagPrimaryProdData]
    exact zt_eq_refl
  have h2 : Γ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd G dHG (fstT (fstT (fstT (fstT (sndT w)))))
        (sndT (fstT (fstT (fstT (sndT w))))) (fstT (sndT (fstT (sndT w))))
        (sndT (sndT (fstT (sndT w)))) A (sndT (sndT (sndT w))))
      (flagPrimaryProd G dHG p N s zG A zDG) := by
    ipra_rw [hp, hN, hs, hzG, hzDG] using [ZT.subst_eq, subst_flagPrimaryProd]
    exact zt_eq_refl
  exact zt_mul_congr h1 h2

/-! ## Private flag-step dimension & two-flag block-boundary helpers -/

private theorem flagStep_bounds {F : PTm 2} {p N r zF i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hi : Γ ⊢[PRAAx] lt i r) :
    let a := compSum (flagStepWidth F) i (flagData p N zF)
    let w := flagStepWidthVal F p N zF i
    let b := monus N (a + w)
    Γ ⊢[PRAAx]
      (a ≐ fstT (flagBasisIter F p N zF i)) ⋏
      (a + w ≐ fstT (flagBasisIter F p N zF (succ i))) ⋏
      (le (a + w) N) ⋏
      (N ≐ a + (w + b)) := by
  intro a w b
  have ha_iter : Γ ⊢[PRAAx] a ≐ fstT (flagBasisIter F p N zF i) :=
    compSum_flagStepWidth_eq_iter hp hF (le_of_lt hi)
  have hsucc : Γ ⊢[PRAAx] compSum (flagStepWidth F) (succ i) (flagData p N zF) ≐ a + w :=
    sum_succ (flagStepWidth F) i (flagData p N zF)
  have haw_iter : Γ ⊢[PRAAx] a + w ≐ fstT (flagBasisIter F p N zF (succ i)) :=
    hsucc.eqSymm.eqTrans (compSum_flagStepWidth_eq_iter hp hF hi)
  have htop : Γ ⊢[PRAAx] compSum (flagStepWidth F) r (flagData p N zF) ≐ N :=
    (compSum_flagStepWidth_eq_dim hp hF (le_refl r)).eqTrans (isFlag_dim_top hp hF)
  have hsplit : Γ ⊢[PRAAx] compSum (flagStepWidth F) r (flagData p N zF) ≐
      compSum (flagStepWidth F) (succ i) (flagData p N zF) +
      ap2 (sumF (offB (flagStepWidth F))) (monus r (succ i)) (pairT (succ i) (flagData p N zF)) :=
    sum_split_of_eq (flagStepWidth F) (x := flagData p N zF) (eq_add_of_le hi)
  have hle : Γ ⊢[PRAAx] le (a + w) N :=
    le_congr hsucc (hsplit.eqSymm.eqTrans htop) (le_add_right _ _)
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (w + b) :=
    (eq_add_of_le hle).eqTrans (add_assoc a w b)
  exact .andI ha_iter (.andI haw_iter (.andI hle hN_eq))

private theorem flagBasis_dim_mono {F : PTm 2} {p N r zF j₁ j₂ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (h12 : Γ ⊢[PRAAx] le j₁ j₂) (h2r : Γ ⊢[PRAAx] le j₂ r) :
    Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N zF j₁)) (fstT (flagBasisIter F p N zF j₂)) := by
  have hd1 := compSum_flagStepWidth_eq_iter hp hF (le_trans h12 h2r)
  have hd2 := compSum_flagStepWidth_eq_iter hp hF h2r
  have hsp := sum_split_of_eq (flagStepWidth F) (x := flagData p N zF) (eq_add_of_le h12)
  exact le_congr hd1 (hsp.eqSymm.eqTrans hd2) (le_add_right _ _)

private theorem twoFlag_row_bounds_eq_flagStep {F G : PTm 2} {p N r s zF zG i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hi : Γ ⊢[PRAAx] lt i r) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let w := rowSplitLeft A_tbl i s s zA
    let b := rowSplitPost A_tbl r i s zA
    Γ ⊢[PRAAx]
      (a ≐ compSum (flagStepWidth F) i (flagData p N zF)) ⋏
      (w ≐ flagStepWidthVal F p N zF i) ⋏
      (b ≐ monus N (a + w)) ⋏
      (N ≐ a + (w + b)) := by
  intro A_tbl zA a w b
  let wLex := lexCellWidth A_tbl
  let x := pairT s zA
  have ha_dim : Γ ⊢[PRAAx] a ≐ subspaceDim F p N (pairT i zF) :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (mul_le_mul_right s (le_of_lt hi))).eqTrans
      (twoFlagBasis_row_prefix_spans hp hF hG (le_of_lt hi)).andE₁
  have ha_eq : Γ ⊢[PRAAx] a ≐ compSum (flagStepWidth F) i (flagData p N zF) :=
    ha_dim.eqTrans (compSum_flagStepWidth_eq_dim hp hF (le_of_lt hi)).eqSymm
  have hsp := twoFlag_row_split_sum_eq A_tbl (zA := zA) hi (le_refl s)
  have ht0 : Γ ⊢[PRAAx] rowSplitRight A_tbl i s s zA ≐ zero :=
    (congrAp2 (sumF (offB (lexCellWidth A_tbl))) (monus_self s) (.eqRefl _)).eqTrans (sum_zero _ _)
  have haw_eq1 : Γ ⊢[PRAAx] compSum wLex (succ i * s) x ≐ a + w :=
    hsp.andE₂.andE₁.eqTrans (congrAdd (.eqRefl a) ((congrAdd (.eqRefl w) ht0).eqTrans (add_zero w)))
  have haw_dim : Γ ⊢[PRAAx] a + w ≐ subspaceDim F p N (pairT (succ i) zF) :=
    haw_eq1.eqSymm.eqTrans
      ((compSum_twoFlag_eq_iter hp hF hG hs1 (mul_le_mul_right s hi)).eqTrans
        (twoFlagBasis_row_prefix_spans hp hF hG hi).andE₁)
  have haw_eq2 : Γ ⊢[PRAAx] a + w ≐ compSum (flagStepWidth F) i (flagData p N zF) +
      flagStepWidthVal F p N zF i :=
    haw_dim.eqTrans ((compSum_flagStepWidth_eq_dim hp hF hi).eqSymm.eqTrans
      (sum_succ (flagStepWidth F) i (flagData p N zF)))
  have hw_eq : Γ ⊢[PRAAx] w ≐ flagStepWidthVal F p N zF i :=
    add_left_cancel ((congrAdd ha_eq.eqSymm (.eqRefl w)).eqTrans haw_eq2)
  have htopN : Γ ⊢[PRAAx] compSum wLex (r * s) x ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (w + b) :=
    htopN.eqSymm.eqTrans (hsp.andE₂.andE₂.eqTrans
      (congrAdd (.eqRefl a) (congrAdd ((congrAdd (.eqRefl w) ht0).eqTrans (add_zero w)) (.eqRefl b))))
  have hb_eq : Γ ⊢[PRAAx] b ≐ monus N (a + w) := by
    have h1 : Γ ⊢[PRAAx] (a + w) + b ≐ N := (add_assoc a w b).eqTrans hN_eq.eqSymm
    have h2 : Γ ⊢[PRAAx] monus ((a + w) + b) (a + w) ≐ monus N (a + w) :=
      monus_congr h1 (.eqRefl (a + w))
    exact (monus_add_self_local (a + w) b).eqSymm.eqTrans h2
  exact .andI ha_eq (.andI hw_eq (.andI hb_eq hN_eq))

private theorem flagBasis_spec_at {F : PTm 2} {p N r zF j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hj : Γ ⊢[PRAAx] le j r) :
    let st := flagBasisIter F p N zF j
    let d := fstT st
    let M := sndT st
    let M_r := sndT (flagBasisIter F p N zF r)
    Γ ⊢[PRAAx]
      (d ≐ subspaceDim F p N (pairT j zF)) ⋏
      lt M (size p N d) ⋏
      (frameTest p N d M ≐ one) ⋏
      colsInSubspace F p N d M (pairT j zF) ⋏
      spansSubspace F p N d M (pairT j zF) ⋏
      (rem M_r (size p N d) ≐ M) := by
  have hsp := Prf.allE j (flagBasis_spec hp hF).andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
    subst_fstT, subst_sndT, subst_subspaceDim, subst_size, subst_frameTest,
    subst_colsInSubspace, subst_spansSubspace, subst_rem_local, subst_pairT,
    subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hsp
  exact hsp.impE hj

private theorem flagBasis_prefix_col_in_subspace {F : PTm 2} {p N r zF j c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hj : Γ ⊢[PRAAx] le j r) (hc : Γ ⊢[PRAAx] lt c (fstT (flagBasisIter F p N zF j))) :
    Γ ⊢[PRAAx] neg (inst2 F (colVec p N (sndT (flagBasisIter F p N zF r)) c) (pairT j zF) ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hspj := flagBasis_spec_at hp hF hj
  have hcols := hspj.andE₂.andE₂.andE₂.andE₁
  have hpref := hspj.andE₂.andE₂.andE₂.andE₂.andE₂
  have hcol_eq : Γ ⊢[PRAAx] colVec p N (sndT (flagBasisIter F p N zF r)) c ≐
      colVec p N (sndT (flagBasisIter F p N zF j)) c := by
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (d := fstT (flagBasisIter F p N zF j)) (sndT (flagBasisIter F p N zF r))
      (pw_one_le h1 N) hc
    exact hdp.eqSymm.eqTrans (colVec_congr_mat hpref)
  have hmem := Prf.allE c hcols
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
    subst_colVec, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at hmem
  have hmemj := hmem.impE hc
  refine .impI ?_
  have hz : (inst2 F (colVec p N (sndT (flagBasisIter F p N zF r)) c) (pairT j zF) ≐ zero) :: Γ ⊢[PRAAx]
      inst2 F (colVec p N (sndT (flagBasisIter F p N zF r)) c) (pairT j zF) ≐ zero := Prf.hyp0
  have hz' : (inst2 F (colVec p N (sndT (flagBasisIter F p N zF r)) c) (pairT j zF) ≐ zero) :: Γ ⊢[PRAAx]
      inst2 F (colVec p N (sndT (flagBasisIter F p N zF j)) c) (pairT j zF) ≐ zero :=
    (inst2_congr_left hcol_eq.wk).eqSymm.eqTrans hz
  exact hmemj.wk.impE hz'

private theorem twoFlag_prefix_col_in_F {F G : PTm 2} {p N r s zF zG j c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] le j r)
    (hc : Γ ⊢[PRAAx] lt c (fstT (flagBasisIter F p N zF j))) :
    Γ ⊢[PRAAx] neg (inst2 F (colVec p N (twoFlagBasis F G p N r s zF zG) c) (pairT j zF) ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hpre := twoFlagBasis_row_prefix_spans hp hF hG hj
  have hd_eq : Γ ⊢[PRAAx] fstT (twoFlagBasisIter F G p N s zF zG (j * s)) ≐
      fstT (flagBasisIter F p N zF j) :=
    hpre.andE₁.eqTrans (flagBasis_spec_at hp hF hj).andE₁.eqSymm
  have hc' : Γ ⊢[PRAAx] lt c (fstT (twoFlagBasisIter F G p N s zF zG (j * s))) :=
    lt_congr (.eqRefl c) hd_eq.eqSymm hc
  have hcol_eq : Γ ⊢[PRAAx] colVec p N (twoFlagBasis F G p N r s zF zG) c ≐
      colVec p N (sndT (twoFlagBasisIter F G p N s zF zG (j * s))) c := by
    have hdp := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix
      (d := fstT (twoFlagBasisIter F G p N s zF zG (j * s)))
      (twoFlagBasis F G p N r s zF zG) (pw_one_le h1 N) hc'
    exact hdp.eqSymm.eqTrans (colVec_congr_mat hpre.andE₂.andE₂.andE₂.andE₂)
  let M := sndT (twoFlagBasisIter F G p N s zF zG (j * s))
  let d := fstT (twoFlagBasisIter F G p N s zF zG (j * s))
  have hM_lt : Γ ⊢[PRAAx] lt M (size p N d) := hpre.andE₂.andE₁
  have hft : Γ ⊢[PRAAx] frameTest p N d M ≐ one := hpre.andE₂.andE₂.andE₁
  have hv_lt : Γ ⊢[PRAAx] lt (colVec p N M c) (size p N one) := colVec_lt p N M c h1
  have hin : Γ ⊢[PRAAx] inFrameSpan p N d M (colVec p N M c) := by
    have hmul : Γ ⊢[PRAAx] mul p N d one M (colVec p d (unit p d) c) ≐ colVec p N M c :=
      (colVec_mul_eq_rect (p := p) (N := N) (d := d) (k := d) (A := M) (P := unit p d) h1 hc').eqSymm.eqTrans
        (colVec_congr_mat (mul_unit hp.andE₁ hM_lt))
    exact (inFrameSpan_iff_coord hp.andE₁ hM_lt hft hv_lt).mpr
      ⟨colVec p d (unit p d) c, colVec_lt p d (unit p d) c h1, hmul⟩
  have hmem := (spansSubspace_iff hpre.andE₂.andE₂.andE₂.andE₁ hv_lt).mpr hin
  refine .impI ?_
  have hz : (inst2 F (colVec p N (twoFlagBasis F G p N r s zF zG) c) (pairT j zF) ≐ zero) :: Γ ⊢[PRAAx]
      inst2 F (colVec p N M c) (pairT j zF) ≐ zero :=
    (inst2_congr_left hcol_eq.wk).eqSymm.eqTrans Prf.hyp0
  exact hmem.wk.impE hz

private theorem flagBasis_coord_lower_zero {F : PTm 2} {p N r zF j v row : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hj : Γ ⊢[PRAAx] le j r) (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 F v (pairT j zF) ≐ zero))
    (hrow_ge : Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N zF j)) row)
    (hrow_lt : Γ ⊢[PRAAx] lt row N) :
    let P_F := sndT (flagBasisIter F p N zF r)
    let L_F := frameInverse p N N P_F
    Γ ⊢[PRAAx] entry p N (mul p N N one L_F v) row zero ≐ zero := by
  intro P_F L_F
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hbc := (flagBasis_spec hp hF).andE₂.andE₁
  have hspj := flagBasis_spec_at hp hF hj
  let d := fstT (flagBasisIter F p N zF j)
  let B := sndT (flagBasisIter F p N zF j)
  let C := quo P_F (size p N d)
  have hd_le_N : Γ ⊢[PRAAx] le d N := le_trans hrow_ge (le_of_lt hrow_lt)
  have hspN : Γ ⊢[PRAAx] N ≐ d + monus N d := eq_add_of_le hd_le_N
  have hPF_eq : Γ ⊢[PRAAx] P_F ≐ horizontal p N d B C :=
    (horizontal_parts h1 hspN hbc.andE₁).andE₂.andE₂.eqSymm.eqTrans
      (horizontal_congr_left hspj.andE₂.andE₂.andE₂.andE₂.andE₂)
  have hlow := (coord_lower_zero_iff hp.andE₁ hspN hspj.andE₂.andE₁ hspj.andE₂.andE₂.andE₁
    hspj.andE₂.andE₂.andE₂.andE₂.andE₁ hPF_eq hbc hv).mp hmem
  have hrow_add : Γ ⊢[PRAAx] lt row (d + monus N d) := lt_congr (.eqRefl row) hspN hrow_lt
  have hlo := lowerPart_at h1 hspN (mul_lt N N one L_F v h1) (lt_monus_of_lt_add_local hrow_ge hrow_add) Order.zero_lt_one
  have hz : Γ ⊢[PRAAx] entry p (monus N d) (lowerPart p d (monus N d) one (mul p N N one L_F v))
      (monus row d) zero ≐ zero :=
    (entry_congr_all (.eqRefl p) (.eqRefl _) hlow (.eqRefl _) (.eqRefl zero)).eqTrans entry_zero_mat
  have hr_eq : Γ ⊢[PRAAx] d + monus row d ≐ row := (eq_add_of_le hrow_ge).eqSymm
  exact (entry_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl _) hr_eq.eqSymm (.eqRefl zero)).eqTrans
    (hlo.eqSymm.eqTrans hz)

private theorem colVec_in_inter_of_flag_and_top {F G : PTm 2} {p N s zF zG v j : PTm n}
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hFv : Γ ⊢[PRAAx] neg (inst2 F v (pairT j zF) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (interInd F G) v (pairT (pairT j zF) (pairT s zG)) ≐ zero) := by
  have htop := isFlag_top hG hv
  exact (interInd_ne_zero_iff F G v (pairT j zF) (pairT s zG)).mpr (.andI hFv htop)

private theorem flagBasis_change_low_zero {F G : PTm 2} {p N r s zF zG j row col : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] le j r)
    (hrow_ge : Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N zF j)) row)
    (hrow_lt : Γ ⊢[PRAAx] lt row N)
    (hcol_lt : Γ ⊢[PRAAx] lt col (fstT (flagBasisIter F p N zF j))) :
    let P_F := sndT (flagBasisIter F p N zF r)
    let L_F := frameInverse p N N P_F
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx]
      (entry p N (mul p N N N L_F P) row col ≐ zero) ⋏
      (entry p N (mul p N N N L P_F) row col ≐ zero) := by
  intro P_F L_F P L
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hcol_N : Γ ⊢[PRAAx] lt col N := lt_of_lt_of_le hcol_lt (le_trans hrow_ge (le_of_lt hrow_lt))
  have h1' : Γ ⊢[PRAAx] entry p N (mul p N N N L_F P) row col ≐ zero := by
    have hcv := colVec_mul_eq (p := p) (N := N) (k := N) (A := L_F) (P := P) h1 hcol_N
    have he := entry_colVec_eq (M := mul p N N N L_F P) (c := col) h1 hrow_lt
    have hv_lt := colVec_lt p N P col h1
    have hmem := twoFlag_prefix_col_in_F hp hF hG hj hcol_lt
    have hzero := flagBasis_coord_lower_zero hp hF hj hv_lt hmem hrow_ge hrow_lt
    exact he.eqSymm.eqTrans ((entry_congr_all (.eqRefl p) (.eqRefl N) hcv (.eqRefl row) (.eqRefl zero)).eqTrans hzero)
  have h2' : Γ ⊢[PRAAx] entry p N (mul p N N N L P_F) row col ≐ zero := by
    have hcv := colVec_mul_eq (p := p) (N := N) (k := N) (A := L) (P := P_F) h1 hcol_N
    have he := entry_colVec_eq (M := mul p N N N L P_F) (c := col) h1 hrow_lt
    have hv_lt := colVec_lt p N P_F col h1
    have hmemF := flagBasis_prefix_col_in_subspace hp hF hj hcol_lt
    have hmem := colVec_in_inter_of_flag_and_top hG hv_lt hmemF
    have hcs := colCellIdx_spec hp hF hG hrow_lt
    have hd_pre := (twoFlagBasis_row_prefix_spans hp hF hG hj).andE₁
    have hrow_ge' : Γ ⊢[PRAAx] le (fstT (twoFlagBasisIter F G p N s zF zG (j * s))) row :=
      le_congr ((flagBasis_spec_at hp hF hj).andE₁.eqTrans hd_pre.eqSymm) (.eqRefl row) hrow_ge
    have hs1 : Γ ⊢[PRAAx] le one s := by
      refine .orE (lt_or_le zero s) (succ_le_of_lt_local Prf.hyp0) ?_
      have hs0 : le s zero :: Γ ⊢[PRAAx] s ≐ zero := eq_zero_of_le_zero_local Prf.hyp0
      have hr0 : le s zero :: Γ ⊢[PRAAx] r * s ≐ zero := by
        ipra_rw [hs0] using [PTm.subst_mul]; exact mul_zero r
      have hlt0 : le s zero :: Γ ⊢[PRAAx] lt (colCellIdx F G p N r s zF zG row) zero :=
        lt_congr (.eqRefl _) hr0 hcs.wk.andE₁
      exact lt_zero_absurd _ hlt0
    have hq_ge : Γ ⊢[PRAAx] le j (quo (colCellIdx F G p N r s zF zG row) s) := by
      have hsum_N := (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
        (twoFlagBasis_spec hp hF hG).andE₁
      have hblk := blockOf_twoFlag_eq_colCellIdx hp hF hG hs1 hrow_lt
      have hsum_j : Γ ⊢[PRAAx] rowSplitPre (cellDimBody (twoFlagDimTable F G)) j s (twoFlagData p N zF zG) ≐
          fstT (twoFlagBasisIter F G p N s zF zG (j * s)) :=
        compSum_twoFlag_eq_iter hp hF hG hs1 (mul_le_mul_right s hj)
      have hrow_j : Γ ⊢[PRAAx] le (rowSplitPre (cellDimBody (twoFlagDimTable F G)) j s (twoFlagData p N zF zG)) row :=
        le_congr hsum_j.eqSymm (.eqRefl row) hrow_ge'
      have hpos := pos_of_le_one hs1
      refine .orE (lt_or_le (quo (colCellIdx F G p N r s zF zG row) s) j) ?_ Prf.hyp0
      have hsucc_j : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
          le (succ (quo (colCellIdx F G p N r s zF zG row) s)) j := succ_le_of_lt_local Prf.hyp0
      have hlt_j : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
          lt (colCellIdx F G p N r s zF zG row) (j * s) := by
        have hdk := pair_eta (hpos.wk (ψ := lt (quo (colCellIdx F G p N r s zF zG row) s) j))
          (colCellIdx F G p N r s zF zG row)
        have hrem := rem_lt_of_one_le
          (hs1.wk (ψ := lt (quo (colCellIdx F G p N r s zF zG row) s) j))
          (a := colCellIdx F G p N r s zF zG row)
        have h1s : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
            lt (colCellIdx F G p N r s zF zG row) (succ (quo (colCellIdx F G p N r s zF zG row) s) * s) :=
          lt_congr hdk.eqSymm (succ_mul _ _).eqSymm (Order.add_lt_add_left _ hrem)
        exact lt_of_lt_of_le h1s (mul_le_mul_right s hsucc_j)
      have hle_blk := (blockOf_lt (lexCellWidth (cellDimBody (twoFlagDimTable F G)))
        (lt_congr (.eqRefl row) hsum_N.eqSymm hrow_lt)).andE₂.andE₂
      have hrow_lt_j : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
          lt row (compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G))) (j * s)
            (pairT s (twoFlagData p N zF zG))) := by
        have hmono : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
            le (compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G)))
                (succ (colCellIdx F G p N r s zF zG row)) (pairT s (twoFlagData p N zF zG)))
              (compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G))) (j * s)
                (pairT s (twoFlagData p N zF zG))) := by
          have hs_eq := sum_split_of_eq (lexCellWidth (cellDimBody (twoFlagDimTable F G)))
            (x := pairT s (twoFlagData p N zF zG)) (eq_add_of_le (succ_le_of_lt_local hlt_j))
          exact le_congr (.eqRefl _) hs_eq.eqSymm (le_add_right _ _)
        have hblk_succ : lt (quo (colCellIdx F G p N r s zF zG row) s) j :: Γ ⊢[PRAAx]
            compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G)))
              (succ (blockOf (lexCellWidth (cellDimBody (twoFlagDimTable F G))) (r * s)
                (pairT s (twoFlagData p N zF zG)) row))
              (pairT s (twoFlagData p N zF zG)) ≐
            compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G)))
              (succ (colCellIdx F G p N r s zF zG row))
              (pairT s (twoFlagData p N zF zG)) :=
          congrAp2 (sumF (lexCellWidth (cellDimBody (twoFlagDimTable F G))))
            (congrSucc hblk.wk) (.eqRefl _)
        have hlt_s := lt_congr (.eqRefl row) hblk_succ hle_blk.wk
        exact lt_of_lt_of_le hlt_s hmono
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hrow_lt_j hrow_j.wk))
    have hzero := twoFlag_rect_coord_vanish hp hF hG hj (le_refl s) hv_lt hmem hrow_lt (.orI₁ hq_ge)
    exact he.eqSymm.eqTrans ((entry_congr_all (.eqRefl p) (.eqRefl N) hcv (.eqRefl row) (.eqRefl zero)).eqTrans hzero)
  exact .andI h1' h2'

/-- Flat helper: `(Cinv * M_F)_{row, col} = 0` for `row ≥ d_F(i)` and `col < d_F(i)`. -/
private theorem flagBasis_Cinv_mul_MF_low_zero {F G : PTm 2} {p N r s zF zG i A row col : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hrow_ge : Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N zF i)) row)
    (hrow_lt : Γ ⊢[PRAAx] lt row N)
    (hcol_lt : Γ ⊢[PRAAx] lt col (fstT (flagBasisIter F p N zF i))) :
    let P_F := sndT (flagBasisIter F p N zF r)
    let L_F := frameInverse p N N P_F
    let L := twoFlagBasisInv F G p N r s zF zG
    let Cinv := mul p N N N L P_F
    let MF := conjugate p N L_F P_F A
    Γ ⊢[PRAAx] entry p N (mul p N N N Cinv MF) row col ≐ zero := by
  intro P_F L_F L Cinv MF
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hcol_N : Γ ⊢[PRAAx] lt col N := lt_of_lt_of_le hcol_lt (le_trans hrow_ge (le_of_lt hrow_lt))
  have hma := mul_at N Cinv MF h1 hrow_lt hcol_N
  refine hma.eqTrans (rem_zero_of_sum_zero h1 (.allI (.impI ?_)))
  let k : PTm (n + 1) := var 0
  let Δ := lt k (Syn.shift N) :: List.map Fm.shift Γ
  have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ.subst (fun t => var t.succ)) :=
    fun h => (h.subst (fun t => var t.succ)).wk (ψ := lt k (Syn.shift N))
  have hkN : Δ ⊢[PRAAx] lt k (Syn.shift N) := Prf.hyp0
  have hfat := factor_at (Γ := Δ) (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift Cinv) (Syn.shift MF)
    (Syn.shift row) (Syn.shift col) k
  simp only [Cinv, MF, L, L_F, P_F, Syn.shift, subst_mul, subst_conjugate, subst_frameInverse,
    subst_flagBasisIter, subst_sndT,
    LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv] at hfat
  have hp1 := lift1 hp; have hF1 := lift1 hF; have hG1 := lift1 hG
  have hi1 := lift1 hi; have hAp1 := lift1 hA_pres
  have hrge1 := lift1 hrow_ge; have hrlt1 := lift1 hrow_lt; have hclt1 := lift1 hcol_lt
  simp only [subst_lt, subst_le, subst_flagBasisIter, subst_fstT, subst_prime_local,
    LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
    LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
    at hp1 hF1 hG1 hi1 hAp1 hrge1 hrlt1 hclt1
  refine .orE (lt_or_le k (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift i)))) ?_ ?_
  · have hCz := (flagBasis_change_low_zero (col := k) hp1.wk hF1.wk hG1.wk (le_of_lt hi1.wk)
      hrge1.wk hrlt1.wk Prf.hyp0).andE₂
    have hf1 : _ ⊢[PRAAx] inst2 factor k _ ≐ zero :=
      hfat.wk.eqTrans ((congrMul hCz (.eqRefl _)).eqTrans (zero_mul _))
    simpa only [Δ, rem, shift_eq_subst, Cinv, MF, L, L_F, P_F, args, subst_pairT, subst_mul, subst_conjugate,
      subst_frameInverse, subst_flagBasisIter, subst_sndT,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv]
      using (congrAp2 remF hf1 (.eqRefl (Syn.shift p))).eqTrans (rem_zero (Syn.shift p))
  · have hMz := flag_stabilizer_entry_zero hp1.wk hF1.wk hAp1.wk (le_of_lt hi1.wk)
      (r := k) Prf.hyp0 hkN.wk hclt1.wk
    have hf1 : _ ⊢[PRAAx] inst2 factor k _ ≐ zero :=
      hfat.wk.eqTrans ((congrMul (.eqRefl _) hMz).eqTrans (mul_zero _))
    simpa only [Δ, rem, shift_eq_subst, Cinv, MF, L, L_F, P_F, args, subst_pairT, subst_mul, subst_conjugate,
      subst_frameInverse, subst_flagBasisIter, subst_sndT,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv]
      using (congrAp2 remF hf1 (.eqRefl (Syn.shift p))).eqTrans (rem_zero (Syn.shift p))

/-! ## Section 1 — `zprod` factor extraction & flag diagonal-block algebra (5 theorems) -/

/-- 1. Factor extraction from a `zprod`: if `skip < N`, then
`∏_{k < N} f(k, x) = f(skip, x) * ∏_{k < N, k ≠ skip} f(k, x)`. -/
theorem zprod_extract_factor (f : ZB) {N skip x : PTm n}
    (hskip : Γ ⊢[PRAAx] lt skip N) :
    Γ ⊢[PRAAx] ZT.eq (zprod f N x) (f.val skip x * zprod (skipFactorZB f) N (pairT skip x)) := by
  have hind : ∀ (m : PTm n), Γ ⊢[PRAAx] lt skip m ⟶
      ZT.eq (zprod f m x) (f.val skip x * zprod (skipFactorZB f) m (pairT skip x)) := by
    intro m
    ipra_induct m using [subst_lt, ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_zprod, subst_pairT]
    · exact .impI (lt_zero_absurd _ Prf.hyp0)
    · refine .impI ?_
      let k : PTm (n + 1) := var 0
      let sk := Syn.shift skip; let x1 := Syn.shift x
      let Δ := lt sk (succ k) ::
        (lt sk k ⟶ ZT.eq (zprod f k x1)
          (InductTactics.ztShift (f.val skip x) * zprod (skipFactorZB f) k (Syn.shift (pairT skip x)))) ::
        List.map Fm.shift Γ
      have hlt_s : Δ ⊢[PRAAx] lt sk (succ k) := Prf.hyp0
      have hih : Δ ⊢[PRAAx] lt sk k ⟶
          ZT.eq (zprod f k x1)
            (InductTactics.ztShift (f.val skip x) * zprod (skipFactorZB f) k (Syn.shift (pairT skip x))) := Prf.hyp1
      have hsf := zprod_succ (Γ := Δ) f k x1
      have hsg := zprod_succ (Γ := Δ) (skipFactorZB f) k (Syn.shift (pairT skip x))
      refine .orE (eq_or_lt_of_le_local (Order.le_of_lt_succ hlt_s)) ?_ ?_
      · have heq : (sk ≐ k) :: Δ ⊢[PRAAx] k ≐ sk := Prf.hyp0.eqSymm
        have hfac1 : (sk ≐ k) :: Δ ⊢[PRAAx]
            ZT.eq ((skipFactorZB f).val k (Syn.shift (pairT skip x))) (ZT.ofNat one) := by
          simpa only [sk, x1, shift_eq_subst, subst_pairT] using skipFactorZB_eq f (x := x1) heq
        have hprod_eq : (sk ≐ k) :: Δ ⊢[PRAAx]
            ZT.eq (zprod (skipFactorZB f) k (Syn.shift (pairT skip x))) (zprod f k x1) := by
          refine zprod_ext (skipFactorZB f) f (.allI (.impI ?_))
          have hne : lt (var 0) (Syn.shift k) :: List.map Fm.shift ((sk ≐ k) :: Δ) ⊢[PRAAx]
              neg (var 0 ≐ Syn.shift sk) := by
            refine .impI ?_
            have heq' : lt (var 0) (Syn.shift k) :: List.map Fm.shift ((sk ≐ k) :: Δ) ⊢[PRAAx]
                Syn.shift k ≐ Syn.shift sk := by
              change lt (var 0) (Syn.shift k) :: List.map (fun ψ => ψ.subst (fun i => var i.succ)) ((sk ≐ k) :: Δ) ⊢[PRAAx] _
              exact (heq.subst (fun i => var i.succ)).wk (ψ := lt (var 0) (Syn.shift k))
            have h0 := lt_congr (Prf.hyp0.eqTrans heq'.wk.eqSymm) (.eqRefl _) Prf.hyp1
            exact lt_irrefl _ _ h0
          simpa only [sk, x1, shift_eq_subst, subst_pairT] using skipFactorZB_ne f (x := Syn.shift x1) hne
        have hfk : (sk ≐ k) :: Δ ⊢[PRAAx] ZT.eq (f.val k x1) (InductTactics.ztShift (f.val skip x)) := by
          have h1' : (sk ≐ k) :: Δ ⊢[PRAAx] ZT.eq (f.val k x1) (f.val sk x1) := by
            ipra_rw [heq] using [ZT.subst_eq, ZB.subst_val]
            exact zt_eq_refl
          simpa only [InductTactics.ztShift, sk, x1, shift_eq_subst, ZB.subst_val] using h1'
        apply ZT.derive
        rw [ZT.toZ_eq hsf.wk, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hsg.wk, ZT.toZ_mul,
          ZT.toZ_eq hfac1, ZT.toZ_eq hprod_eq, ZT.toZ_eq hfk, zt_toZ_ofNat_one]
        ring
      · have hlt : lt sk k :: Δ ⊢[PRAAx] lt sk k := Prf.hyp0
        have hne : lt sk k :: Δ ⊢[PRAAx] neg (k ≐ sk) :=
          .impI (lt_irrefl _ _ (lt_congr Prf.hyp0.eqSymm (.eqRefl k) hlt.wk))
        have hfac : lt sk k :: Δ ⊢[PRAAx]
            ZT.eq ((skipFactorZB f).val k (Syn.shift (pairT skip x))) (f.val k x1) := by
          simpa only [sk, x1, shift_eq_subst, subst_pairT] using skipFactorZB_ne f (x := x1) hne
        have hih' := hih.wk.impE hlt
        apply ZT.derive
        rw [ZT.toZ_eq hsf.wk, ZT.toZ_mul, ZT.toZ_eq hih', ZT.toZ_mul, ZT.toZ_mul,
          ZT.toZ_eq hsg.wk, ZT.toZ_mul, ZT.toZ_eq hfac]
        ring
  exact (hind N).impE hskip

/-- 2. The `i`-th flag diagonal block of the identity matrix is the identity matrix of size `w_i`. -/
theorem flagDiagBlock_unit {F : PTm 2} {p N r zF i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] flagDiagBlock F p N r zF i (unit p N) ≐ unit p (flagStepWidthVal F p N zF i) := by
  have hbc := (flagBasis_spec hp hF).andE₂.andE₁
  have hconj : Γ ⊢[PRAAx] conjugate p N
      (frameInverse p N N (sndT (flagBasisIter F p N zF r)))
      (sndT (flagBasisIter F p N zF r)) (unit p N) ≐ unit p N :=
    (mul_eq p N N N (mul_unit hp.andE₁ hbc.andE₂.andE₁) (.eqRefl _)).eqTrans hbc.andE₂.andE₂
  have hN := (flagStep_bounds hp hF hi).andE₂.andE₂.andE₂
  exact (diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl _) (.eqRefl _) (.eqRefl _) hconj).eqTrans
    (diagBlock_unit hp.andE₁ hN)

/-- 3. Multiplicativity of `flagDiagBlock` on matrices preserving the flag `F`. -/
theorem flagDiagBlock_mul {F : PTm 2} {p N r zF i A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hi : Γ ⊢[PRAAx] lt i r)
    (hA_lt : Γ ⊢[PRAAx] lt A (size p N N)) (hB_lt : Γ ⊢[PRAAx] lt B (size p N N))
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hB_pres : Γ ⊢[PRAAx] preservesFlag F p N r B zF) :
    let w := flagStepWidthVal F p N zF i
    Γ ⊢[PRAAx] flagDiagBlock F p N r zF i (mul p N N N A B) ≐
      mul p w w w (flagDiagBlock F p N r zF i A) (flagDiagBlock F p N r zF i B) := by
  intro w
  have h1 := le_trans Common.one_le_two hp.andE₁
  let P := sndT (flagBasisIter F p N zF r)
  let L := frameInverse p N N P
  let a := compSum (flagStepWidth F) i (flagData p N zF)
  let b := monus N (a + w)
  have hbc := (flagBasis_spec hp hF).andE₂.andE₁
  have hfb := flagStep_bounds hp hF hi
  have ha_eq := hfb.andE₁
  have haw_eq := hfb.andE₂.andE₁
  have hN_eq := hfb.andE₂.andE₂.andE₂
  have hcm := conjugate_mul_compat hp.andE₁ hbc hA_lt hB_lt
  have hA_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift (conjugate p N L P A)))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift a)) ::
      lt r0 (Syn.shift (Syn.shift w)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift w)))).wk (ψ := lt c0 (Syn.shift (Syn.shift a)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hAp2 := lift2 hA_pres
    have hi2 := lift2 hi; have ha2 := lift2 ha_eq; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp2 hF2 hAp2 hi2 ha2 hN2
    have hr_ge : Δ ⊢[PRAAx] le (fstT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift i)))) (Syn.shift (Syn.shift a) + r0) :=
      le_congr ha2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a)) r0)
    have hr_lt : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift a) + r0) (Syn.shift (Syn.shift N)) :=
      lt_of_lt_of_le (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp1)
        (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift b))))
    have hc_lt : Δ ⊢[PRAAx] lt c0 (fstT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift i)))) :=
      lt_congr (.eqRefl c0) ha2 Prf.hyp0
    have hz := flag_stabilizer_entry_zero hp2 hF2 hAp2 (le_of_lt hi2) hr_ge hr_lt hc_lt
    simpa only [Δ, r0, c0, shift_eq_subst, L, P, subst_conjugate, subst_frameInverse, subst_flagBasisIter, subst_sndT] using hz
  have hB_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift (conjugate p N L P B)))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift w)) ::
      lt r0 (Syn.shift (Syn.shift b)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift b)))).wk (ψ := lt c0 (Syn.shift (Syn.shift w)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hBp2 := lift2 hB_pres
    have hi2 := lift2 hi; have haw2 := lift2 haw_eq; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local, PTm.subst_succ,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp2 hF2 hBp2 hi2 haw2 hN2
    have hr_ge : Δ ⊢[PRAAx] le (fstT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (Syn.shift (Syn.shift zF)) (succ (Syn.shift (Syn.shift i)))))
        (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + r0) :=
      le_congr haw2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) r0)
    have hr_lt : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + r0)
        (Syn.shift (Syn.shift N)) :=
      lt_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm)
        (Order.add_lt_add_left (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) Prf.hyp1)
    have hc_lt : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift a) + c0)
        (fstT (flagBasisIter F (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift zF)) (succ (Syn.shift (Syn.shift i))))) :=
      lt_congr (.eqRefl _) haw2 (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp0)
    have hz := flag_stabilizer_entry_zero hp2 hF2 hBp2 hi2 hr_ge hr_lt hc_lt
    simpa only [Δ, r0, c0, shift_eq_subst, L, P, subst_conjugate, subst_frameInverse, subst_flagBasisIter, subst_sndT] using hz
  exact (diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hcm).eqTrans
    (diagBlock_mul_of_blockUpper h1 hN_eq (conjugate_lt N L P A h1) (conjugate_lt N L P B h1) hA_low hB_low)

/-- 4. Conjugacy between the `i`-th `F`-diagonal block in the canonical single-flag basis
`flagBasisIter F` and the `i`-th row diagonal block in the two-flag basis `twoFlagBasis F G`. -/
theorem flagDiagBlock_conjugate_twoFlagBasis {F G : PTm 2} {p N r s zF zG i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hi : Γ ⊢[PRAAx] lt i r) (hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let w := rowSplitLeft A_tbl i s s zA
    let b := rowSplitPost A_tbl r i s zA
    let P_F := sndT (flagBasisIter F p N zF r)
    let L_F := frameInverse p N N P_F
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let C := mul p N N N L_F P
    let Cinv := mul p N N N L P_F
    Γ ⊢[PRAAx]
      (a ≐ compSum (flagStepWidth F) i (flagData p N zF)) ⋏
      (w ≐ flagStepWidthVal F p N zF i) ⋏
      (b ≐ monus N (a + w)) ⋏
      basisChange p w (diagBlock p N a w b C) (diagBlock p N a w b Cinv) ⋏
      (diagBlock p N a w b (conjugate p N L P A) ≐
        conjugate p w (diagBlock p N a w b Cinv) (diagBlock p N a w b C)
          (flagDiagBlock F p N r zF i A)) := by
  intro A_tbl zA a w b P_F L_F P L C Cinv
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hrb := twoFlag_row_bounds_eq_flagStep hp hF hG hs1 hi
  have ha_eq := hrb.andE₁
  have hw_eq := hrb.andE₂.andE₁
  have hb_eq := hrb.andE₂.andE₂.andE₁
  have hN_eq := hrb.andE₂.andE₂.andE₂
  have hfb := flagStep_bounds hp hF hi
  have ha_it := ha_eq.eqTrans hfb.andE₁
  have haw_it : Γ ⊢[PRAAx] a + w ≐ fstT (flagBasisIter F p N zF (succ i)) :=
    (congrAdd ha_eq hw_eq).eqTrans hfb.andE₂.andE₁
  have hbcF := (flagBasis_spec hp hF).andE₂.andE₁
  have hbcP := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hC_lt : Γ ⊢[PRAAx] lt C (size p N N) := mul_lt N N N L_F P h1
  have hCinv_lt : Γ ⊢[PRAAx] lt Cinv (size p N N) := mul_lt N N N L P_F h1
  have hCinvC : Γ ⊢[PRAAx] mul p N N N Cinv C ≐ unit p N := by
    have h1' : Γ ⊢[PRAAx] mul p N N N (mul p N N N L P_F) (mul p N N N L_F P) ≐
        mul p N N N L (mul p N N N (mul p N N N P_F L_F) P) :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
        N N N N L P_F (mul p N N N L_F P) h1).eqTrans
        (mul_eq p N N N (.eqRefl L)
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
            N N N N P_F L_F P h1).eqSymm)
    have h2' := mul_eq p N N N (.eqRefl L)
      ((mul_eq p N N N (basisChange_reverse hp.andE₁ hbcF) (.eqRefl P)).eqTrans (unit_mul hp.andE₁ hbcP.andE₁))
    exact h1'.eqTrans (h2'.eqTrans hbcP.andE₂.andE₂)
  have hlow_left : ∀ {M : PTm n},
      ((Γ ⊢[PRAAx] M ≐ C) ∨ (Γ ⊢[PRAAx] M ≐ Cinv)) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero))) := by
    intro M hM
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift a)) ::
      lt r0 (Syn.shift (Syn.shift w)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift w)))).wk (ψ := lt c0 (Syn.shift (Syn.shift a)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hG2 := lift2 hG
    have hi2 := lift2 hi; have ha2 := lift2 ha_it; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp2 hF2 hG2 hi2 ha2 hN2
    have hpair := flagBasis_change_low_zero hp2 hF2 hG2 (le_of_lt hi2)
      (le_congr ha2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a)) r0))
      (lt_of_lt_of_le (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp1)
        (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift b)))))
      (lt_congr (.eqRefl c0) ha2 Prf.hyp0)
    cases hM with
    | inl hMC =>
      have hMC2 := lift2 hMC
      simp only [Fm.shift, Fm.subst_eq] at hMC2
      have hp1 : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift C)) (Syn.shift (Syn.shift a) + r0) c0 ≐ zero := by
        simpa only [Δ, r0, c0, shift_eq_subst, C, L_F, P_F, P, subst_mul, subst_frameInverse, subst_flagBasisIter, subst_sndT,
          LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasis] using hpair.andE₁
      exact (entry_congr_all (.eqRefl _) (.eqRefl _) hMC2 (.eqRefl _) (.eqRefl _)).eqTrans hp1
    | inr hMC =>
      have hMC2 := lift2 hMC
      simp only [Fm.shift, Fm.subst_eq] at hMC2
      have hp2' : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Cinv)) (Syn.shift (Syn.shift a) + r0) c0 ≐ zero := by
        simpa only [Δ, r0, c0, shift_eq_subst, Cinv, L, L_F, P_F, subst_mul, subst_frameInverse, subst_flagBasisIter, subst_sndT,
          LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv] using hpair.andE₂
      exact (entry_congr_all (.eqRefl _) (.eqRefl _) hMC2 (.eqRefl _) (.eqRefl _)).eqTrans hp2'
  have hlow_right : ∀ {M : PTm n},
      ((Γ ⊢[PRAAx] M ≐ C) ∨ (Γ ⊢[PRAAx] M ≐ Cinv)) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
            (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + var 1)
            (Syn.shift (Syn.shift a) + var 0) ≐ zero))) := by
    intro M hM
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift w)) ::
      lt r0 (Syn.shift (Syn.shift b)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift b)))).wk (ψ := lt c0 (Syn.shift (Syn.shift w)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hG2 := lift2 hG
    have hi2 := lift2 hi; have haw2 := lift2 haw_it; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local, PTm.subst_succ,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp2 hF2 hG2 hi2 haw2 hN2
    have hpair := flagBasis_change_low_zero hp2 hF2 hG2 hi2
      (le_congr haw2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) r0))
      (lt_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm)
        (Order.add_lt_add_left (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) Prf.hyp1))
      (lt_congr (.eqRefl _) haw2 (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp0))
    cases hM with
    | inl hMC =>
      have hMC2 := lift2 hMC
      simp only [Fm.shift, Fm.subst_eq] at hMC2
      have hp1 : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift C)) (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + r0) (Syn.shift (Syn.shift a) + c0) ≐ zero := by
        simpa only [Δ, r0, c0, shift_eq_subst, C, L_F, P_F, P, subst_mul, subst_frameInverse, subst_flagBasisIter, subst_sndT,
          LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasis] using hpair.andE₁
      exact (entry_congr_all (.eqRefl _) (.eqRefl _) hMC2 (.eqRefl _) (.eqRefl _)).eqTrans hp1
    | inr hMC =>
      have hMC2 := lift2 hMC
      simp only [Fm.shift, Fm.subst_eq] at hMC2
      have hp2' : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Cinv)) (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + r0) (Syn.shift (Syn.shift a) + c0) ≐ zero := by
        simpa only [Δ, r0, c0, shift_eq_subst, Cinv, L, L_F, P_F, subst_mul, subst_frameInverse, subst_flagBasisIter, subst_sndT,
          LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv] using hpair.andE₂
      exact (entry_congr_all (.eqRefl _) (.eqRefl _) hMC2 (.eqRefl _) (.eqRefl _)).eqTrans hp2'
  have hd_CinvC : Γ ⊢[PRAAx] mul p w w w (diagBlock p N a w b Cinv) (diagBlock p N a w b C) ≐ unit p w :=
    (diagBlock_mul_of_blockUpper h1 hN_eq hCinv_lt hC_lt (hlow_left (.inr (.eqRefl _))) (hlow_right (.inl (.eqRefl _)))).eqSymm.eqTrans
      ((diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hCinvC).eqTrans
        (diagBlock_unit hp.andE₁ hN_eq))
  have hbc_d : Γ ⊢[PRAAx] basisChange p w (diagBlock p N a w b C) (diagBlock p N a w b Cinv) :=
    .andI (diagBlock_lt p N a w b C h1) (.andI (diagBlock_lt p N a w b Cinv h1) hd_CinvC)
  have hMF_low_r : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift (conjugate p N L_F P_F A)))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift w)) ::
      lt r0 (Syn.shift (Syn.shift b)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift b)))).wk (ψ := lt c0 (Syn.shift (Syn.shift w)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hAp2 := lift2 hA_pres
    have hi2 := lift2 hi; have haw2 := lift2 haw_it; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local, PTm.subst_succ,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp2 hF2 hAp2 hi2 haw2 hN2
    simpa only [Δ, r0, c0, shift_eq_subst, L_F, P_F, subst_conjugate, subst_frameInverse, subst_flagBasisIter, subst_sndT]
      using flag_stabilizer_entry_zero hp2 hF2 hAp2 hi2
        (le_congr haw2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) r0))
        (lt_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm)
          (Order.add_lt_add_left (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) Prf.hyp1))
        (lt_congr (.eqRefl _) haw2 (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp0))
  have hCinvMF_low_l : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift (mul p N N N Cinv (conjugate p N L_F P_F A))))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let r0 : PTm (n + 2) := var 1; let c0 : PTm (n + 2) := var 0
    let Δ := lt c0 (Syn.shift (Syn.shift a)) ::
      lt r0 (Syn.shift (Syn.shift w)) :: List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt r0 (Syn.shift (Syn.shift w)))).wk (ψ := lt c0 (Syn.shift (Syn.shift a)))
    have hp2 := lift2 hp; have hF2 := lift2 hF; have hG2 := lift2 hG
    have hi2 := lift2 hi; have hAp2 := lift2 hA_pres
    have ha2 := lift2 ha_it; have hN2 := lift2 hN_eq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_add, subst_flagBasisIter,
      subst_fstT, subst_prime_local,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp2 hF2 hG2 hi2 hAp2 ha2 hN2
    simpa only [Δ, r0, c0, shift_eq_subst, Cinv, L, L_F, P_F, subst_mul, subst_conjugate, subst_frameInverse,
      subst_flagBasisIter, subst_sndT,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis.subst_twoFlagBasisInv]
      using flagBasis_Cinv_mul_MF_low_zero hp2 hF2 hG2 hi2 hAp2
        (le_congr ha2 (.eqRefl _) (le_add_right (Syn.shift (Syn.shift a)) r0))
        (lt_of_lt_of_le (Order.add_lt_add_left (Syn.shift (Syn.shift a)) Prf.hyp1)
          (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hN2.eqSymm) (le_add_right (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift b)))))
        (lt_congr (.eqRefl c0) ha2 Prf.hyp0)
  have hconj_eq : Γ ⊢[PRAAx] conjugate p N L P A ≐
      conjugate p N Cinv C (conjugate p N L_F P_F A) := by
    have h1' := conjugate_inverse hp.andE₁ (basisChange_reverse hp.andE₁ hbcF) hA_lt
    let M := conjugate p N L_F P_F A
    have h2' : Γ ⊢[PRAAx] mul p N N N (mul p N N N L (mul p N N N (mul p N N N P_F M) L_F)) P ≐
        mul p N N N (mul p N N N (mul p N N N L P_F) M) (mul p N N N L_F P) :=
      (mul_eq p N N N
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
            N N N N L (mul p N N N P_F M) L_F h1).eqSymm (.eqRefl P)).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
            N N N N (mul p N N N L (mul p N N N P_F M)) L_F P h1).eqTrans
          (mul_eq p N N N
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
              N N N N L P_F M h1).eqSymm (.eqRefl (mul p N N N L_F P))))
    exact (conjugate_congr_mat h1'.eqSymm).eqTrans h2'
  have hstep1 := diagBlock_mul_of_blockUpper h1 hN_eq (mul_lt N N N Cinv _ h1) hC_lt
    hCinvMF_low_l (hlow_right (.inl (.eqRefl _)))
  have hstep2 := diagBlock_mul_of_blockUpper h1 hN_eq hCinv_lt (conjugate_lt N L_F P_F A h1)
    (hlow_left (.inr (.eqRefl _))) hMF_low_r
  have hdb_F : Γ ⊢[PRAAx] diagBlock p N a w b (conjugate p N L_F P_F A) ≐
      flagDiagBlock F p N r zF i A :=
    diagBlock_congr_all (.eqRefl p) (.eqRefl N) ha_eq hw_eq
      (hb_eq.eqTrans (congrMonus (.eqRefl N) (congrAdd ha_eq hw_eq))) (.eqRefl _)
  have hfin : Γ ⊢[PRAAx] diagBlock p N a w b (conjugate p N L P A) ≐
      conjugate p w (diagBlock p N a w b Cinv) (diagBlock p N a w b C)
        (flagDiagBlock F p N r zF i A) :=
    (diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a) (.eqRefl w) (.eqRefl b) hconj_eq).eqTrans
      (hstep1.eqTrans (mul_eq p w w w (hstep2.eqTrans (mul_eq p w w w (.eqRefl _) hdb_F)) (.eqRefl _)))
  exact .andI ha_eq (.andI hw_eq (.andI hb_eq (.andI hbc_d hfin)))

/-- 5. Primary-weight invariance between `twoFlagBasis F G` and `flagBasisIter F`. -/
theorem primaryValue_flagDiagBlock_eq_twoFlag {F G : PTm 2} {p N r s zF zG d H i A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hv : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i r)
    (hA_lt : Γ ⊢[PRAAx] lt A (size p N N))
    (hA_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let w := rowSplitLeft A_tbl i s s zA
    let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx] ZT.eq
      (primaryValue p w d H (diagBlock p N a w b (conjugate p N L P A)))
      (primaryValue p (flagStepWidthVal F p N zF i) d H (flagDiagBlock F p N r zF i A)) := by
  intro A_tbl zA a w b P L
  have hc := flagDiagBlock_conjugate_twoFlagBasis hp hF hG hs1 hi hA_lt hA_pres
  have hw_eq := hc.andE₂.andE₁
  have hbc := hc.andE₂.andE₂.andE₂.andE₁
  have hconj := hc.andE₂.andE₂.andE₂.andE₂
  have h1 := primaryValue_congr_all (.eqRefl p) (.eqRefl w) (.eqRefl d) (.eqRefl H) hconj
  have h2 := (primary_conjugate_eq (A := flagDiagBlock F p N r zF i A) hv hbc).andE₁
  have h3 := primaryValue_congr_all (.eqRefl p) hw_eq (.eqRefl d) (.eqRefl H)
    (.eqRefl (flagDiagBlock F p N r zF i A))
  exact zt_eq_trans h1 (zt_eq_trans h2 h3)

/-! ## Section 2 — Unipotent row-split shear invariance on `G`-blocks & `F`-blocks (4 theorems) -/

/-- Helper 6a: `midUnipotent` fixes the `P`-coordinate vector `L * v` of every `v ∈ G_c`. -/
private theorem twoFlag_row_split_U_fixes_Gc_vec {F G : PTm 2}
    {p N r s zF zG i c Y v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hY : Γ ⊢[PRAAx] lt Y (size p
      (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))
      (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))))
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem_c : Γ ⊢[PRAAx] neg (inst2 G v (pairT c zG) ≐ zero)) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let U := midUnipotent p N a m t b Y
    let L := twoFlagBasisInv F G p N r s zF zG
    Γ ⊢[PRAAx] mul p N N one U (mul p N N one L v) ≐ mul p N N one L v := by
  intro A_tbl zA a m t b U L
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (m + t + b) :=
    hsumN.eqSymm.eqTrans (twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc).andE₂.andE₂
  let Lv := mul p N N one L v
  have hLv_lt : Γ ⊢[PRAAx] lt Lv (size p N one) := mul_lt N N one L v h1
  have hrhs := unit_mul hp.andE₁ hLv_lt
  refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
    (mul_lt N N one U Lv h1) hLv_lt ?_
  unfold agree sameColumn
  refine .allI (.impI (.allI (.impI ?_)))
  simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
  let col : PTm (n + 2) := var 1; let row : PTm (n + 2) := var 0
  let Δ := lt row (Syn.shift (Syn.shift N)) :: lt col (Syn.shift (Syn.shift one)) ::
    List.map Fm.shift (List.map Fm.shift Γ)
  have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
      (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
    fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
      (ψ := lt col (Syn.shift (Syn.shift one)))).wk (ψ := lt row (Syn.shift (Syn.shift N)))
  have hc0 : Δ ⊢[PRAAx] col ≐ zero :=
    Order.eq_zero_of_lt_one (by simpa only [Δ, col, shift_eq_subst, subst_one_local] using Prf.hyp1)
  have hrowN : Δ ⊢[PRAAx] lt row (Syn.shift (Syn.shift N)) := Prf.hyp0
  have h12 := lift2 h1; have hp2 := lift2 hp; have hF2 := lift2 hF; have hG2 := lift2 hG
  have hi2 := lift2 hi; have hc2 := lift2 hc; have hs12 := lift2 hs1
  have hsumN2 := lift2 hsumN; have hN2 := lift2 hN_eq; have hY2 := lift2 hY
  have hv2 := lift2 hv; have hmem2 := lift2 hmem_c
  simp only [Fm.shift, Fm.subst_eq, subst_lt, subst_le, subst_size, PTm.subst_add,
    subst_compSum_local, PTm.subst_mul, subst_pairT, subst_one_local, subst_prime_local,
    LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
    at h12 hp2 hF2 hG2 hi2 hc2 hs12 hsumN2 hN2 hY2 hv2 hmem2
  have hm1 := mul_at (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift Lv))
    h12 hrowN (lt_congr hc0.eqSymm (.eqRefl _) Order.zero_lt_one)
  have hm2 := mul_at (Syn.shift (Syn.shift N)) (unit (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)))
    (Syn.shift (Syn.shift Lv)) h12 hrowN (lt_congr hc0.eqSymm (.eqRefl _) Order.zero_lt_one)
  have hdot : Δ ⊢[PRAAx]
      LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot
        (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
        (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift Lv)) row col ≐
      LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot
        (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
        (unit (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))) (Syn.shift (Syn.shift Lv)) row col := by
    refine LeanProofs.IPRA.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let q : PTm (n + 3) := var 0
    let Δ3 := lt q (Syn.shift (Syn.shift (Syn.shift N))) :: List.map Fm.shift Δ
    have hqN : Δ3 ⊢[PRAAx] lt q (Syn.shift (Syn.shift (Syn.shift N))) := Prf.hyp0
    have lift3 : ∀ {φ : Fm PTm (n + 2)}, (Δ ⊢[PRAAx] φ) → (Δ3 ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt q (Syn.shift (Syn.shift (Syn.shift N))))
    have hp3 := lift3 hp2; have hF3 := lift3 hF2; have hG3 := lift3 hG2
    have hi3 := lift3 hi2; have hc3 := lift3 hc2; have hs13 := lift3 hs12
    have hsumN3 := lift3 hsumN2; have hN3 := lift3 hN2; have hY3 := lift3 hY2
    have hv3 := lift3 hv2; have hmem3 := lift3 hmem2
    have hrowN3 := lift3 hrowN; have hc03 := lift3 hc0
    simp only [Fm.shift, Fm.subst_eq, subst_lt, subst_le, subst_size, PTm.subst_add,
      PTm.subst_mul, subst_one_local, subst_prime_local, subst_compSum_local, subst_pairT,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp3 hF3 hG3 hi3 hc3 hs13 hsumN3 hN3 hY3 hv3 hmem3 hrowN3 hc03
    let p3 := Syn.shift (Syn.shift (Syn.shift p))
    let N3 := Syn.shift (Syn.shift (Syn.shift N))
    let a3 := Syn.shift (Syn.shift (Syn.shift a))
    let m3 := Syn.shift (Syn.shift (Syn.shift m))
    let t3 := Syn.shift (Syn.shift (Syn.shift t))
    let b3 := Syn.shift (Syn.shift (Syn.shift b))
    let Y3 := Syn.shift (Syn.shift (Syn.shift Y))
    let Lv3 := Syn.shift (Syn.shift (Syn.shift Lv))
    let U3 := midUnipotent p3 N3 a3 m3 t3 b3 Y3
    have hrowN3' : Δ3 ⊢[PRAAx] lt (Syn.shift row) N3 :=
      by simpa only [Δ3, N3, shift_eq_subst] using hrowN3
    have hfa1 := factor_at (Γ := Δ3)
      p3 N3 N3 U3 Lv3 (Syn.shift row) (Syn.shift col) q
    have hfa2 := factor_at (Γ := Δ3)
      p3 N3 N3 (unit p3 N3) Lv3 (Syn.shift row) (Syn.shift col) q
    have hmu := midUnipotent_entry_cases hp3.andE₁ hN3 hY3 hrowN3' hqN
    have hu := unit_at hp3.andE₁ hrowN3' hqN
    have hstep : Δ3 ⊢[PRAAx]
        inst2 factor q (pairT (pairT (Syn.shift row) (Syn.shift col))
          (args p3 N3 N3 U3 Lv3)) ≐
        inst2 factor q (pairT (pairT (Syn.shift row) (Syn.shift col))
          (args p3 N3 N3 (unit p3 N3) Lv3)) := by
      refine hfa1.eqTrans (Prf.eqTrans ?_ hfa2.eqSymm)
      refine .orE (eq_or_ne (Syn.shift row) q) ?_ ?_
      · have heq : (Syn.shift row ≐ q) :: Δ3 ⊢[PRAAx] Syn.shift row ≐ q := Prf.hyp0
        have h1u := hmu.wk.andE₁.impE heq
        have h1i := hu.wk.eqTrans (eqb_of_eq heq.eqSymm)
        exact congrMul (h1u.eqTrans h1i.eqSymm) (.eqRefl _)
      · have hne : neg (Syn.shift row ≐ q) :: Δ3 ⊢[PRAAx] neg (Syn.shift row ≐ q) := Prf.hyp0
        let W := le a3 (Syn.shift row) ⋏ lt (Syn.shift row) (a3 + m3) ⋏
          le (a3 + m3) q ⋏ lt q (a3 + m3 + t3)
        have hwin_or : neg (Syn.shift row ≐ q) :: Δ3 ⊢[PRAAx] W ⋎ neg W := by
          refine .orE (lt_or_le (Syn.shift row) a3)
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0.andE₁)))) ?_
          refine .orE (lt_or_le (Syn.shift row) (a3 + m3)) ?_
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₁ Prf.hyp1))))
          refine .orE (lt_or_le q (a3 + m3))
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0.andE₂.andE₂.andE₁)))) ?_
          refine .orE (lt_or_le q (a3 + m3 + t3))
            (.orI₁ (.andI Prf.hyp2.wk (.andI Prf.hyp1.wk (.andI Prf.hyp0.wk Prf.hyp0))))
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₂.andE₂ Prf.hyp1))))
        refine .orE hwin_or ?_ ?_
        · let Γw := W :: neg (Syn.shift row ≐ q) :: Δ3
          have hin : Γw ⊢[PRAAx] W := Prf.hyp0
          have hin' : Γw ⊢[PRAAx]
              le (rowSplitPre A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))))
                (Syn.shift row) ⋏
              lt (Syn.shift row)
                (rowSplitPre A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))) +
                 rowSplitLeft A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) c)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA)))) ⋏
              le (rowSplitPre A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))) +
                 rowSplitLeft A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) c)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))))
                q ⋏
              lt q
                (rowSplitPre A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))) +
                 rowSplitLeft A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) c)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA))) +
                 rowSplitRight A_tbl (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) i)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) c)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))
                  (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA)))) := by
            simpa only [W, a3, m3, t3, a, m, t, shift_eq_subst, subst_rowSplitPre,
              subst_rowSplitLeft, subst_rowSplitRight] using hin
          have hblk := twoFlag_row_split_blockOf_bounds (Γ := Γw) A_tbl
            hi3.wk.wk hc3.wk.wk hs13.wk.wk hsumN3.wk.wk hqN.wk.wk
          have hrem_ge := (hblk.andE₂.andE₂.andE₁.impE
            (.andI hin'.andE₂.andE₂.andE₁ hin'.andE₂.andE₂.andE₂)).andE₂
          have hrem_ge_z := by
            have hh := hrem_ge
            simp only [zA, subst_twoFlagData] at hh
            exact hh
          have hblk_eq := blockOf_twoFlag_eq_colCellIdx (Γ := Γw)
            hp3.wk.wk hF3.wk.wk hG3.wk.wk hs13.wk.wk hqN.wk.wk
          have hrem_ge' : Γw ⊢[PRAAx] le (Syn.shift (Syn.shift (Syn.shift c)))
              (rem (colCellIdx F G _ _ _ _ _ _ q) _) :=
            le_congr (.eqRefl _)
              (congrAp2 remF hblk_eq (.eqRefl (Syn.shift (Syn.shift (Syn.shift s))))) hrem_ge_z
          have hmem3' : Γw ⊢[PRAAx] neg (inst2 G (Syn.shift (Syn.shift (Syn.shift v)))
              (pairT (Syn.shift (Syn.shift (Syn.shift c))) (Syn.shift (Syn.shift (Syn.shift zG)))) ≐ zero) := by
            have hh := (hmem3.wk (ψ := neg (Syn.shift row ≐ q))).wk (ψ := W)
            simpa only [Γw, shift_eq_subst, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
              subst_inst2, subst_pairT, PTm.subst_zero] using hh
          have hmem_FG : Γw ⊢[PRAAx] neg (inst2 (interInd F G) (Syn.shift (Syn.shift (Syn.shift v)))
              (pairT (pairT (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift zF))))
                     (pairT (Syn.shift (Syn.shift (Syn.shift c))) (Syn.shift (Syn.shift (Syn.shift zG))))) ≐ zero) :=
            (interInd_ne_zero_iff F G _ _ _).mpr
              (.andI (isFlag_top hF3.wk.wk hv3.wk.wk) hmem3')
          have hzero := twoFlag_rect_coord_vanish hp3.wk.wk hF3.wk.wk hG3.wk.wk
            (le_refl _) hc3.wk.wk hv3.wk.wk hmem_FG hqN.wk.wk (.orI₂ hrem_ge')
          have hzero' : Γw ⊢[PRAAx] entry p3 N3 Lv3 q zero ≐ zero := by
            simpa only [Γw, p3, N3, Lv3, Lv, L, shift_eq_subst, subst_mul, subst_one_local,
              subst_twoFlagBasisInv] using hzero
          have hc0w : Γw ⊢[PRAAx] Syn.shift col ≐ zero := by
            have hh := (hc03.wk (ψ := neg (Syn.shift row ≐ q))).wk (ψ := W)
            simpa only [Γw, shift_eq_subst, PTm.subst_zero] using hh
          have hz_col : Γw ⊢[PRAAx] entry p3 N3 Lv3 q (Syn.shift col) ≐ zero :=
            (entry_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl q) hc0w).eqTrans hzero'
          exact (congrMul (.eqRefl _) hz_col).eqTrans
            ((mul_zero _).eqTrans ((congrMul (.eqRefl _) hz_col).eqTrans (mul_zero _)).eqSymm)
        · let Γnw := neg W :: neg (Syn.shift row ≐ q) :: Δ3
          have hnw : Γnw ⊢[PRAAx] neg W := Prf.hyp0
          have h1u := hmu.wk.wk.andE₂.andE₂.impE (.andI (hne.wk (ψ := neg W)) hnw)
          have hne_sym : Γnw ⊢[PRAAx] neg (q ≐ Syn.shift row) :=
            .impI (((hne.wk (ψ := neg W)).wk (ψ := q ≐ Syn.shift row)).impE Prf.hyp0.eqSymm)
          have h1i := hu.wk.wk.eqTrans (eqb_of_ne hne_sym)
          exact congrMul (h1u.eqTrans h1i.eqSymm) (.eqRefl _)
    simpa only [Δ3, q, U, U3, p3, N3, a3, m3, t3, b3, Y3, Lv3, shift_eq_subst, args,
      subst_pairT, subst_unit, subst_midUnipotent] using hstep
  have hrem_eq : Δ ⊢[PRAAx] rem _ (Syn.shift (Syn.shift p)) ≐ rem _ (Syn.shift (Syn.shift p)) :=
    congrAp2 remF hdot (.eqRefl (Syn.shift (Syn.shift p)))
  have hrhs2 := lift2 hrhs
  simp only [Fm.shift, Fm.subst_eq, subst_mul, subst_unit, subst_one_local] at hrhs2
  have hfinal := hm1.eqTrans (hrem_eq.eqTrans (hm2.eqSymm.eqTrans
    (entry_congr_all (.eqRefl _) (.eqRefl _) hrhs2 (.eqRefl row) (.eqRefl col))))
  simpa only [Δ, row, col, shift_eq_subst, subst_mul, subst_one_local, Lv,
    Syn.subst_var, Fin.succ_zero_eq_one] using hfinal

/-- Helper 6b: for `rowA ≥ d_G(c)`, right multiplication by `U` leaves row `rowA` of `L_G * P` unchanged. -/
private theorem twoFlag_row_split_LGP_U_row_eq {F G : PTm 2}
    {p N r s zF zG i c Y rowA q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hY : Γ ⊢[PRAAx] lt Y (size p
      (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))
      (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))))
    (hrow_ge : Γ ⊢[PRAAx] le (fstT (flagBasisIter G p N zG c)) rowA)
    (hrow_lt : Γ ⊢[PRAAx] lt rowA N) (hq : Γ ⊢[PRAAx] lt q N) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let U := midUnipotent p N a m t b Y
    let P := twoFlagBasis F G p N r s zF zG
    let P_G := sndT (flagBasisIter G p N zG s)
    let L_G := frameInverse p N N P_G
    Γ ⊢[PRAAx] entry p N (mul p N N N (mul p N N N L_G P) U) rowA q ≐
      entry p N (mul p N N N L_G P) rowA q := by
  intro A_tbl zA a m t b U P P_G L_G
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (m + t + b) :=
    hsumN.eqSymm.eqTrans (twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc).andE₂.andE₂
  let LGP := mul p N N N L_G P
  have hrhs := mul_unit hp.andE₁ (mul_lt N N N L_G P h1)
  have hm1 := mul_at N LGP U h1 hrow_lt hq
  have hm2 := mul_at N LGP (unit p N) h1 hrow_lt hq
  have hdot : Γ ⊢[PRAAx]
      LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p N N LGP U rowA q ≐
      LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p N N LGP (unit p N) rowA q := by
    refine LeanProofs.IPRA.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let k : PTm (n + 1) := var 0
    have hkN : lt k (Syn.shift N) :: List.map Fm.shift Γ ⊢[PRAAx] lt k (Syn.shift N) := Prf.hyp0
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (lt k (Syn.shift N) :: List.map Fm.shift Γ ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun u => var u.succ)).wk (ψ := lt k (Syn.shift N))
    have hp1 := lift1 hp; have h11 := lift1 h1; have hF1 := lift1 hF; have hG1 := lift1 hG
    have hi1 := lift1 hi; have hc1 := lift1 hc; have hs11 := lift1 hs1
    have hsumN1 := lift1 hsumN; have hN1 := lift1 hN_eq; have hY1 := lift1 hY
    have hrge1 := lift1 hrow_ge; have hrlt1 := lift1 hrow_lt; have hq1 := lift1 hq
    simp only [Fm.shift, Fm.subst_eq, subst_lt, subst_le, subst_size, PTm.subst_add,
      subst_one_local, subst_compSum_local, PTm.subst_mul, subst_pairT,
      subst_prime_local, subst_flagBasisIter, subst_fstT,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp1 h11 hF1 hG1 hi1 hc1 hs11 hsumN1 hN1 hY1 hrge1 hrlt1 hq1
    let Δ1 := lt k (Syn.shift N) :: List.map Fm.shift Γ
    let U1 := midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
      (Syn.shift t) (Syn.shift b) (Syn.shift Y)
    have hfa1 := factor_at (Γ := Δ1)
      (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift LGP) U1
      (Syn.shift rowA) (Syn.shift q) k
    have hfa2 := factor_at (Γ := Δ1)
      (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift LGP)
      (unit (Syn.shift p) (Syn.shift N)) (Syn.shift rowA) (Syn.shift q) k
    have hmu := midUnipotent_entry_cases hp1.andE₁ hN1 hY1 hkN hq1
    have hu := unit_at hp1.andE₁ hkN hq1
    have hstep : Δ1 ⊢[PRAAx]
        inst2 factor k (pairT (pairT (Syn.shift rowA) (Syn.shift q))
          (args (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift LGP) U1)) ≐
        inst2 factor k (pairT (pairT (Syn.shift rowA) (Syn.shift q))
          (args (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift LGP)
            (unit (Syn.shift p) (Syn.shift N)))) := by
      refine hfa1.eqTrans (Prf.eqTrans ?_ hfa2.eqSymm)
      refine .orE (eq_or_ne k (Syn.shift q)) ?_ ?_
      · have heq : (k ≐ Syn.shift q) :: Δ1 ⊢[PRAAx] k ≐ Syn.shift q := Prf.hyp0
        exact congrMul (.eqRefl _) ((hmu.wk.andE₁.impE heq).eqTrans (hu.wk.eqTrans (eqb_of_eq heq.eqSymm)).eqSymm)
      · have hne : neg (k ≐ Syn.shift q) :: Δ1 ⊢[PRAAx] neg (k ≐ Syn.shift q) := Prf.hyp0
        let a2 := Syn.shift a; let m2 := Syn.shift m; let t2 := Syn.shift t
        let W := le a2 k ⋏ lt k (a2 + m2) ⋏ le (a2 + m2) (Syn.shift q) ⋏ lt (Syn.shift q) (a2 + m2 + t2)
        have hwin_or : neg (k ≐ Syn.shift q) :: Δ1 ⊢[PRAAx] W ⋎ neg W := by
          refine .orE (lt_or_le k a2)
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0.andE₁)))) ?_
          refine .orE (lt_or_le k (a2 + m2)) ?_
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₁ Prf.hyp1))))
          refine .orE (lt_or_le (Syn.shift q) (a2 + m2))
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0.andE₂.andE₂.andE₁)))) ?_
          refine .orE (lt_or_le (Syn.shift q) (a2 + m2 + t2))
            (.orI₁ (.andI Prf.hyp2.wk (.andI Prf.hyp1.wk (.andI Prf.hyp0.wk Prf.hyp0))))
            (.orI₂ (.impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₂.andE₂ Prf.hyp1))))
        refine .orE hwin_or ?_ ?_
        · let Γw := W :: neg (k ≐ Syn.shift q) :: Δ1
          have hin : Γw ⊢[PRAAx] W := Prf.hyp0
          have hin' := by
            have hh := hin
            simp only [W, a2, m2, t2, a, m, t, shift_eq_subst, subst_rowSplitPre,
              subst_rowSplitLeft, subst_rowSplitRight] at hh
            exact hh
          have hblk := twoFlag_row_split_blockOf_bounds (Γ := Γw) A_tbl
            hi1.wk.wk hc1.wk.wk hs11.wk.wk hsumN1.wk.wk hkN.wk.wk
          have hrem_lt := (hblk.andE₂.andE₁.impE (.andI hin'.andE₁ hin'.andE₂.andE₁)).andE₂
          have hrem_lt_z := by
            have hh := hrem_lt
            simp only [zA, subst_twoFlagData] at hh
            exact hh
          have hblk_eq := blockOf_twoFlag_eq_colCellIdx (Γ := Γw)
            hp1.wk.wk hF1.wk.wk hG1.wk.wk hs11.wk.wk hkN.wk.wk
          have hrem_lt' : Γw ⊢[PRAAx] lt (rem (colCellIdx F G _ _ _ _ _ _ k) _) (Syn.shift c) :=
            lt_congr (congrAp2 remF hblk_eq (.eqRefl (Syn.shift s))) (.eqRefl (Syn.shift c)) hrem_lt_z
          have hcs := colCellIdx_spec (Γ := Γw) hp1.wk.wk hF1.wk.wk hG1.wk.wk hkN.wk.wk
          have hmem_j1 := ((interInd_ne_zero_iff F G _ _ _).mp hcs.andE₂.andE₂.andE₂).andE₂
          have hmem_j1' : Γw ⊢[PRAAx] neg (inst2 G (colVec (Syn.shift p) (Syn.shift N) (Syn.shift P) k)
              (pairT (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
                (Syn.shift zF) (Syn.shift zG) k) (Syn.shift s)).succ (Syn.shift zG)) ≐ zero) := by
            simpa only [P, shift_eq_subst, subst_twoFlagBasis] using hmem_j1
          have hstep_le := isFlag_le hG1.wk.wk (succ_le_of_lt_local hrem_lt') hc1.wk.wk
          have hv_lt := colVec_lt (Γ := Γw) (Syn.shift p) (Syn.shift N) (Syn.shift P) k h11.wk.wk
          have hmem_c : Γw ⊢[PRAAx] neg (inst2 G (colVec _ _ (Syn.shift P) k) (pairT (Syn.shift c) (Syn.shift zG)) ≐ zero) :=
            subOf_at hstep_le hv_lt hmem_j1'
          have h1w : Γw ⊢[PRAAx] le one (Syn.shift p) := (h11.wk (ψ := neg (k ≐ Syn.shift q))).wk (ψ := W)
          have hkw : Γw ⊢[PRAAx] lt k (Syn.shift N) := (hkN.wk (ψ := neg (k ≐ Syn.shift q))).wk (ψ := W)
          have hrlw : Γw ⊢[PRAAx] lt (Syn.shift rowA) (Syn.shift N) := (hrlt1.wk (ψ := neg (k ≐ Syn.shift q))).wk (ψ := W)
          have hcv := colVec_mul_eq (Γ := Γw) (p := Syn.shift p) (N := Syn.shift N) (k := Syn.shift N)
            (A := Syn.shift L_G) (P := Syn.shift P) h1w hkw
          have hcv' : Γw ⊢[PRAAx] colVec (Syn.shift p) (Syn.shift N) (Syn.shift LGP) k ≐
              mul (Syn.shift p) (Syn.shift N) (Syn.shift N) one (Syn.shift L_G)
                (colVec (Syn.shift p) (Syn.shift N) (Syn.shift P) k) := by
            simpa only [LGP, shift_eq_subst, subst_mul] using hcv
          have he := entry_colVec_eq (Γ := Γw) (M := Syn.shift LGP) (c := k) h1w hrlw
          have hz := flagBasis_coord_lower_zero (Γ := Γw) hp1.wk.wk hG1.wk.wk hc1.wk.wk
            hv_lt hmem_c hrge1.wk.wk hrlw
          have hz' : Γw ⊢[PRAAx] entry (Syn.shift p) (Syn.shift N)
              (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) one (Syn.shift L_G)
                (colVec (Syn.shift p) (Syn.shift N) (Syn.shift P) k))
              (Syn.shift rowA) zero ≐ zero := by
            simpa only [L_G, P_G, shift_eq_subst, subst_frameInverse, subst_sndT, subst_flagBasisIter] using hz
          have hfz := he.eqSymm.eqTrans ((entry_congr_all (.eqRefl _) (.eqRefl _) hcv' (.eqRefl _) (.eqRefl _)).eqTrans hz')
          exact (congrMul hfz (.eqRefl _)).eqTrans
            ((zero_mul _).eqTrans ((congrMul hfz (.eqRefl _)).eqTrans (zero_mul _)).eqSymm)
        · let Γnw := neg W :: neg (k ≐ Syn.shift q) :: Δ1
          have h1u := ((hmu.wk (ψ := neg (k ≐ Syn.shift q))).wk (ψ := neg W)).andE₂.andE₂.impE
            (.andI (hne.wk (ψ := neg W)) Prf.hyp0)
          have hne_sym : Γnw ⊢[PRAAx] neg (Syn.shift q ≐ k) :=
            .impI (((hne.wk (ψ := neg W)).wk (ψ := Syn.shift q ≐ k)).impE Prf.hyp0.eqSymm)
          have h1i := ((hu.wk (ψ := neg (k ≐ Syn.shift q))).wk (ψ := neg W)).eqTrans (eqb_of_ne hne_sym)
          exact congrMul (.eqRefl _) (h1u.eqTrans h1i.eqSymm)
    simpa only [Δ1, k, U, U1, shift_eq_subst, args, subst_pairT, subst_unit,
      subst_midUnipotent] using hstep
  have hrem_eq : Γ ⊢[PRAAx] rem _ p ≐ rem _ p := congrAp2 remF hdot (.eqRefl p)
  exact hm1.eqTrans (hrem_eq.eqTrans (hm2.eqSymm.eqTrans
    (entry_congr_all (.eqRefl p) (.eqRefl N) hrhs (.eqRefl rowA) (.eqRefl q))))

/-- 6. The `j`-th `G`-flag diagonal block of a row-`i` split `midUnipotent` shear (conjugated into
the ambient space by `P = twoFlagBasis F G`) equals `unit p w'_j`, and the shear preserves `G`. -/
theorem twoFlag_row_split_midUnipotent_flagDiagBlock_G_unit {F G : PTm 2}
    {p N r s zF zG i c j Y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s) (hj : Γ ⊢[PRAAx] lt j s)
    (hY : Γ ⊢[PRAAx] lt Y (size p
      (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))
      (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let U_P := conjugate p N P L (midUnipotent p N a m t b Y)
    Γ ⊢[PRAAx] preservesFlag G p N s U_P zG ⋏
      (flagDiagBlock G p N s zG j U_P ≐ unit p (flagStepWidthVal G p N zG j)) := by
  intro A_tbl zA a m t b P L U_P
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (m + t + b) :=
    hsumN.eqSymm.eqTrans (twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc).andE₂.andE₂
  have hmemU := twoFlag_row_split_midUnipotent_mem A_tbl hp.andE₁ hi hc hs1 hsumN hY
  have hbcP := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hU_gl : Γ ⊢[PRAAx] isGL p N (midUnipotent p N a m t b Y) :=
    midUnipotent_isGL hp hN_eq hY
  have hUP_gl : Γ ⊢[PRAAx] isGL p N U_P :=
    (isGL_conjugate_iff hp.andE₁ (basisChange_swap hp.andE₁ hbcP) hU_gl.andE₁).mpr hU_gl
  have hpresG : Γ ⊢[PRAAx] preservesFlag G p N s U_P zG := by
    have hcb : Γ ⊢[PRAAx] conjugate p N L P U_P ≐ midUnipotent p N a m t b Y :=
      conjugate_inverse hp.andE₁ hbcP.andE₂.andE₂ hU_gl.andE₁
    have hmbu_back : Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd (lexCellWidth A_tbl) lexDomMask)
        (conjugate p N L P U_P) (mbuData p (r * s) (pairT s zA) s) ≐ one :=
      (inst2_congr_left hcb).eqTrans hmemU.andE₂
    exact ((twoFlag_mbu_iff_preserves hp hF hG hs1 hUP_gl.andE₁).mp
      ((maskedBlockUpperInd_eq_one_iff _ _ _ _ _ _ _).mp hmbu_back)).andE₂
  let P_G := sndT (flagBasisIter G p N zG s)
  let L_G := frameInverse p N N P_G
  let aj := compSum (flagStepWidth G) j (flagData p N zG)
  let wj := flagStepWidthVal G p N zG j
  let bj := monus N (aj + wj)
  have hbcG := (flagBasis_spec hp hG).andE₂.andE₁
  have hfbG := flagStep_bounds hp hG hj
  have hNj := hfbG.andE₂.andE₂.andE₂
  let U := midUnipotent p N a m t b Y
  have hdb_eq : Γ ⊢[PRAAx] diagBlock p N aj wj bj (conjugate p N L_G P_G U_P) ≐ unit p wj := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (diagBlock_lt p N aj wj bj _ h1) (unit_lt wj h1) ?_
    unfold agree sameColumn
    refine .allI (.impI (.allI (.impI ?_)))
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one]
    let col : PTm (n + 2) := var 1; let row : PTm (n + 2) := var 0
    let Δ := lt row (Syn.shift (Syn.shift wj)) :: lt col (Syn.shift (Syn.shift wj)) ::
      List.map Fm.shift (List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
      fun h => (((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
        (ψ := lt col (Syn.shift (Syn.shift wj)))).wk (ψ := lt row (Syn.shift (Syn.shift wj)))
    have hp2 := lift2 hp; have h12 := lift2 h1; have hF2 := lift2 hF; have hG2 := lift2 hG
    have hi2 := lift2 hi; have hc2 := lift2 hc; have hs12 := lift2 hs1; have hj2 := lift2 hj
    have hY2 := lift2 hY; have hNj2 := lift2 hNj; have hfbG2 := lift2 hfbG
    have hbcP2 := lift2 hbcP; have hbcG2 := lift2 hbcG
    simp only [Fm.shift, Fm.subst_eq, subst_lt, subst_le, PTm.subst_add, subst_one_local,
      subst_prime_local,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp2 h12 hF2 hG2 hi2 hc2 hs12 hj2 hY2 hNj2 hfbG2 hbcP2 hbcG2
    have hr_wj : Δ ⊢[PRAAx] lt row (Syn.shift (Syn.shift wj)) := Prf.hyp0
    have hc_wj : Δ ⊢[PRAAx] lt col (Syn.shift (Syn.shift wj)) := Prf.hyp1
    let rowA := Syn.shift (Syn.shift aj) + row
    let colA := Syn.shift (Syn.shift aj) + col
    have hrowN : Δ ⊢[PRAAx] lt rowA (Syn.shift (Syn.shift N)) :=
      lt_of_lt_of_le (Order.add_lt_add_left (Syn.shift (Syn.shift aj)) hr_wj)
        (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hNj2.eqSymm)
          (le_add_right (Syn.shift (Syn.shift aj) + Syn.shift (Syn.shift wj)) (Syn.shift (Syn.shift bj))))
    have hcolN : Δ ⊢[PRAAx] lt colA (Syn.shift (Syn.shift N)) :=
      lt_of_lt_of_le (Order.add_lt_add_left (Syn.shift (Syn.shift aj)) hc_wj)
        (le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans hNj2.eqSymm)
          (le_add_right (Syn.shift (Syn.shift aj) + Syn.shift (Syn.shift wj)) (Syn.shift (Syn.shift bj))))
    have hda := diagBlock_at h12 hNj2 (conjugate_lt (Syn.shift (Syn.shift N))
      (Syn.shift (Syn.shift L_G)) (Syn.shift (Syn.shift P_G)) (Syn.shift (Syn.shift U_P)) h12) hr_wj hc_wj
    have hu_rhs : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (unit (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))) rowA colA ≐
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift wj))
          (unit (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift wj))) row col :=
      (unit_at hp2.andE₁ hrowN hcolN).eqTrans
        ((eqb_add_left_cancel (Syn.shift (Syn.shift aj)) col row).eqTrans
          (unit_at hp2.andE₁ hr_wj hc_wj).eqSymm)
    have hgoal : Δ ⊢[PRAAx] entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift wj))
        (diagBlock (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift aj)) (Syn.shift (Syn.shift wj)) (Syn.shift (Syn.shift bj))
          (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift L_G)) (Syn.shift (Syn.shift P_G)) (Syn.shift (Syn.shift U_P))))
        row col ≐
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift wj))
          (unit (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift wj))) row col := by
      refine hda.eqTrans (Prf.eqTrans ?_ hu_rhs)
      refine .orE (lt_or_le (Syn.shift (Syn.shift j)) (Syn.shift (Syn.shift c))) ?_ ?_
      · -- Case `j < c`: Helper 6a shows `U_P * v ≐ v` for `v = colVec P_G colA ∈ G_{j+1} ⊆ G_c`.
        let cjlt := lt (Syn.shift (Syn.shift j)) (Syn.shift (Syn.shift c))
        have hjc : cjlt :: Δ ⊢[PRAAx] cjlt := Prf.hyp0
        let N2 := Syn.shift (Syn.shift N)
        let v := colVec (Syn.shift (Syn.shift p)) N2 (Syn.shift (Syn.shift P_G)) colA
        have hv_lt : cjlt :: Δ ⊢[PRAAx] lt v (size (Syn.shift (Syn.shift p)) N2 one) :=
          colVec_lt _ _ _ colA h12.wk
        have hfb_j1 := hfbG2.wk (ψ := cjlt)
        simp only [Fm.subst_and, Fm.subst_eq, subst_flagBasisIter, subst_fstT, PTm.subst_add] at hfb_j1
        have hcol_djc : cjlt :: Δ ⊢[PRAAx] lt colA (fstT (flagBasisIter G _ _ _ (succ _))) :=
          lt_congr (.eqRefl colA) hfb_j1.andE₂.andE₁ (Order.add_lt_add_left _ hc_wj.wk)
        have hmem_j1 := flagBasis_prefix_col_in_subspace hp2.wk hG2.wk hj2.wk hcol_djc
        have hmem_j1' : cjlt :: Δ ⊢[PRAAx]
            neg (inst2 G v (pairT (succ (Syn.shift (Syn.shift j))) (Syn.shift (Syn.shift zG))) ≐ zero) := by
          simpa only [v, P_G, N2, shift_eq_subst, subst_sndT, subst_flagBasisIter] using hmem_j1
        have hstep_le := isFlag_le hG2.wk (succ_le_of_lt_local hjc) hc2.wk
        have hmem_c : cjlt :: Δ ⊢[PRAAx] neg (inst2 G v (pairT (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift zG))) ≐ zero) :=
          subOf_at hstep_le hv_lt hmem_j1'
        have hY2' : cjlt :: Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift Y))
            (size (Syn.shift (Syn.shift p))
              (rowSplitLeft A_tbl (Syn.shift (Syn.shift i)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift s))
                (twoFlagData (Syn.shift (Syn.shift p)) N2 (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG))))
              (rowSplitRight A_tbl (Syn.shift (Syn.shift i)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift s))
                (twoFlagData (Syn.shift (Syn.shift p)) N2 (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG))))) := by
          simpa only [A_tbl, N2, shift_eq_subst, subst_size, subst_rowSplitLeft, subst_rowSplitRight,
            subst_twoFlagData] using hY2.wk (ψ := cjlt)
        have hfix_raw := twoFlag_row_split_U_fixes_Gc_vec hp2.wk hF2.wk hG2.wk hi2.wk hc2.wk hs12.wk hY2' hv_lt hmem_c
        have hfix : cjlt :: Δ ⊢[PRAAx]
            mul (Syn.shift (Syn.shift p)) N2 N2 one (Syn.shift (Syn.shift U))
              (mul (Syn.shift (Syn.shift p)) N2 N2 one (Syn.shift (Syn.shift L)) v) ≐
            mul (Syn.shift (Syn.shift p)) N2 N2 one (Syn.shift (Syn.shift L)) v := by
          simpa only [U, L, A_tbl, zA, a, m, t, b, N2, shift_eq_subst, subst_midUnipotent,
            subst_twoFlagBasisInv, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight,
            subst_rowSplitPost, subst_twoFlagData] using hfix_raw
        let p2 := Syn.shift (Syn.shift p)
        let P2 := Syn.shift (Syn.shift P)
        let L2 := Syn.shift (Syn.shift L)
        let U2 := Syn.shift (Syn.shift U)
        have hUP_eq : cjlt :: Δ ⊢[PRAAx]
            Syn.shift (Syn.shift U_P) ≐ mul p2 N2 N2 N2 (mul p2 N2 N2 N2 P2 U2) L2 := by
          simpa only [U_P, p2, N2, P2, L2, U2, shift_eq_subst, conjugate, subst_mul] using
            (Prf.eqRefl (Γ := cjlt :: Δ) (Syn.shift (Syn.shift U_P)))
        have hbcP_lt : cjlt :: Δ ⊢[PRAAx] basisChange p2 N2 P2 L2 := by
          have hh := hbcP2.wk (ψ := cjlt)
          simpa only [p2, N2, P2, L2, P, L, shift_eq_subst, basisChange, Fm.subst_and,
            Fm.subst_eq, subst_lt, subst_size, subst_mul, subst_unit] using hh
        have hbcG_lt : cjlt :: Δ ⊢[PRAAx] basisChange p2 N2 (Syn.shift (Syn.shift P_G)) (Syn.shift (Syn.shift L_G)) := by
          have hh := hbcG2.wk (ψ := cjlt)
          simpa only [p2, N2, P_G, L_G, shift_eq_subst, basisChange, Fm.subst_and,
            Fm.subst_eq, subst_lt, subst_size, subst_mul, subst_unit] using hh
        have hUPv : cjlt :: Δ ⊢[PRAAx] mul p2 N2 N2 one (Syn.shift (Syn.shift U_P)) v ≐ v :=
          (mul_eq p2 N2 N2 one hUP_eq (.eqRefl v)).eqTrans
            (((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
                N2 N2 N2 one (mul p2 N2 N2 N2 P2 U2) L2 v h12.wk).eqTrans
              (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
                N2 N2 N2 one P2 U2 (mul p2 N2 N2 one L2 v) h12.wk)).eqTrans
            ((mul_eq p2 N2 N2 one (.eqRefl P2) hfix).eqTrans
              ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
                  N2 N2 N2 one P2 L2 v h12.wk).eqSymm.eqTrans
                ((mul_eq p2 N2 N2 one (basisChange_reverse hp2.wk.andE₁ hbcP_lt) (.eqRefl v)).eqTrans
                  (unit_mul hp2.wk.andE₁ hv_lt)))))
        have hcv1 := colVec_mul_eq (Γ := cjlt :: Δ) (p := p2) (N := N2) (k := N2)
          (A := mul p2 N2 N2 N2 (Syn.shift (Syn.shift L_G)) (Syn.shift (Syn.shift U_P)))
          (P := Syn.shift (Syn.shift P_G)) (h12.wk (ψ := cjlt)) (hcolN.wk (ψ := cjlt))
        have hcv2 : cjlt :: Δ ⊢[PRAAx] colVec p2 N2 (conjugate p2 N2 (Syn.shift (Syn.shift L_G))
            (Syn.shift (Syn.shift P_G)) (Syn.shift (Syn.shift U_P))) colA ≐
            colVec p2 N2 (unit p2 N2) colA :=
          hcv1.eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
                N2 N2 N2 one (Syn.shift (Syn.shift L_G)) (Syn.shift (Syn.shift U_P)) v (h12.wk (ψ := cjlt))).eqTrans
              ((mul_eq p2 N2 N2 one (.eqRefl _) hUPv).eqTrans
                ((colVec_mul_eq (Γ := cjlt :: Δ) (p := p2) (N := N2) (k := N2)
                    (A := Syn.shift (Syn.shift L_G)) (P := Syn.shift (Syn.shift P_G))
                    (h12.wk (ψ := cjlt)) (hcolN.wk (ψ := cjlt))).eqSymm.eqTrans
                  (colVec_congr_mat hbcG_lt.andE₂.andE₂))))
        exact (entry_colVec_eq h12.wk hrowN.wk).eqSymm.eqTrans
          ((entry_congr_all (.eqRefl _) (.eqRefl _) hcv2 (.eqRefl rowA) (.eqRefl zero)).eqTrans
            (entry_colVec_eq h12.wk hrowN.wk))
      · -- Case `c ≤ j`: Helper 6b replaces `(L_G * P) * U` with `L_G * P` in every dot-product term.
        let cjle := le (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift j))
        have hcj : cjle :: Δ ⊢[PRAAx] cjle := Prf.hyp0
        let N2 := Syn.shift (Syn.shift N)
        let p2 := Syn.shift (Syn.shift p)
        let P2 := Syn.shift (Syn.shift P)
        let L2 := Syn.shift (Syn.shift L)
        let U2 := Syn.shift (Syn.shift U)
        let P_G2 := Syn.shift (Syn.shift P_G)
        let L_G2 := Syn.shift (Syn.shift L_G)
        let h1_le : cjle :: Δ ⊢[PRAAx] le one p2 := h12.wk (ψ := cjle)
        have hfb_c := hfbG2.wk (ψ := cjle)
        simp only [Fm.subst_and, Fm.subst_eq, subst_flagBasisIter, subst_fstT] at hfb_c
        have hrow_ge_c : cjle :: Δ ⊢[PRAAx] le (fstT (flagBasisIter G p2 N2 (Syn.shift (Syn.shift zG)) (Syn.shift (Syn.shift c)))) rowA :=
          le_trans (flagBasis_dim_mono hp2.wk hG2.wk hcj (le_of_lt hj2.wk))
            (le_congr hfb_c.andE₁ (.eqRefl rowA) (le_add_right (Syn.shift (Syn.shift aj)) row))
        have hass : cjle :: Δ ⊢[PRAAx] conjugate p2 N2 L_G2 P_G2 (Syn.shift (Syn.shift U_P)) ≐
            mul p2 N2 N2 N2 (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2)
                        (mul p2 N2 N2 N2 L2 P_G2) := by
          have hUP_eq : cjle :: Δ ⊢[PRAAx] Syn.shift (Syn.shift U_P) ≐ conjugate p2 N2 P2 L2 U2 := by
            simpa only [U_P, p2, N2, P2, L2, U2, shift_eq_subst, subst_conjugate] using
              (Prf.eqRefl (Γ := cjle :: Δ) (Syn.shift (Syn.shift U_P)))
          exact (conjugate_congr_mat hUP_eq).eqTrans (conj_mul_reassoc h1_le)
        have hbcP_le : cjle :: Δ ⊢[PRAAx] basisChange p2 N2 P2 L2 := by
          have hh := hbcP2.wk (ψ := cjle)
          simpa only [p2, N2, P2, L2, P, L, shift_eq_subst, basisChange, Fm.subst_and, Fm.subst_eq,
            subst_lt, subst_size, subst_mul, subst_unit] using hh
        have hbcG_le : cjle :: Δ ⊢[PRAAx] basisChange p2 N2 P_G2 L_G2 := by
          have hh := hbcG2.wk (ψ := cjle)
          simpa only [p2, N2, P_G2, L_G2, P_G, L_G, shift_eq_subst, basisChange, Fm.subst_and,
            Fm.subst_eq, subst_lt, subst_size, subst_mul, subst_unit] using hh
        have hLGPG_unit : cjle :: Δ ⊢[PRAAx]
            mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) (mul p2 N2 N2 N2 L2 P_G2) ≐
            unit p2 N2 :=
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
              N2 N2 N2 N2 L_G2 P2 (mul p2 N2 N2 N2 L2 P_G2) h1_le).eqTrans
            (mul_eq p2 N2 N2 N2 (.eqRefl L_G2)
              (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
                N2 N2 N2 N2 P2 L2 P_G2 h1_le).eqSymm)).eqTrans
            ((mul_eq p2 N2 N2 N2 (.eqRefl L_G2)
              ((mul_eq p2 N2 N2 N2 (basisChange_reverse hp2.wk.andE₁ hbcP_le) (.eqRefl P_G2)).eqTrans
                (unit_mul hp2.wk.andE₁ hbcG_le.andE₁))).eqTrans hbcG_le.andE₂.andE₂)
        have hma1 := mul_at N2 (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2)
          (mul p2 N2 N2 N2 L2 P_G2) h1_le hrowN.wk hcolN.wk
        have hma2 := mul_at N2 (mul p2 N2 N2 N2 L_G2 P2)
          (mul p2 N2 N2 N2 L2 P_G2) h1_le hrowN.wk hcolN.wk
        have hdot : cjle :: Δ ⊢[PRAAx]
            LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p2 N2 N2
              (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2)
              (mul p2 N2 N2 N2 L2 P_G2) rowA colA ≐
            LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p2 N2 N2
              (mul p2 N2 N2 N2 L_G2 P2)
              (mul p2 N2 N2 N2 L2 P_G2) rowA colA := by
          refine LeanProofs.IPRA.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
          let Δ3 := lt (var 0) (Syn.shift N2) :: List.map Fm.shift (cjle :: Δ)
          have hqN : Δ3 ⊢[PRAAx] lt (var 0) (Syn.shift N2) := Prf.hyp0
          have lift3 : ∀ {φ : Fm PTm (n + 2)}, (cjle :: Δ ⊢[PRAAx] φ) → (Δ3 ⊢[PRAAx] Fm.shift φ) :=
            fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt (var 0) (Syn.shift N2))
          have hp3 := lift3 hp2.wk; have hF3 := lift3 hF2.wk; have hG3 := lift3 hG2.wk
          have hi3 := lift3 hi2.wk; have hc3 := lift3 hc2.wk; have hs13 := lift3 hs12.wk
          have hY3 := lift3 hY2.wk; have hrg3 := lift3 hrow_ge_c; have hrN3 := lift3 hrowN.wk
          simp only [Fm.shift, subst_lt, subst_le, subst_size, subst_one_local,
            subst_prime_local, subst_flagBasisIter, subst_fstT, subst_rowSplitLeft,
            subst_rowSplitRight, subst_twoFlagData,
            LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
            at hp3 hF3 hG3 hi3 hc3 hs13 hY3 hrg3 hrN3
          have hfa1 := factor_at (Γ := Δ3)
            (Syn.shift p2) (Syn.shift N2) (Syn.shift N2)
            (Syn.shift (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2))
            (Syn.shift (mul p2 N2 N2 N2 L2 P_G2))
            (Syn.shift rowA) (Syn.shift colA) (var 0)
          have hfa2 := factor_at (Γ := Δ3)
            (Syn.shift p2) (Syn.shift N2) (Syn.shift N2)
            (Syn.shift (mul p2 N2 N2 N2 L_G2 P2))
            (Syn.shift (mul p2 N2 N2 N2 L2 P_G2))
            (Syn.shift rowA) (Syn.shift colA) (var 0)
          have hreq_raw := twoFlag_row_split_LGP_U_row_eq hp3 hF3 hG3 hi3 hc3 hs13 hY3 hrg3 hrN3 hqN
          have hreq : Δ3 ⊢[PRAAx]
              entry (Syn.shift p2) (Syn.shift N2)
                (Syn.shift (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2))
                (Syn.shift rowA) (var 0) ≐
              entry (Syn.shift p2) (Syn.shift N2)
                (Syn.shift (mul p2 N2 N2 N2 L_G2 P2))
                (Syn.shift rowA) (var 0) := by
            simpa only [L_G2, P_G2, P2, L2, U2, p2, L_G, P_G, P, U, A_tbl, zA, a, m, t, b, N2,
              shift_eq_subst, subst_mul, subst_midUnipotent, subst_twoFlagBasis,
              subst_frameInverse, subst_sndT, subst_flagBasisIter, subst_rowSplitPre,
              subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost, subst_twoFlagData]
              using hreq_raw
          have hstep := hfa1.eqTrans ((congrMul hreq (.eqRefl _)).eqTrans hfa2.eqSymm)
          simpa only [Δ3, shift_eq_subst, args, subst_pairT, subst_mul] using hstep
        have hrem : cjle :: Δ ⊢[PRAAx]
            rem (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p2 N2 N2
              (mul p2 N2 N2 N2 (mul p2 N2 N2 N2 L_G2 P2) U2) (mul p2 N2 N2 N2 L2 P_G2) rowA colA) p2 ≐
            rem (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.dot p2 N2 N2
              (mul p2 N2 N2 N2 L_G2 P2) (mul p2 N2 N2 N2 L2 P_G2) rowA colA) p2 :=
          congrAp2 remF hdot (.eqRefl p2)
        exact (entry_congr_all (.eqRefl _) (.eqRefl _) hass (.eqRefl rowA) (.eqRefl colA)).eqTrans
          (hma1.eqTrans (hrem.eqTrans (hma2.eqSymm.eqTrans
            (entry_congr_all (.eqRefl _) (.eqRefl _) hLGPG_unit (.eqRefl rowA) (.eqRefl colA)))))
    simpa only [Δ, row, col, shift_eq_subst, subst_diagBlock, subst_conjugate, subst_unit,
      Syn.subst_var, Fin.succ_zero_eq_one] using hgoal
  exact .andI hpresG hdb_eq

/-- 7. Right multiplication by a row-`i` split `midUnipotent` shear (in the two-flag basis)
leaves every `G`-flag diagonal block `flagDiagBlock G p N s zG j A` unchanged. -/
theorem twoFlag_row_split_midUnipotent_flagDiagBlock_G_unchanged {F G : PTm 2}
    {p N r s zF zG i c j A Y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s) (hj : Γ ⊢[PRAAx] lt j s)
    (hA_lt : Γ ⊢[PRAAx] lt A (size p N N)) (hA_presG : Γ ⊢[PRAAx] preservesFlag G p N s A zG)
    (hY : Γ ⊢[PRAAx] lt Y (size p
      (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))
      (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let U_P := conjugate p N P L (midUnipotent p N a m t b Y)
    Γ ⊢[PRAAx] flagDiagBlock G p N s zG j (mul p N N N A U_P) ≐
      flagDiagBlock G p N s zG j A := by
  intro A_tbl zA a m t b P L U_P
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hu := twoFlag_row_split_midUnipotent_flagDiagBlock_G_unit hp hF hG hi hc hs1 hj hY
  have hUP_lt : Γ ⊢[PRAAx] lt U_P (size p N N) := conjugate_lt N P L _ h1
  have hm := flagDiagBlock_mul hp hG hj hA_lt hUP_lt hA_presG hu.andE₁
  have hstep := mul_eq p (flagStepWidthVal G p N zG j)
    (flagStepWidthVal G p N zG j) (flagStepWidthVal G p N zG j)
    (.eqRefl (flagDiagBlock G p N s zG j A)) hu.andE₂
  exact hm.eqTrans (hstep.eqTrans (mul_unit hp.andE₁ (diagBlock_lt _ _ _ _ _ _ h1)))

/-- Helper: right multiplication by a row-`i` split `midUnipotent` shear leaves `flagDiagBlock F`
on every other row `i' ≠ i` strictly equal to `unit p w_{i'}` (hence leaves `A * U_P`'s `i'`-th
`F`-block identical to `A`'s without needing a validity assumption on `dHF` at `i'`). -/
private theorem twoFlag_row_split_midUnipotent_flagDiagBlock_F_other_unit {F G : PTm 2}
    {p N r s zF zG i i' c Y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) (hi' : Γ ⊢[PRAAx] lt i' r)
    (hne : Γ ⊢[PRAAx] neg (i' ≐ i)) (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hY : Γ ⊢[PRAAx] lt Y (size p
      (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))
      (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let U_P := conjugate p N P L (midUnipotent p N a m t b Y)
    Γ ⊢[PRAAx] preservesFlag F p N r U_P zF ⋏
      (flagDiagBlock F p N r zF i' U_P ≐ unit p (flagStepWidthVal F p N zF i')) := by
  intro A_tbl zA a m t b P L U_P
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hN_eq : Γ ⊢[PRAAx] N ≐ a + (m + t + b) :=
    hsumN.eqSymm.eqTrans (twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc).andE₂.andE₂
  have hbcP := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hU_gl := midUnipotent_isGL hp hN_eq hY
  have hUP_gl := (isGL_conjugate_iff hp.andE₁ (basisChange_swap hp.andE₁ hbcP) hU_gl.andE₁).mpr hU_gl
  have hmemU := twoFlag_row_split_midUnipotent_mem A_tbl hp.andE₁ hi hc hs1 hsumN hY
  have hcb := conjugate_inverse hp.andE₁ hbcP.andE₂.andE₂ hU_gl.andE₁
  have hpresF : Γ ⊢[PRAAx] preservesFlag F p N r U_P zF := by
    have hmbu : Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd (lexCellWidth A_tbl) lexDomMask)
        (conjugate p N L P U_P) (mbuData p (r * s) (pairT s zA) s) ≐ one :=
      (inst2_congr_left hcb).eqTrans hmemU.andE₂
    exact ((twoFlag_mbu_iff_preserves hp hF hG hs1 hUP_gl.andE₁).mp
      ((maskedBlockUpperInd_eq_one_iff _ _ _ _ _ _ _).mp hmbu)).andE₁
  let a' := rowSplitPre A_tbl i' s zA
  let w' := rowSplitLeft A_tbl i' s s zA
  let b' := rowSplitPost A_tbl r i' s zA
  have hrb' := twoFlag_row_bounds_eq_flagStep hp hF hG hs1 hi'
  have hw'_eq := hrb'.andE₂.andE₁
  have hN'_eq := hrb'.andE₂.andE₂.andE₂
  have hother := twoFlag_row_split_other_rows_unchanged A_tbl hp.andE₁ hi hi' hne hc hs1 hsumN
    (unit_lt N h1) hY
  have hdb_U : Γ ⊢[PRAAx] diagBlock p N a' w' b' (conjugate p N L P U_P) ≐ unit p w' :=
    (diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a') (.eqRefl w') (.eqRefl b') hcb).eqTrans
      (((diagBlock_congr_all (.eqRefl p) (.eqRefl N) (.eqRefl a') (.eqRefl w') (.eqRefl b')
          (unit_mul hp.andE₁ hU_gl.andE₁).eqSymm).eqTrans hother).eqTrans
        (diagBlock_unit hp.andE₁ hN'_eq))
  have hconj4 := flagDiagBlock_conjugate_twoFlagBasis hp hF hG hs1 hi' hUP_gl.andE₁ hpresF
  have hbc_d := hconj4.andE₂.andE₂.andE₂.andE₁
  have hconj_eq := hconj4.andE₂.andE₂.andE₂.andE₂.eqSymm.eqTrans hdb_U
  have hdb_lt : Γ ⊢[PRAAx] lt (flagDiagBlock F p N r zF i' U_P) (size p w' w') :=
    lt_congr (.eqRefl _) (by ipra_rw [hw'_eq] using [subst_size]) (diagBlock_lt _ _ _ _ _ _ h1)
  have hF_unit_w' : Γ ⊢[PRAAx] flagDiagBlock F p N r zF i' U_P ≐ unit p w' :=
    (conjugate_inverse hp.andE₁ (basisChange_reverse hp.andE₁ hbc_d) hdb_lt).eqSymm.eqTrans
      ((conjugate_congr_mat hconj_eq).eqTrans
        ((mul_eq p w' w' w' (mul_unit hp.andE₁ hbc_d.andE₁) (.eqRefl _)).eqTrans
          (basisChange_reverse hp.andE₁ hbc_d)))
  have hunit_eq : Γ ⊢[PRAAx] unit p w' ≐ unit p (flagStepWidthVal F p N zF i') := by
    ipra_rw [hw'_eq] using [subst_unit]
  exact .andI hpresF (hF_unit_w'.eqTrans hunit_eq)

/-- 8. Evaluation and single-factor extraction of `flagPrimaryProd`. -/
theorem flagPrimaryProd_val (F dH : PTm 2) {p N r zF A zD i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] ZT.eq (flagPrimaryProd F dH p N r zF A zD)
      (primaryValue p (flagStepWidthVal F p N zF i)
          (fstT (inst2 dH i zD)) (sndT (inst2 dH i zD))
          (flagDiagBlock F p N r zF i A) *
        zprod (skipFactorZB (flagStepPrimaryZB F dH)) r
          (pairT i (flagPrimaryProdData p N r zF A zD))) :=
  zt_eq_trans (zprod_extract_factor (flagStepPrimaryZB F dH) hi)
    (zt_mul_congr (flagStepPrimaryZB_val F dH p N r zF A zD i) zt_eq_refl)

/-- 9. Factorization of `twoFlagPrimaryPairZB` along a row-`i` split `midUnipotent` coset:
all `F`-factors with `i' ≠ i` and all `G`-factors are invariant, leaving only the `i`-th
`F`-block primary weight times the fixed cofactor `twoFlagSkipProdZB`. -/
theorem twoFlag_row_split_midUnipotent_flagPrimary_factor {F G dHF dHG : PTm 2}
    {p N r s zF zG i c zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G)
    let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA
    let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA
    let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let zf := twoFlagPrimaryPairData p N r zF s zG zDF zDG
    let zK := pairT i zf
    let d := fstT (inst2 dHF i zDF)
    let H := sndT (inst2 dHF i zDF)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p m t))) ⟶
        ZT.eq ((twoFlagPrimaryPairZB F G dHF dHG).val
            (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 1)
              (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift L))
                (midUnipotent (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                  (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift m))
                  (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0))))
            (Syn.shift (Syn.shift zf)))
          ((twoFlagSkipProdZB F G dHF dHG).val (var 1) (Syn.shift (Syn.shift zK)) *
            primaryValue (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift (m + t)))
              (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift H))
              (diagBlock (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift (m + t))) (Syn.shift (Syn.shift b))
                (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                  (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift P))
                  (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                    (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 1)
                    (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                      (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift L))
                      (midUnipotent (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                        (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift m))
                        (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0))))))))) := by
  intro A_tbl zA a m t b P L zf zK d H
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r * s) (pairT s zA) ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hsp_c := twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc
  have hsp_s := twoFlag_row_split_sum_eq A_tbl (zA := zA) hi (le_refl s)
  have ht0 : Γ ⊢[PRAAx] rowSplitRight A_tbl i s s zA ≐ zero :=
    (congrAp2 (sumF (offB (lexCellWidth A_tbl))) (monus_self s) (.eqRefl _)).eqTrans (sum_zero _ _)
  have hmt_eq_w : Γ ⊢[PRAAx] m + t ≐ rowSplitLeft A_tbl i s s zA := by
    have h1' : Γ ⊢[PRAAx] a + (m + t) ≐ a + (rowSplitLeft A_tbl i s s zA + zero) :=
      hsp_c.andE₂.andE₁.eqSymm.eqTrans (hsp_s.andE₂.andE₁.eqTrans
        (congrAdd (.eqRefl a) (congrAdd (.eqRefl _) ht0)))
    exact add_left_cancel (h1'.eqTrans (congrAdd (.eqRefl a) (add_zero _)))
  refine .allI (.impI (.impI (.allI (.impI ?_))))
  simp only [List.map_cons, Fm.shift, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var,
    Fin.succ_zero_eq_one]
  let A : PTm (n + 2) := var 1; let Y : PTm (n + 2) := var 0
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let r2 := Syn.shift (Syn.shift r); let s2 := Syn.shift (Syn.shift s)
  let zF2 := Syn.shift (Syn.shift zF); let zG2 := Syn.shift (Syn.shift zG)
  let zDF2 := Syn.shift (Syn.shift zDF); let zDG2 := Syn.shift (Syn.shift zDG)
  let i2 := Syn.shift (Syn.shift i); let c2 := Syn.shift (Syn.shift c)
  let zA2 := twoFlagData p2 N2 zF2 zG2
  let a2 := rowSplitPre A_tbl i2 s2 zA2; let m2 := rowSplitLeft A_tbl i2 c2 s2 zA2
  let t2 := rowSplitRight A_tbl i2 c2 s2 zA2; let b2 := rowSplitPost A_tbl r2 i2 s2 zA2
  let P2 := twoFlagBasis F G p2 N2 r2 s2 zF2 zG2
  let L2 := twoFlagBasisInv F G p2 N2 r2 s2 zF2 zG2
  let d2 := fstT (inst2 dHF i2 zDF2); let H2 := sndT (inst2 dHF i2 zDF2)
  let Δ := lt Y (Syn.shift (Syn.shift (size p m t))) ::
    (inst2 (twoFlagJointStabInd F G) A (Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG))) ≐ one) ::
    lt A (Syn.shift (Syn.shift (size p N N))) ::
    List.map Fm.shift (List.map Fm.shift Γ)
  have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
      (Δ ⊢[PRAAx] Fm.shift (Fm.shift φ)) :=
    fun h => ((((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk
      (ψ := lt A (Syn.shift (Syn.shift (size p N N))))).wk
      (ψ := inst2 (twoFlagJointStabInd F G) A (Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG))) ≐ one)).wk
      (ψ := lt Y (Syn.shift (Syn.shift (size p m t))))
  have hp2 := lift2 hp; have h12 := lift2 h1; have hF2 := lift2 hF; have hG2 := lift2 hG
  have hi2 := lift2 hi; have hc2 := lift2 hc; have hs12 := lift2 hs1; have hv2 := lift2 hv
  have hsumN2 := lift2 hsumN; have hmt_w2 := lift2 hmt_eq_w; have hsp_c2 := lift2 hsp_c
  simp only [Fm.shift, Fm.subst_eq, subst_lt, subst_le, subst_one_local, subst_prime_local,
    LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
    at hp2 h12 hF2 hG2 hi2 hc2 hs12 hsumN2 hmt_w2 hsp_c2
  simp only [Fm.shift, subst_fstT, subst_sndT, subst_inst2,
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.subst_valid] at hv2
  simp only [zA, subst_compSum_local, PTm.subst_mul, subst_pairT, subst_twoFlagData] at hsumN2
  simp only [zA, Fm.subst_and, Fm.subst_eq, subst_compSum_local, PTm.subst_mul, subst_pairT,
    PTm.subst_add, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost,
    subst_twoFlagData] at hsp_c2
  simp only [m, t, zA, PTm.subst_add, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData] at hmt_w2
  have hA_lt : Δ ⊢[PRAAx] lt A (size p2 N2 N2) :=
    by simpa only [Δ, A, p2, N2, shift_eq_subst, subst_size] using Prf.hyp2
  have hA_ind : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A
      (twoFlagJointStabData p2 N2 r2 s2 zF2 zG2) ≐ one :=
    by simpa only [Δ, A, p2, N2, r2, s2, zF2, zG2, shift_eq_subst, twoFlagJointStabData,
      subst_pairT] using Prf.hyp1
  have hY_lt : Δ ⊢[PRAAx] lt Y (size p2 m2 t2) :=
    by simpa only [Δ, Y, p2, m2, t2, m, t, zA2, zA, i2, c2, s2, N2, zF2, zG2, shift_eq_subst,
      subst_size, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData] using Prf.hyp0
  have hA_stab := (twoFlagJointStabInd_eq_one_iff hp2 hF2 hG2 hA_lt).mp hA_ind
  have hA_presF := hA_stab.andE₂.andE₁
  have hA_presG := hA_stab.andE₂.andE₂
  let U := midUnipotent p2 N2 a2 m2 t2 b2 Y
  let U_P := conjugate p2 N2 P2 L2 U
  let AU := mul p2 N2 N2 N2 A U_P
  have hbcP2 := (twoFlagBasis_spec hp2 hF2 hG2).andE₂.andE₁
  have hN_sp : Δ ⊢[PRAAx] N2 ≐ a2 + (m2 + t2 + b2) := hsumN2.eqSymm.eqTrans hsp_c2.andE₂.andE₂
  have hU_gl := midUnipotent_isGL hp2 hN_sp hY_lt
  have hUP_gl := (isGL_conjugate_iff hp2.andE₁ (basisChange_swap hp2.andE₁ hbcP2) hU_gl.andE₁).mpr hU_gl
  have hAU_lt : Δ ⊢[PRAAx] lt AU (size p2 N2 N2) := mul_lt N2 N2 N2 A U_P h12
  have hmemU := twoFlag_row_split_midUnipotent_mem A_tbl hp2.andE₁ hi2 hc2 hs12 hsumN2 hY_lt
  have hUP_stab : Δ ⊢[PRAAx] preservesFlag F p2 N2 r2 U_P zF2 ⋏ preservesFlag G p2 N2 s2 U_P zG2 := by
    have hcb := conjugate_inverse hp2.andE₁ hbcP2.andE₂.andE₂ hU_gl.andE₁
    have hmbu : Δ ⊢[PRAAx] inst2 (maskedBlockUpperInd (lexCellWidth A_tbl) lexDomMask)
        (conjugate p2 N2 L2 P2 U_P) (mbuData p2 (r2 * s2) (pairT s2 zA2) s2) ≐ one :=
      (inst2_congr_left hcb).eqTrans hmemU.andE₂
    exact (twoFlag_mbu_iff_preserves hp2 hF2 hG2 hs12 hUP_gl.andE₁).mp
      ((maskedBlockUpperInd_eq_one_iff (lexCellWidth A_tbl) lexDomMask p2 (r2 * s2)
        (pairT s2 zA2) s2 (conjugate p2 N2 L2 P2 U_P)).mp hmbu)
  have hAU_presF : Δ ⊢[PRAAx] preservesFlag F p2 N2 r2 AU zF2 := by
    have h1' := (twoFlag_mbu_iff_preserves hp2 hF2 hG2 hs12 hA_lt).mpr hA_stab.andE₂
    have h2' := (twoFlag_mbu_iff_preserves hp2 hF2 hG2 hs12 hUP_gl.andE₁).mpr hUP_stab
    have hmul_mbu := maskedBlockUpper_mul (lexCellWidth A_tbl) lexDomMask h12
      (lexDomMask_isTransitive (r2 * s2) s2) h1' h2'
    have hmul_dim := mul_congr_dims (p := p2)
      (A := conjugate p2 N2 L2 P2 A) (B := conjugate p2 N2 L2 P2 U_P) hsumN2
    have hcm := conjugate_mul_compat hp2.andE₁ hbcP2 hA_lt hUP_gl.andE₁
    exact ((twoFlag_mbu_iff_preserves hp2 hF2 hG2 hs12 hAU_lt).mp
      (isMaskedBlockUpper_congr_mat (hmul_dim.eqTrans hcm.eqSymm) hmul_mbu)).andE₁
  have hlhs := twoFlagPrimaryPairZB_val (Γ := Δ) F G dHF dHG p2 N2 r2 zF2 s2 zG2 zDF2 zDG2 AU
  have hpf_fac := flagPrimaryProd_val (Γ := Δ) F dHF
    (p := p2) (N := N2) (r := r2) (zF := zF2) (A := AU) (zD := zDF2) hi2
  have hK_val := twoFlagSkipProdZB_val (Γ := Δ) F G dHF dHG p2 N2 r2 zF2 s2 zG2 zDF2 zDG2 i2 A
  have hskip_eq : Δ ⊢[PRAAx] ZT.eq
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) r2
        (pairT i2 (flagPrimaryProdData p2 N2 r2 zF2 AU zDF2)))
      (zprod (skipFactorZB (flagStepPrimaryZB F dHF)) r2
        (pairT i2 (flagPrimaryProdData p2 N2 r2 zF2 A zDF2))) := by
    refine zprod_ext _ _ (.allI (.impI ?_))
    let i' : PTm (n + 3) := var 0
    let Δ3 := lt i' (Syn.shift r2) :: List.map Fm.shift Δ
    have hi' : Δ3 ⊢[PRAAx] lt i' (Syn.shift r2) := Prf.hyp0
    have lift3 : ∀ {φ : Fm PTm (n + 2)}, (Δ ⊢[PRAAx] φ) → (Δ3 ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt i' (Syn.shift r2))
    have hp3 := lift3 hp2; have h13 := lift3 h12; have hF3 := lift3 hF2; have hG3 := lift3 hG2
    have hi3 := lift3 hi2; have hc3 := lift3 hc2; have hs13 := lift3 hs12
    have hY3 := lift3 hY_lt; have hA3 := lift3 hA_lt
    have hApF3 := lift3 hA_presF
    simp only [Fm.shift, m2, t2, zA2, subst_lt, subst_le, subst_size, subst_one_local,
      subst_prime_local, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp3 h13 hF3 hG3 hi3 hc3 hs13 hY3 hA3 hApF3
    have hstep : Δ3 ⊢[PRAAx] ZT.eq
        ((skipFactorZB (flagStepPrimaryZB F dHF)).val i'
          (pairT (Syn.shift i2) (flagPrimaryProdData (Syn.shift p2) (Syn.shift N2) (Syn.shift r2)
            (Syn.shift zF2) (Syn.shift AU) (Syn.shift zDF2))))
        ((skipFactorZB (flagStepPrimaryZB F dHF)).val i'
          (pairT (Syn.shift i2) (flagPrimaryProdData (Syn.shift p2) (Syn.shift N2) (Syn.shift r2)
            (Syn.shift zF2) (Syn.shift A) (Syn.shift zDF2)))) := by
      refine .orE (eq_or_ne i' (Syn.shift i2)) ?_ ?_
      · let eqf := i' ≐ Syn.shift i2
        have heq : eqf :: Δ3 ⊢[PRAAx] eqf := Prf.hyp0
        exact zt_eq_trans (skipFactorZB_eq (Γ := eqf :: Δ3) _ heq)
          (zt_eq_symm (skipFactorZB_eq (Γ := eqf :: Δ3) _ heq))
      · let nef := neg (i' ≐ Syn.shift i2)
        have hne : nef :: Δ3 ⊢[PRAAx] nef := Prf.hyp0
        have h1_s := skipFactorZB_ne (Γ := nef :: Δ3) (flagStepPrimaryZB F dHF)
          (x := flagPrimaryProdData (Syn.shift p2) (Syn.shift N2) (Syn.shift r2)
            (Syn.shift zF2) (Syn.shift AU) (Syn.shift zDF2)) hne
        have h2_s := skipFactorZB_ne (Γ := nef :: Δ3) (flagStepPrimaryZB F dHF)
          (x := flagPrimaryProdData (Syn.shift p2) (Syn.shift N2) (Syn.shift r2)
            (Syn.shift zF2) (Syn.shift A) (Syn.shift zDF2)) hne
        have hfv1 := flagStepPrimaryZB_val (Γ := nef :: Δ3) F dHF
          (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift zF2)
          (Syn.shift AU) (Syn.shift zDF2) i'
        have hfv2 := flagStepPrimaryZB_val (Γ := nef :: Δ3) F dHF
          (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift zF2)
          (Syn.shift A) (Syn.shift zDF2) i'
        have hu_other := twoFlag_row_split_midUnipotent_flagDiagBlock_F_other_unit
          hp3.wk hF3.wk hG3.wk hi3.wk hi'.wk hne hc3.wk hs13.wk hY3.wk
        have hAU3_eq : nef :: Δ3 ⊢[PRAAx]
            Syn.shift AU ≐ mul (Syn.shift p2) (Syn.shift N2) (Syn.shift N2) (Syn.shift N2)
              (Syn.shift A)
              (conjugate (Syn.shift p2) (Syn.shift N2)
                (twoFlagBasis F G (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift s2) (Syn.shift zF2) (Syn.shift zG2))
                (twoFlagBasisInv F G (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift s2) (Syn.shift zF2) (Syn.shift zG2))
                (midUnipotent (Syn.shift p2) (Syn.shift N2)
                  (rowSplitPre A_tbl (Syn.shift i2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
                  (rowSplitLeft A_tbl (Syn.shift i2) (Syn.shift c2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
                  (rowSplitRight A_tbl (Syn.shift i2) (Syn.shift c2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
                  (rowSplitPost A_tbl (Syn.shift r2) (Syn.shift i2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
                  (Syn.shift Y))) := by
          simpa only [AU, U_P, U, P2, L2, a2, m2, t2, b2, zA2, shift_eq_subst, subst_mul,
            subst_conjugate, subst_midUnipotent, subst_twoFlagBasis, subst_twoFlagBasisInv,
            subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost,
            subst_twoFlagData] using (Prf.eqRefl (Γ := nef :: Δ3) (Syn.shift AU))
        have hdb_eq := (congr_flagDiagBlock hAU3_eq).eqTrans
          ((flagDiagBlock_mul hp3.wk hF3.wk hi'.wk hA3.wk
            (mul_lt (Syn.shift N2) (Syn.shift N2) (Syn.shift N2) _ _ h13.wk)
            hApF3.wk hu_other.andE₁).eqTrans
            ((mul_eq _ _ _ _ (.eqRefl _) hu_other.andE₂).eqTrans
              (mul_unit hp3.wk.andE₁ (diagBlock_lt _ _ _ _ _ _ h13.wk))))
        have hprim_eq := primaryValue_congr_all
          (.eqRefl (Syn.shift p2))
          (.eqRefl (flagStepWidthVal F (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) i'))
          (.eqRefl (fstT (inst2 dHF i' (Syn.shift zDF2))))
          (.eqRefl (sndT (inst2 dHF i' (Syn.shift zDF2))))
          hdb_eq
        exact zt_eq_trans h1_s (zt_eq_trans (zt_eq_trans hfv1 (zt_eq_trans hprim_eq (zt_eq_symm hfv2))) (zt_eq_symm h2_s))
    simpa only [Δ3, shift_eq_subst, flagPrimaryProdData, subst_pairT] using hstep
  have hG_eq : Δ ⊢[PRAAx] ZT.eq
      (flagPrimaryProd G dHG p2 N2 s2 zG2 AU zDG2)
      (flagPrimaryProd G dHG p2 N2 s2 zG2 A zDG2) := by
    refine zprod_ext _ _ (.allI (.impI ?_))
    let j' : PTm (n + 3) := var 0
    let Δ3 := lt j' (Syn.shift s2) :: List.map Fm.shift Δ
    have hj' : Δ3 ⊢[PRAAx] lt j' (Syn.shift s2) := Prf.hyp0
    have lift3 : ∀ {φ : Fm PTm (n + 2)}, (Δ ⊢[PRAAx] φ) → (Δ3 ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt j' (Syn.shift s2))
    have hp3 := lift3 hp2; have hF3 := lift3 hF2; have hG3 := lift3 hG2
    have hi3 := lift3 hi2; have hc3 := lift3 hc2; have hs13 := lift3 hs12
    have hA3 := lift3 hA_lt; have hApG3 := lift3 hA_presG; have hY3 := lift3 hY_lt
    simp only [Fm.shift, m2, t2, zA2, subst_lt, subst_le, subst_size, subst_one_local,
      subst_prime_local, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_preservesFlag]
      at hp3 hF3 hG3 hi3 hc3 hs13 hA3 hApG3 hY3
    have h1_g := flagStepPrimaryZB_val (Γ := Δ3) G dHG
      (Syn.shift p2) (Syn.shift N2) (Syn.shift s2) (Syn.shift zG2)
      (Syn.shift AU) (Syn.shift zDG2) j'
    have h2_g := flagStepPrimaryZB_val (Γ := Δ3) G dHG
      (Syn.shift p2) (Syn.shift N2) (Syn.shift s2) (Syn.shift zG2)
      (Syn.shift A) (Syn.shift zDG2) j'
    have hdb_g := twoFlag_row_split_midUnipotent_flagDiagBlock_G_unchanged
      hp3 hF3 hG3 hi3 hc3 hs13 hj' hA3 hApG3 hY3
    have hAU3_eq : Δ3 ⊢[PRAAx]
        Syn.shift AU ≐ mul (Syn.shift p2) (Syn.shift N2) (Syn.shift N2) (Syn.shift N2)
          (Syn.shift A)
          (conjugate (Syn.shift p2) (Syn.shift N2)
            (twoFlagBasis F G (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift s2) (Syn.shift zF2) (Syn.shift zG2))
            (twoFlagBasisInv F G (Syn.shift p2) (Syn.shift N2) (Syn.shift r2) (Syn.shift s2) (Syn.shift zF2) (Syn.shift zG2))
            (midUnipotent (Syn.shift p2) (Syn.shift N2)
              (rowSplitPre A_tbl (Syn.shift i2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
              (rowSplitLeft A_tbl (Syn.shift i2) (Syn.shift c2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
              (rowSplitRight A_tbl (Syn.shift i2) (Syn.shift c2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
              (rowSplitPost A_tbl (Syn.shift r2) (Syn.shift i2) (Syn.shift s2) (twoFlagData (Syn.shift p2) (Syn.shift N2) (Syn.shift zF2) (Syn.shift zG2)))
              (Syn.shift Y))) := by
      simpa only [AU, U_P, U, P2, L2, a2, m2, t2, b2, zA2, shift_eq_subst, subst_mul,
        subst_conjugate, subst_midUnipotent, subst_twoFlagBasis, subst_twoFlagBasisInv,
        subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost,
        subst_twoFlagData] using (Prf.eqRefl (Γ := Δ3) (Syn.shift AU))
    have hstep := zt_eq_trans h1_g (zt_eq_trans
      (primaryValue_congr_all (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
        ((congr_flagDiagBlock hAU3_eq).eqTrans hdb_g))
      (zt_eq_symm h2_g))
    simpa only [Δ3, shift_eq_subst, flagPrimaryProdData, subst_pairT] using hstep
  have hfi_eq : Δ ⊢[PRAAx] ZT.eq
      (primaryValue p2 (flagStepWidthVal F p2 N2 zF2 i2) d2 H2 (flagDiagBlock F p2 N2 r2 zF2 i2 AU))
      (primaryValue p2 (m2 + t2) d2 H2 (diagBlock p2 N2 a2 (m2 + t2) b2 (conjugate p2 N2 L2 P2 AU))) := by
    have h1' := primaryValue_flagDiagBlock_eq_twoFlag hp2 hF2 hG2 hs12 hv2 hi2 hAU_lt hAU_presF
    have h2' := primaryValue_congr_all (.eqRefl p2) hmt_w2 (.eqRefl d2) (.eqRefl H2)
      (diagBlock_congr_all (.eqRefl p2) (.eqRefl N2) (.eqRefl a2) hmt_w2 (.eqRefl b2)
        (.eqRefl (conjugate p2 N2 L2 P2 AU)))
    exact zt_eq_trans (zt_eq_symm h1') (zt_eq_symm h2')
  have hres : Δ ⊢[PRAAx] ZT.eq
      ((twoFlagPrimaryPairZB F G dHF dHG).val AU
        (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2))
      ((twoFlagSkipProdZB F G dHF dHG).val A
          (pairT i2 (twoFlagPrimaryPairData p2 N2 r2 zF2 s2 zG2 zDF2 zDG2)) *
        primaryValue p2 (m2 + t2) d2 H2
          (diagBlock p2 N2 a2 (m2 + t2) b2 (conjugate p2 N2 L2 P2 AU))) := by
    apply ZT.derive
    simp only [i2, d2, H2, shift_eq_subst] at hskip_eq hK_val hfi_eq ⊢
    rw [ZT.toZ_eq hlhs, ZT.toZ_mul, ZT.toZ_eq hpf_fac, ZT.toZ_mul, ZT.toZ_eq hskip_eq,
      ZT.toZ_eq hG_eq, ZT.toZ_eq hfi_eq, ZT.toZ_mul, ZT.toZ_eq hK_val, ZT.toZ_mul]
    ring
  simpa only [Δ, A, Y, AU, U_P, U, P2, L2, P, L, a2, m2, t2, b2, a, m, t, b, zA2, zA, p2, N2, r2, s2,
    zF2, zG2, i2, c2, zDF2, zDG2, zf, zK, d2, H2, d, H, shift_eq_subst, subst_mul,
    subst_conjugate, subst_midUnipotent, subst_twoFlagBasis, subst_twoFlagBasisInv,
    subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost,
    subst_twoFlagData, twoFlagPrimaryPairData, subst_pairT, PTm.subst_add,
    subst_fstT, subst_sndT, subst_inst2, subst_one_local] using hres

/-! ## Section 3 — Concrete two-flag primary pairing vanishing (3 theorems) -/

/-- 10. Split-row vanishing of the concrete two-flag primary pairing over `twoFlagJointStabInd F G`. -/
theorem twoFlag_primary_pairing_split_row_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG i c zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r)
    (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF)))
    (hm : Γ ⊢[PRAAx] le one (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))
    (ht : Γ ⊢[PRAAx] le one (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG))) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) :=
  twoFlag_split_row_stabilizer_cancel
    (twoFlagPrimaryPairZB F G dHF dHG) (twoFlagSkipProdZB F G dHF dHG)
    hp hF hG hv hi hc hs1 hm ht
    (twoFlag_row_split_midUnipotent_flagPrimary_factor hp hF hG hi hc hs1 hv)

/-- 11. Symmetric split-column vanishing of the concrete two-flag primary pairing over
`twoFlagJointStabInd F G`. -/
theorem twoFlag_primary_pairing_split_col_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG j c' zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hj : Γ ⊢[PRAAx] lt j s)
    (hc' : Γ ⊢[PRAAx] le c' r) (hr1 : Γ ⊢[PRAAx] le one r)
    (hv : Γ ⊢[PRAAx] valid p (fstT (inst2 dHG j zDG)) (sndT (inst2 dHG j zDG)))
    (hm : Γ ⊢[PRAAx] le one (rowSplitLeft (cellDimBody (twoFlagDimTable G F)) j c' r (twoFlagData p N zG zF)))
    (ht : Γ ⊢[PRAAx] le one (rowSplitRight (cellDimBody (twoFlagDimTable G F)) j c' r (twoFlagData p N zG zF))) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) := by
  have hswap := twoFlag_primary_pairing_split_row_zero (dHF := dHG) (dHG := dHF)
    (zDF := zDG) (zDG := zDF) hp hG hF hj hc' hr1 hv hm ht
  have heq : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      ((indScaleZB (twoFlagJointStabInd G F) (twoFlagPrimaryPairZB G F dHG dHF)).sum (size p N N)
        (pairT (twoFlagJointStabData p N s r zG zF) (twoFlagPrimaryPairData p N s zG r zF zDG zDF))) := by
    apply ZT.derive
    refine ZB.toZ_sum_congr _ _ _ _ (size p N N) (.allI (.impI ?_))
    let A : PTm (n + 1) := var 0
    let Δ := lt A (Syn.shift (size p N N)) :: List.map Fm.shift Γ
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt A (Syn.shift (size p N N)))
    have hp1 := lift1 hp; have hF1 := lift1 hF; have hG1 := lift1 hG
    simp only [Fm.shift, subst_prime_local,
      LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat.subst_isFlag]
      at hp1 hF1 hG1
    have hA1 : Δ ⊢[PRAAx] lt A (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :=
      by simpa only [Δ, A, shift_eq_subst, subst_size] using Prf.hyp0
    have hind_eq_raw : Δ ⊢[PRAAx]
        inst2 (twoFlagJointStabInd F G) A
          (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
            (Syn.shift zF) (Syn.shift zG)) ≐
        inst2 (twoFlagJointStabInd G F) A
          (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift r)
            (Syn.shift zG) (Syn.shift zF)) := by
      have hb1 := twoFlagJointStabInd_cases (Γ := Δ) F G
        (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) A
      have hb2 := twoFlagJointStabInd_cases (Γ := Δ) G F
        (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift r) (Syn.shift zG) (Syn.shift zF) A
      refine .orE hb1 ?_ ?_
      · let c0 := inst2 (twoFlagJointStabInd F G) A
            (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG)) ≐ zero
        let c0_gf := inst2 (twoFlagJointStabInd G F) A
            (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift r)
              (Syn.shift zG) (Syn.shift zF)) ≐ zero
        let c1_gf := inst2 (twoFlagJointStabInd G F) A
            (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift r)
              (Syn.shift zG) (Syn.shift zF)) ≐ one
        have h0 : c0 :: Δ ⊢[PRAAx] c0 := Prf.hyp0
        refine .orE hb2.wk (h0.wk.eqTrans (Prf.hyp0 (φ := c0_gf)).eqSymm) ?_
        have h1_gf : c1_gf :: c0 :: Δ ⊢[PRAAx] c1_gf := Prf.hyp0
        have h1' := (twoFlagJointStabInd_eq_one_iff hp1.wk.wk hG1.wk.wk hF1.wk.wk hA1.wk.wk).mp h1_gf
        have h2' := (twoFlagJointStabInd_eq_one_iff hp1.wk.wk hF1.wk.wk hG1.wk.wk hA1.wk.wk).mpr
          (.andI h1'.andE₁ (.andI h1'.andE₂.andE₂ h1'.andE₂.andE₁))
        exact one_ne_zero _ (h2'.eqSymm.eqTrans h0.wk)
      · let c1_fg := inst2 (twoFlagJointStabInd F G) A
            (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG)) ≐ one
        have h1_fg : c1_fg :: Δ ⊢[PRAAx] c1_fg := Prf.hyp0
        have h1' := (twoFlagJointStabInd_eq_one_iff hp1.wk hF1.wk hG1.wk hA1.wk).mp h1_fg
        have h2' := (twoFlagJointStabInd_eq_one_iff hp1.wk hG1.wk hF1.wk hA1.wk).mpr
          (.andI h1'.andE₁ (.andI h1'.andE₂.andE₂ h1'.andE₂.andE₁))
        exact h1_fg.eqTrans h2'.eqSymm
    have hind_eq : Δ ⊢[PRAAx]
        inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐
        inst2 (twoFlagJointStabInd G F) A (Syn.shift (twoFlagJointStabData p N s r zG zF)) := by
      simpa only [shift_eq_subst, twoFlagJointStabData, subst_pairT] using hind_eq_raw
    have hval1 := twoFlagPrimaryPairZB_val (Γ := Δ) F G dHF dHG
      (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF)
      (Syn.shift s) (Syn.shift zG) (Syn.shift zDF) (Syn.shift zDG) A
    have hval1' : Δ ⊢[PRAAx] ZT.eq
        ((twoFlagPrimaryPairZB F G dHF dHG).val A
          (Syn.shift (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
        (flagPrimaryProd F dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) A (Syn.shift zDF) *
         flagPrimaryProd G dHG (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG) A (Syn.shift zDG)) := by
      simpa only [shift_eq_subst, twoFlagPrimaryPairData, subst_pairT] using hval1
    have hval2 := twoFlagPrimaryPairZB_val (Γ := Δ) G F dHG dHF
      (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG)
      (Syn.shift r) (Syn.shift zF) (Syn.shift zDG) (Syn.shift zDF) A
    have hval2' : Δ ⊢[PRAAx] ZT.eq
        ((twoFlagPrimaryPairZB G F dHG dHF).val A
          (Syn.shift (twoFlagPrimaryPairData p N s zG r zF zDG zDF)))
        (flagPrimaryProd G dHG (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG) A (Syn.shift zDG) *
         flagPrimaryProd F dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) A (Syn.shift zDF)) := by
      simpa only [shift_eq_subst, twoFlagPrimaryPairData, subst_pairT] using hval2
    have hsc1 := indScaleZB_val (Γ := Δ) (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG) A
      (Syn.shift (twoFlagJointStabData p N r s zF zG))
      (Syn.shift (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
    have hsc2 := indScaleZB_val (Γ := Δ) (twoFlagJointStabInd G F) (twoFlagPrimaryPairZB G F dHG dHF) A
      (Syn.shift (twoFlagJointStabData p N s r zG zF))
      (Syn.shift (twoFlagPrimaryPairData p N s zG r zF zDG zDF))
    apply ZT.derive
    rw [shift_pairT_local, shift_pairT_local,
      ZT.toZ_eq hsc1, ZT.toZ_mul, ZT.toZ_eq hval1', ZT.toZ_mul,
      ZT.toZ_eq hsc2, ZT.toZ_mul, ZT.toZ_eq hval2', ZT.toZ_mul,
      ZT.toZ_ofNat, ZT.toZ_ofNat, natEq hind_eq]
    ring
  exact zt_eq_trans heq hswap

/-- 12. Vanishing of the concrete two-flag primary pairing when row `i` and column `j` share
a single nonzero intersection cell `(i, j)` of positive width (`w_F,i ≥ 1`) and carry distinct
valid primary labels `(dF_i, HF_i) ≠ (dG_j, HG_j)`. -/
theorem twoFlag_primary_pairing_distinct_matched_zero {F G dHF dHG : PTm 2}
    {p N r s zF zG i j zDF zDG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hvF : Γ ⊢[PRAAx] valid p (fstT (inst2 dHF i zDF)) (sndT (inst2 dHF i zDF)))
    (hvG : Γ ⊢[PRAAx] valid p (fstT (inst2 dHG j zDG)) (sndT (inst2 dHG j zDG)))
    (hw1 : Γ ⊢[PRAAx] le one (flagStepWidthVal F p N zF i))
    (hw_eq : Γ ⊢[PRAAx] flagStepWidthVal F p N zF i ≐ flagStepWidthVal G p N zG j)
    (hconj_match :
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
                (Syn.shift (Syn.shift (Syn.shift i))) (var 2)))))))
    (hne : Γ ⊢[PRAAx] neg (fstT (inst2 dHF i zDF) ≐ fstT (inst2 dHG j zDG) ⋏
      sndT (inst2 dHF i zDF) ≐ sndT (inst2 dHG j zDG))) :
    Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
      (ZT.ofNat zero) := by
  let _ := hF; let _ := hG
  have h1 := le_trans Common.one_le_two hp.andE₁
  apply ZT.derive
  have hz_sum : ZT.toZ Γ
      ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG))) =
      ZT.toZ Γ ((0 : ZB).sum (size p N N) zero) := by
    refine ZB.toZ_sum_congr
      (indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG))
      (0 : ZB)
      (pairT (twoFlagJointStabData p N r s zF zG) (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
      zero (size p N N) (.allI (.impI ?_))
    let A : PTm (n + 1) := var 0
    let Δ := lt A (Syn.shift (size p N N)) :: List.map Fm.shift Γ
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] Fm.shift φ) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt A (Syn.shift (size p N N)))
    have h11 := lift1 h1
    have hi1 := lift1 hi; have hj1 := lift1 hj
    have hvF1 := lift1 hvF; have hvG1 := lift1 hvG
    have hw11 := lift1 hw1; have hw_eq1 := lift1 hw_eq; have hne1 := lift1 hne
    simp only [Fm.shift, Fm.subst_eq, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_and, subst_lt, subst_le,
      subst_one_local, subst_fstT, subst_sndT, subst_inst2,
      LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.subst_valid]
      at h11 hi1 hj1 hvF1 hvG1 hw11 hw_eq1 hne1
    have hA1 : Δ ⊢[PRAAx] lt A (Syn.shift (size p N N)) := Prf.hyp0
    have hbool := twoFlagJointStabInd_cases (Γ := Δ) F G
      (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) A
    have hsc := indScaleZB_val (Γ := Δ) (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG) A
      (Syn.shift (twoFlagJointStabData p N r s zF zG))
      (Syn.shift (twoFlagPrimaryPairData p N r zF s zG zDF zDG))
    have hz_val : Δ ⊢[PRAAx] ZT.eq
        ((indScaleZB (twoFlagJointStabInd F G) (twoFlagPrimaryPairZB F G dHF dHG)).val A
          (Syn.shift (pairT (twoFlagJointStabData p N r s zF zG)
            (twoFlagPrimaryPairData p N r zF s zG zDF zDG))))
        ((0 : ZB).val A (Syn.shift zero)) := by
      have hbool' : Δ ⊢[PRAAx]
          (inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ zero) ⋎
          (inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one) := by
        simpa only [shift_eq_subst, twoFlagJointStabData, subst_pairT] using hbool
      let c0 := inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ zero
      let c1 := inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one
      refine .orE hbool' ?_ ?_
      · have hind0 : c0 :: Δ ⊢[PRAAx] c0 := Prf.hyp0
        apply ZT.derive
        rw [shift_pairT_local, ZT.toZ_eq hsc.wk, ZT.toZ_mul, ZT.toZ_ofNat, natEq hind0,
          Q.mk_zero, map_zero]
        have h0rhs : ZT.toZ (c0 :: Δ) ((0 : ZB).val A (Syn.shift zero)) = 0 := by
          simp only [ZB.val, ZT.toZ, show (0 : ZB).pos = zero from rfl,
            show (0 : ZB).neg = zero from rfl, inst2, PTm.subst_zero, Q.mk_zero, map_zero, sub_self]
        rw [h0rhs]; ring
      · have hind1 : c1 :: Δ ⊢[PRAAx] c1 := Prf.hyp0
        have hpair := twoFlagPrimaryPairZB_val (Γ := c1 :: Δ) F G dHF dHG
          (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF)
          (Syn.shift s) (Syn.shift zG) (Syn.shift zDF) (Syn.shift zDG) A
        have hpair' : c1 :: Δ ⊢[PRAAx] ZT.eq
            ((twoFlagPrimaryPairZB F G dHF dHG).val A
              (Syn.shift (twoFlagPrimaryPairData p N r zF s zG zDF zDG)))
            (flagPrimaryProd F dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) A (Syn.shift zDF) *
             flagPrimaryProd G dHG (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG) A (Syn.shift zDG)) := by
          simpa only [shift_eq_subst, twoFlagPrimaryPairData, subst_pairT] using hpair
        have hpf_fac := flagPrimaryProd_val (Γ := c1 :: Δ) F dHF
          (p := Syn.shift p) (N := Syn.shift N) (r := Syn.shift r) (zF := Syn.shift zF)
          (A := A) (zD := Syn.shift zDF) (hi1.wk (ψ := c1))
        have hpg_fac := flagPrimaryProd_val (Γ := c1 :: Δ) G dHG
          (p := Syn.shift p) (N := Syn.shift N) (r := Syn.shift s) (zF := Syn.shift zG)
          (A := A) (zD := Syn.shift zDG) (hj1.wk (ψ := c1))
        have hcm0 := allE_shift_var0 hconj_match
        have hcm := (((hcm0.wk (ψ := lt A (Syn.shift (size p N N)))).impE hA1).wk (ψ := c1)).impE hind1
        have hmul_zero : c1 :: Δ ⊢[PRAAx] ZT.eq
            (primaryValue (Syn.shift p) (flagStepWidthVal F (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift i))
              (fstT (inst2 dHF (Syn.shift i) (Syn.shift zDF)))
              (sndT (inst2 dHF (Syn.shift i) (Syn.shift zDF)))
              (flagDiagBlock F (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) (Syn.shift i) A) *
             primaryValue (Syn.shift p) (flagStepWidthVal G (Syn.shift p) (Syn.shift N) (Syn.shift zG) (Syn.shift j))
              (fstT (inst2 dHG (Syn.shift j) (Syn.shift zDG)))
              (sndT (inst2 dHG (Syn.shift j) (Syn.shift zDG)))
              (flagDiagBlock G (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG) (Syn.shift j) A))
            (ZT.ofNat zero) := by
          let body := basisChange (Syn.shift (Syn.shift (Syn.shift p)))
              (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 1) (var 0) ⋏
            (flagDiagBlock G (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                (Syn.shift (Syn.shift (Syn.shift s))) (Syn.shift (Syn.shift (Syn.shift zG)))
                (Syn.shift (Syn.shift (Syn.shift j))) (var 2) ≐
              conjugate (Syn.shift (Syn.shift (Syn.shift p)))
                (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 0) (var 1)
                (flagDiagBlock F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                  (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift zF)))
                  (Syn.shift (Syn.shift (Syn.shift i))) (var 2)))
          refine .exE hcm (.exE Prf.hyp0 ?_)
          let Γ3 := body :: List.map Fm.shift (Fm.ex body :: List.map Fm.shift (c1 :: Δ))
          have lift3 : ∀ {θ : Fm PTm (n + 1)}, (Δ ⊢[PRAAx] θ) → (Γ3 ⊢[PRAAx] Fm.shift (Fm.shift θ)) :=
            fun h => (((h.wk (ψ := c1)).shift.wk (ψ := Fm.ex body)).shift.wk (ψ := body))
          have h13 := lift3 h11
          have hvF3 := lift3 hvF1
          have hvG3 := lift3 hvG1
          have hw13 := lift3 hw11
          have hw_eq3 := lift3 hw_eq1
          have hne3 := lift3 hne1
          simp only [Fm.shift, Fm.subst_eq, Fm.subst_imp, Fm.subst_bot, Fm.subst_and,
            subst_le, subst_one_local, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
            LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.subst_valid]
            at h13 hvF3 hvG3 hw13 hw_eq3 hne3
          have hbc : Γ3 ⊢[PRAAx] basisChange (Syn.shift (Syn.shift (Syn.shift p)))
              (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 1) (var 0) :=
            Prf.hyp0.andE₁
          have hconj : Γ3 ⊢[PRAAx]
              flagDiagBlock G (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                (Syn.shift (Syn.shift (Syn.shift s))) (Syn.shift (Syn.shift (Syn.shift zG)))
                (Syn.shift (Syn.shift (Syn.shift j))) (var 2) ≐
              conjugate (Syn.shift (Syn.shift (Syn.shift p)))
                (Syn.shift (Syn.shift (Syn.shift (flagStepWidthVal F p N zF i)))) (var 0) (var 1)
                (flagDiagBlock F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                  (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift zF)))
                  (Syn.shift (Syn.shift (Syn.shift i))) (var 2)) :=
            Prf.hyp0.andE₂
          simp only [shift_eq_subst, subst_flagStepWidthVal] at hbc hconj
          have hG_to_F := zt_eq_trans
            (primaryValue_congr_all (.eqRefl _) hw_eq3.eqSymm (.eqRefl _) (.eqRefl _) hconj)
            (primary_conjugate_eq (A := flagDiagBlock F _ _ _ _ _ _) hvG3 hbc).andE₁
          have hdb_lt : Γ3 ⊢[PRAAx]
              lt (flagDiagBlock F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                    (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift zF)))
                    (Syn.shift (Syn.shift (Syn.shift i))) (var 2))
                 (size (Syn.shift (Syn.shift (Syn.shift p)))
                    (flagStepWidthVal F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                      (Syn.shift (Syn.shift (Syn.shift zF))) (Syn.shift (Syn.shift (Syn.shift i))))
                    (flagStepWidthVal F (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
                      (Syn.shift (Syn.shift (Syn.shift zF))) (Syn.shift (Syn.shift (Syn.shift i))))) :=
            diagBlock_lt _ _ _ _ _ _ h13
          have hdist := primary_distinct_mul_zero hvF3 hvG3 hw13 hdb_lt hne3
          simpa only [Γ3, body, A, Fm.shift, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, subst_primaryValue,
            subst_flagDiagBlock, subst_flagStepWidthVal, subst_fstT, subst_sndT, subst_inst2,
            PTm.subst_zero, Syn.subst_var, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            shift_eq_subst] using zt_eq_trans (zt_mul_congr zt_eq_refl hG_to_F) hdist
        apply ZT.derive
        rw [shift_pairT_local, ZT.toZ_eq hsc.wk, ZT.toZ_mul, ZT.toZ_eq hpair', ZT.toZ_mul,
          ZT.toZ_eq hpf_fac, ZT.toZ_eq hpg_fac, ZT.toZ_mul, ZT.toZ_mul]
        have hm0 := ZT.toZ_eq hmul_zero
        rw [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero] at hm0
        have hz_alg : ∀ (sc pF sF pG sG : Groth (Q (c1 :: Δ))),
            pF * pG = 0 → sc * ((pF * sF) * (pG * sG)) = 0 := by
          intro sc pF sF pG sG h
          calc sc * ((pF * sF) * (pG * sG)) = sc * ((pF * pG) * (sF * sG)) := by ring
            _ = sc * (0 * (sF * sG)) := by rw [h]
            _ = 0 := by ring
        simp only [c1, shift_eq_subst] at hm0 ⊢
        refine (hz_alg _ _ _ _ _ hm0).trans ?_
        symm
        simp only [ZB.val, ZT.toZ, show (0 : ZB).pos = zero from rfl,
          show (0 : ZB).neg = zero from rfl, inst2, PTm.subst_zero, Q.mk_zero]
        exact sub_self _
    exact hz_val
  rw [hz_sum, ZB.toZ_sum_zeroB, zt_toZ_ofNat_zero]

#print axioms zprod_extract_factor
#print axioms flagDiagBlock_unit
#print axioms flagDiagBlock_mul
#print axioms flagDiagBlock_conjugate_twoFlagBasis
#print axioms primaryValue_flagDiagBlock_eq_twoFlag
#print axioms twoFlag_row_split_midUnipotent_flagDiagBlock_G_unit
#print axioms twoFlag_row_split_midUnipotent_flagDiagBlock_G_unchanged
#print axioms flagPrimaryProd_val
#print axioms twoFlag_row_split_midUnipotent_flagPrimary_factor
#print axioms twoFlag_primary_pairing_split_row_zero
#print axioms twoFlag_primary_pairing_split_col_zero
#print axioms twoFlag_primary_pairing_distinct_matched_zero

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
