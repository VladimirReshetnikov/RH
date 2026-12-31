import IPRADerivations.Core.IntCancel
import IPRADerivations.Algebra.FiniteFields.FiniteFieldStrictBlockCancellation
import IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit

/-! # Concrete two-flag split-row / split-column strict-block cancellation in `GL_N(𝔽_p)`

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
bridging `FiniteFieldStrictBlockCancellation`, `FiniteFieldTwoFlagStabilizer`,
`FiniteFieldMaskedBlockTriangular`, `FiniteFieldBlockTriangular`, `Core.IntCancel`,
and `Foundations.SignedSums`:

1. **Section 1 — Right-multiplication bijection, subgroup coset invariance & global vanishing** (4 theorems):
   - `mulRight_permutes`, `subgroup_signed_sum_mul_right_eq`,
     `subgroup_signed_sum_zero_of_coset_zero`, `twoFlag_jointStab_mul_right_closed`.
2. **Section 2 — Concrete two-flag split-row geometry, invariance & strict-block cancellation** (8 theorems):
   - `twoFlag_row_split_sum_eq`, `twoFlag_row_split_blockOf_bounds`,
     `twoFlag_row_split_midUnipotent_mem`, `twoFlag_row_split_low_blocks_zero`,
     `twoFlag_row_split_other_rows_unchanged`, `twoFlag_row_split_same_col_entries_unchanged`,
     `twoFlag_split_row_stabilizer_cancel`, `twoFlag_split_col_stabilizer_cancel`. -/

set_option autoImplicit false

open private twoFlagJointStabInd_at twoFlag_mbu_iff_preserves isMaskedBlockUpper_of_all isFlag_preserves_of_N_zero
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagStabilizer
open private maskedBlockUpperInd_cases
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size size_eq entry subst_entry unit subst_unit
   mul subst_mul mul_unit unit_mul mul_eq mul_lt
   conjugate subst_conjugate conjugate_lt conjugate_inverse
   basisChange subst_basisChange basisChange_reverse
   frameTest frameTest_cases frameInverse subst_frameInverse frameInverse_spec
   zero_lt agree sameColumn triangular horizontal_lt horizontal_eq vertical_lt vertical_eq)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_of_left_inv isGL_iff_basisChange isGL_mul isGL_inv isGL_conjugate_iff
   triangular_mul_triangular triangular_unit)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_neg pneg_lt)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf subst_blockOf blockOf_lt blockOf_eq_of_interval
   isTransitiveMask isMaskedBlockUpper subst_isMaskedBlockUpper
   mbuData subst_mbuData maskedBlockUpperInd maskedBlockUpperInd_eq_one_iff
   maskedBlockUpper_mul maskedBlockUpper_inv)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag preservesFlag subst_preservesFlag)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagDimTable twoFlagData subst_twoFlagData
   twoFlagBasis subst_twoFlagBasis twoFlagBasisInv subst_twoFlagBasisInv twoFlagBasis_spec)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (lexCellWidth lexDomMask lexDomMask_at lexDomMask_isTransitive lexDomMask_forbidden_iff
   conjugate_mul_compat conjugate_frameInverse
   twoFlagJointStabData subst_twoFlagJointStabData twoFlagJointStabInd
   compSum_twoFlag_eq_iter twoFlagJointStabInd_eq_one_iff twoFlag_joint_stabilizer_inv)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (diagBlock subst_diagBlock diagBlock_lt diagBlock_at diagBlock_unit
   diagBlock_mul_of_blockUpper
   midUnipotent subst_midUnipotent midUnipotent_isMaskedBlockUpper
   mul_midUnipotent_entry_unchanged midUnipotent_coset_primary_cancel)
open LeanProofs.IPRA.Algebra.FiniteFields (primaryValue subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (compSum)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds signed_sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes subst_permutes)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_fst pair_snd pair_eta)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and helper lemmas -/

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem subst_inst_up_shift {k : ℕ} (a : PTm (k + 1)) (t : PTm k) :
    Syn.subst (Syn.inst a) (Syn.subst (Syn.up (fun i : Fin k => var i.succ))
      (Syn.subst (fun i : Fin k => var i.succ) t)) = Syn.subst (fun i : Fin k => var i.succ) t := by
  rw [subst_up_shift_raw, subst_inst_shift_raw]

private theorem up_inst_one {k : ℕ} (a : PTm k) :
    Syn.up (Syn.inst a) 1 = Syn.shift a := rfl

private theorem up_up_shift_one {k : ℕ} :
    Syn.up (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))) (1 : Fin (k + 1 + 1)) = var 1 := rfl

private theorem isMaskedBlockUpper_congr_mat (w M : PTm 2) {p k x zM A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (hA : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM B := by
  ipra_rw [h.eqSymm] using [subst_isMaskedBlockUpper]
  exact hA

private theorem mul_congr_size {p m1 m2 A B : PTm n} (h : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] mul p m1 m1 m1 A B ≐ mul p m2 m2 m2 A B := by
  ipra_rw [h] using [subst_mul]

private theorem unit_lt_local (p N : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (unit p N) (size p N N) :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.unit_lt N h1

private theorem pos_of_le_one {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] c ≐ succ (pred c) :=
  Common.pos_of_one_le hc

private theorem rem_lt_of_one_le {a c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] lt (rem a c) c :=
  (div_mod_at (x := a) (pos_of_le_one hc)).andE₂

private theorem succ_le_succ {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (succ a) (succ b) :=
  LeanProofs.IPRA.Order.succ_le_succ h

private theorem basisChange_swap {p N P L : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx] basisChange p N L P :=
  .andI hbc.andE₂.andE₁ (.andI hbc.andE₁ (basisChange_reverse hp hbc))

private theorem size_ge_one {p m t : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (size p m t) :=
  pw_one_le (pw_one_le h1 m) t

private theorem subst_prime_local {k r : ℕ} (σ : Fin k → PTm r) (p : PTm k) :
    (prime p).subst σ = prime (Syn.subst σ p) := by
  simp only [prime, two, dvd, Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_neg,
    Fm.subst_eq, subst_le, subst_lt, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, up_zero, Syn.subst_up_shift]

private theorem midUnipotent_isGL_of_two_le {p N a m t b Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (hY : Γ ⊢[PRAAx] lt Y (size p m t)) :
    Γ ⊢[PRAAx] isGL p N (midUnipotent p N a m t b Y) := by
  have h1 := le_trans Common.one_le_two hp
  let nY := minus p (t * m) Y
  have hnY : Γ ⊢[PRAAx] lt nY (size p m t) :=
    lt_congr (.eqRefl _) (size_eq p m t).eqSymm (pneg_lt p (t * m) h1 Y)
  have hUa := unit_lt_local p a h1
  have hUm := unit_lt_local p m h1
  have hUt := unit_lt_local p t h1
  have hUb := unit_lt_local p b h1
  have hz_mtb := zero_lt (m + t) b h1
  have hz_amtb := zero_lt a (m + t + b) h1
  let M_in := triangular p (m + t) m t (unit p m) Y (unit p t)
  let L_in := triangular p (m + t) m t (unit p m) nY (unit p t)
  have hprod_in : Γ ⊢[PRAAx] mul p (m + t) (m + t) (m + t) L_in M_in ≐ unit p (m + t) := by
    have hmul := triangular_mul_triangular h1 (.eqRefl (m + t))
      (D₁ := unit p m) (X₁ := nY) (T₁ := unit p t)
      (D₂ := unit p m) (X₂ := Y) (T₂ := unit p t)
    have htr : Γ ⊢[PRAAx]
        LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add p m t
          (mul p m m t (unit p m) Y) (mul p m t t nY (unit p t)) ≐ zero :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p m t (unit_mul hp hY) (mul_unit hp hnY)).eqTrans
        (padd_neg p (t * m) h1 Y)
    exact hmul.eqTrans
      ((horizontal_eq p (m + t) m
        (vertical_eq p m t m (unit_mul hp hUm) (.eqRefl zero))
        (vertical_eq p m t t htr (unit_mul hp hUt))).eqTrans
        (triangular_unit hp (.eqRefl (m + t))))
  let M_mid := triangular p (m + t + b) (m + t) b M_in zero (unit p b)
  let L_mid := triangular p (m + t + b) (m + t) b L_in zero (unit p b)
  have hprod_mid : Γ ⊢[PRAAx] mul p (m + t + b) (m + t + b) (m + t + b) L_mid M_mid ≐
      unit p (m + t + b) := by
    have hmul := triangular_mul_triangular h1 (.eqRefl (m + t + b))
      (D₁ := L_in) (X₁ := zero) (T₁ := unit p b)
      (D₂ := M_in) (X₂ := zero) (T₂ := unit p b)
    have htr : Γ ⊢[PRAAx]
        LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add p (m + t) b
          (mul p (m + t) (m + t) b L_in zero)
          (mul p (m + t) b b zero (unit p b)) ≐ zero :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p (m + t) b
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero (m + t) (m + t) b L_in h1)
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.zero_mul_matrix (m + t) b b (unit p b) h1)).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hz_mtb)
    exact hmul.eqTrans
      ((horizontal_eq p (m + t + b) (m + t)
        (vertical_eq p (m + t) b (m + t) hprod_in (.eqRefl zero))
        (vertical_eq p (m + t) b b htr (unit_mul hp hUb))).eqTrans
        (triangular_unit hp (.eqRefl (m + t + b))))
  let L_out := triangular p N a (m + t + b) (unit p a) zero L_mid
  have hMout_lt : Γ ⊢[PRAAx] lt (midUnipotent p N a m t b Y) (size p N N) :=
    horizontal_lt hn (vertical_lt a (unit p a) zero h1 hn)
      (vertical_lt (m + t + b) zero M_mid h1 hn)
  have hLout_lt : Γ ⊢[PRAAx] lt L_out (size p N N) :=
    horizontal_lt hn (vertical_lt a (unit p a) zero h1 hn)
      (vertical_lt (m + t + b) zero L_mid h1 hn)
  have hprod_out : Γ ⊢[PRAAx] mul p N N N L_out (midUnipotent p N a m t b Y) ≐ unit p N := by
    have hmul := triangular_mul_triangular h1 hn
      (D₁ := unit p a) (X₁ := zero) (T₁ := L_mid)
      (D₂ := unit p a) (X₂ := zero) (T₂ := M_mid)
    have htr : Γ ⊢[PRAAx]
        LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add p a (m + t + b)
          (mul p a a (m + t + b) (unit p a) zero)
          (mul p a (m + t + b) (m + t + b) zero M_mid) ≐ zero :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p a (m + t + b)
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero a a (m + t + b) (unit p a) h1)
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.zero_mul_matrix a (m + t + b) (m + t + b) M_mid h1)).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hz_amtb)
    exact hmul.eqTrans
      ((horizontal_eq p N a
        (vertical_eq p a (m + t + b) a (unit_mul hp hUa) (.eqRefl zero))
        (vertical_eq p a (m + t + b) (m + t + b) htr hprod_mid)).eqTrans
        (triangular_unit hp hn))
  exact isGL_of_left_inv hMout_lt hLout_lt hprod_out

private theorem compSum_mono_local (w : PTm 2) {a b x : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (compSum w a x) (compSum w b x) := by
  unfold compSum
  have hsp := sum_split_of_eq w (x := x) (eq_add_of_le h)
  exact le_congr (.eqRefl _) hsp.eqSymm (le_add_right _ _)

private theorem twoFlagJointStabInd_cases (F G : PTm 2) (p N r s zF zG A : PTm n) :
    Γ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ zero ⋎
      inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one := by
  have hat := twoFlagJointStabInd_at (Γ := Γ) F G p N r s zF zG A
  let x := pairT s (twoFlagData p N zF zG)
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  let B := conjugate p N L P A
  refine .orE (frameTest_cases p N N A) ?_ ?_
  · exact .orI₁ (hat.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · have hft : (frameTest p N N A ≐ one) :: Γ ⊢[PRAAx] frameTest p N N A ≐ one := Prf.hyp0
    refine .orE (maskedBlockUpperInd_cases (lexCellWidth (cellDimBody (twoFlagDimTable F G))) lexDomMask p (r * s) x s B) ?_ ?_
    · exact .orI₁ (hat.wk.wk.eqTrans ((congrMul hft.wk Prf.hyp0).eqTrans (one_mul zero)))
    · exact .orI₂ (hat.wk.wk.eqTrans ((congrMul hft.wk Prf.hyp0).eqTrans (one_mul one)))

private theorem embeds_of_permutes {p q : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] embeds p q N N z := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_permutes]
  ipra_scope i sh Δ shifting [N, z]
  exact .andI (range_at p N' z' i h.andE₁ hi)
    (inverse_at p q N' z' i h.andE₂.andE₂.andE₁ hi)

private theorem all2_lt_at {A B : PTm n} {P : Fm PTm (n + 2)}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift A) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift B)) ⟶ P)))
    {a b : PTm n} (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] (P.subst (Syn.up (Syn.inst a))).subst (Syn.inst b) := by
  have h1 := Prf.allE a h
  dsimp only [Syn.shift] at h1
  simp only [Fm.subst_imp, Fm.subst_all, subst_lt, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift_raw] at h1
  have h2 := Prf.allE b (h1.impE ha)
  simp only [Fm.subst_imp, subst_lt, subst_up_shift_raw, subst_inst_shift_raw] at h2
  exact h2.impE hb

private theorem subst_inst_up_inst_shift2 {k : ℕ} (a b : PTm k) (t : PTm k) :
    Syn.subst (Syn.inst b)
      (Syn.subst (Syn.up (Syn.inst a))
        (Syn.subst (fun i : Fin (k + 1) => var i.succ)
          (Syn.subst (fun i : Fin k => var i.succ) t))) = t := by
  rw [subst_up_shift_raw, subst_inst_shift_raw, subst_inst_shift_raw]

private theorem subst_inst_up_inst_var1 {k : ℕ} (a b : PTm k) :
    Syn.subst (Syn.inst b) (Syn.subst (Syn.up (Syn.inst a)) (var 1)) = a := by
  change Syn.subst (Syn.inst b) (Syn.subst (fun i : Fin k => var i.succ) a) = a
  exact subst_inst_shift_raw b a

private theorem subst_inst_up_inst_var0 {k : ℕ} (a b : PTm k) :
    Syn.subst (Syn.inst b) (Syn.subst (Syn.up (Syn.inst a)) (var 0)) = b := rfl

/-! ## Section 1 — Right-multiplication bijection, subgroup coset invariance & global vanishing -/

/-- Packed parameter tuple `⟨⟨p, N⟩, ⟨U, Uinv⟩⟩` for right multiplication by `U` (inverse `Uinv`)
in `M_N(𝔽_p)`. -/
def mulRightData (p N U Uinv : PTm n) : PTm n :=
  pairT (pairT p N) (pairT U Uinv)

/-- Binary program mapping `A ↦ A * U` under parameter `mulRightData p N U Uinv`. -/
def mulRightBody : PTm 2 :=
  mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1)))
    (var 0) (fstT (sndT (var 1)))

/-- Binary inverse program mapping `A ↦ A * Uinv` under parameter `mulRightData p N U Uinv`. -/
def mulRightInvBody : PTm 2 :=
  mul (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (fstT (var 1)))
    (var 0) (sndT (sndT (var 1)))

private theorem subst_mulRightData {k r : ℕ} (σ : Fin k → PTm r) (p N U Uinv : PTm k) :
    Syn.subst σ (mulRightData p N U Uinv) =
      mulRightData (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ U) (Syn.subst σ Uinv) := by
  simp [mulRightData, subst_pairT]

private theorem mulRightBody_at (p N U Uinv A : PTm n) :
    Γ ⊢[PRAAx] inst2 mulRightBody A (mulRightData p N U Uinv) ≐ mul p N N N A U := by
  let z := mulRightData p N U Uinv
  have h1 : Γ ⊢[PRAAx] fstT z ≐ pairT p N := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (fst_congr h1).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (fstT z) ≐ N := (snd_congr h1).eqTrans (snd_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT z ≐ pairT U Uinv := snd_pair _ _
  have hU : Γ ⊢[PRAAx] fstT (sndT z) ≐ U := (fst_congr h2).eqTrans (fst_pair _ _)
  have hEq : inst2 mulRightBody A z =
      mul (fstT (fstT z)) (sndT (fstT z)) (sndT (fstT z)) (sndT (fstT z)) A (fstT (sndT z)) := by
    rw [inst2_unfold]
    simp only [mulRightBody, subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hp, hN, hU] using [subst_mul]

private theorem mulRightInvBody_at (p N U Uinv A : PTm n) :
    Γ ⊢[PRAAx] inst2 mulRightInvBody A (mulRightData p N U Uinv) ≐ mul p N N N A Uinv := by
  let z := mulRightData p N U Uinv
  have h1 : Γ ⊢[PRAAx] fstT z ≐ pairT p N := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (fst_congr h1).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (fstT z) ≐ N := (snd_congr h1).eqTrans (snd_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT z ≐ pairT U Uinv := snd_pair _ _
  have hUinv : Γ ⊢[PRAAx] sndT (sndT z) ≐ Uinv := (snd_congr h2).eqTrans (snd_pair _ _)
  have hEq : inst2 mulRightInvBody A z =
      mul (fstT (fstT z)) (sndT (fstT z)) (sndT (fstT z)) (sndT (fstT z)) A (sndT (sndT z)) := by
    rw [inst2_unfold]
    simp only [mulRightInvBody, subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hp, hN, hUinv] using [subst_mul]

/-- Signed body multiplying `f(A, zf)` by the natural indicator `H(A, zH)`. -/
def indScaleZB (H : PTm 2) (f : ZB) : ZB :=
  ⟨inst2 H (var 0) (fstT (var 1)) * inst2 f.pos (var 0) (sndT (var 1)),
   inst2 H (var 0) (fstT (var 1)) * inst2 f.neg (var 0) (sndT (var 1))⟩

/-- Signed body evaluating `f(A * U, zf)` under parameter `⟨mulRightData p N U, zf⟩`. -/
def mulRightZB (f : ZB) : ZB :=
  ⟨inst2 f.pos (inst2 mulRightBody (var 0) (fstT (var 1))) (sndT (var 1)),
   inst2 f.neg (inst2 mulRightBody (var 0) (fstT (var 1))) (sndT (var 1))⟩

/-- Signed body evaluating `f(A * U(Y, zU), zf)` as a function of `Y` under parameter
`⟨⟨⟨p, N⟩, ⟨A, zU⟩⟩, zf⟩`. -/
def cosetEvalZB (U : PTm 2) (f : ZB) : ZB :=
  let h := fstT (var 1)
  let p := fstT (fstT h)
  let N := sndT (fstT h)
  let A := fstT (sndT h)
  let zU := sndT (sndT h)
  let zf := sndT (var 1)
  let mat := mul p N N N A (inst2 U (var 0) zU)
  ⟨inst2 f.pos mat zf, inst2 f.neg mat zf⟩

/-- Signed double-sum body `H(A, zH) * f(A * U(Y, zU), zf)` over `var 0 = A`, `var 1 = Y`,
and parameter `var 2 = ⟨⟨⟨p, N⟩, zU⟩, ⟨zH, zf⟩⟩`. -/
def doubleCosetZB3 (H U : PTm 2) (f : ZB) : ZB3 :=
  let h := fstT (var 2)
  let p := fstT (fstT h)
  let N := sndT (fstT h)
  let zU := sndT h
  let zH := fstT (sndT (var 2))
  let zf := sndT (sndT (var 2))
  let mat := mul p N N N (var 0) (inst2 U (var 1) zU)
  ⟨inst2 H (var 0) zH * inst2 f.pos mat zf,
   inst2 H (var 0) zH * inst2 f.neg mat zf⟩

private theorem indScaleZB_val (H : PTm 2) (f : ZB) (A zH zf : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB H f).val A (pairT zH zf))
      (ZT.ofNat (inst2 H A zH) * f.val A zf) := by
  have hfst : Γ ⊢[PRAAx] fstT (pairT zH zf) ≐ zH := fst_pair zH zf
  have hsnd : Γ ⊢[PRAAx] sndT (pairT zH zf) ≐ zf := snd_pair zH zf
  have hpos : Γ ⊢[PRAAx] inst2 (indScaleZB H f).pos A (pairT zH zf) ≐
      inst2 H A zH * inst2 f.pos A zf := by
    change Γ ⊢[PRAAx] Syn.subst ![A, pairT zH zf]
      (inst2 H (var 0) (fstT (var 1)) * inst2 f.pos (var 0) (sndT (var 1))) ≐ _
    simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hfst, hsnd] using [subst_inst2]
  have hneg : Γ ⊢[PRAAx] inst2 (indScaleZB H f).neg A (pairT zH zf) ≐
      inst2 H A zH * inst2 f.neg A zf := by
    change Γ ⊢[PRAAx] Syn.subst ![A, pairT zH zf]
      (inst2 H (var 0) (fstT (var 1)) * inst2 f.neg (var 0) (sndT (var 1))) ≐ _
    simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hfst, hsnd] using [subst_inst2]
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ, ZB.val]
  rw [natEq hpos, natEq hneg]
  simp only [Q.mk_mul, map_mul]
  ring

private theorem mulRightZB_val (f : ZB) (p N U Uinv A zf : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((mulRightZB f).val A (pairT (mulRightData p N U Uinv) zf))
      (f.val (mul p N N N A U) zf) := by
  have hfst : Γ ⊢[PRAAx] fstT (pairT (mulRightData p N U Uinv) zf) ≐ mulRightData p N U Uinv := fst_pair _ _
  have hsnd : Γ ⊢[PRAAx] sndT (pairT (mulRightData p N U Uinv) zf) ≐ zf := snd_pair _ _
  have hm : Γ ⊢[PRAAx] inst2 mulRightBody A (fstT (pairT (mulRightData p N U Uinv) zf)) ≐
      mul p N N N A U :=
    (congrInst2 mulRightBody (.eqRefl A) hfst).eqTrans (mulRightBody_at p N U Uinv A)
  have hpos : Γ ⊢[PRAAx] inst2 (mulRightZB f).pos A (pairT (mulRightData p N U Uinv) zf) ≐
      inst2 f.pos (mul p N N N A U) zf := by
    change Γ ⊢[PRAAx] Syn.subst ![A, pairT (mulRightData p N U Uinv) zf]
      (inst2 f.pos (inst2 mulRightBody (var 0) (fstT (var 1))) (sndT (var 1))) ≐ _
    simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hm, hsnd] using [subst_inst2]
  have hneg : Γ ⊢[PRAAx] inst2 (mulRightZB f).neg A (pairT (mulRightData p N U Uinv) zf) ≐
      inst2 f.neg (mul p N N N A U) zf := by
    change Γ ⊢[PRAAx] Syn.subst ![A, pairT (mulRightData p N U Uinv) zf]
      (inst2 f.neg (inst2 mulRightBody (var 0) (fstT (var 1))) (sndT (var 1))) ≐ _
    simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hm, hsnd] using [subst_inst2]
  apply ZT.derive
  simp only [ZT.toZ, ZB.val]
  rw [natEq hpos, natEq hneg]

private theorem cosetEvalZB_val (U : PTm 2) (f : ZB) (p N A zU zf Y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((cosetEvalZB U f).val Y (pairT (pairT (pairT p N) (pairT A zU)) zf))
      (f.val (mul p N N N A (inst2 U Y zU)) zf) := by
  let z := pairT (pairT (pairT p N) (pairT A zU)) zf
  have hh : Γ ⊢[PRAAx] fstT z ≐ pairT (pairT p N) (pairT A zU) := fst_pair _ _
  have hpN : Γ ⊢[PRAAx] fstT (fstT z) ≐ pairT p N := (fst_congr hh).eqTrans (fst_pair _ _)
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p := (fst_congr hpN).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N := (snd_congr hpN).eqTrans (snd_pair _ _)
  have hAz : Γ ⊢[PRAAx] sndT (fstT z) ≐ pairT A zU := (snd_congr hh).eqTrans (snd_pair _ _)
  have hA : Γ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ A := (fst_congr hAz).eqTrans (fst_pair _ _)
  have hzU : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ zU := (snd_congr hAz).eqTrans (snd_pair _ _)
  have hzf : Γ ⊢[PRAAx] sndT z ≐ zf := snd_pair _ _
  have hmat : Γ ⊢[PRAAx] mul (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
      (sndT (fstT (fstT z))) (sndT (fstT (fstT z)))
      (fstT (sndT (fstT z))) (inst2 U Y (sndT (sndT (fstT z)))) ≐
      mul p N N N A (inst2 U Y zU) := by
    ipra_rw [hp, hN, hA, hzU] using [subst_mul, subst_inst2]
  have hpos : Γ ⊢[PRAAx] inst2 (cosetEvalZB U f).pos Y z ≐
      inst2 f.pos (mul p N N N A (inst2 U Y zU)) zf := by
    change Γ ⊢[PRAAx] Syn.subst ![Y, z] (cosetEvalZB U f).pos ≐ _
    simp only [cosetEvalZB, subst_inst2, subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hmat, hzf] using [subst_inst2]
  have hneg : Γ ⊢[PRAAx] inst2 (cosetEvalZB U f).neg Y z ≐
      inst2 f.neg (mul p N N N A (inst2 U Y zU)) zf := by
    change Γ ⊢[PRAAx] Syn.subst ![Y, z] (cosetEvalZB U f).neg ≐ _
    simp only [cosetEvalZB, subst_inst2, subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_rw [hmat, hzf] using [subst_inst2]
  apply ZT.derive
  simp only [ZT.toZ, ZB.val]
  rw [natEq hpos, natEq hneg]

private theorem doubleCosetZB3_row_val (H U : PTm 2) (f : ZB) (p N zU zH zf A M : PTm n) :
    let z := pairT (pairT (pairT p N) zU) (pairT zH zf)
    Γ ⊢[PRAAx] ZT.eq ((doubleCosetZB3 H U f).rows.val A (pairT M z))
      (ZT.ofNat (inst2 H A zH) * (cosetEvalZB U f).sum M (pairT (pairT (pairT p N) (pairT A zU)) zf)) := by
  intro z
  have hrb_eq : ∀ (g : PTm 3), Γ ⊢[PRAAx] inst2 (oB g) A (pairT M z) ≐
      ap2 (sumF (rowB g)) M (pairT A z) := fun g => oB_at g A M z
  have hpos_eq : Γ ⊢[PRAAx] inst2 (doubleCosetZB3 H U f).rows.pos A (pairT M z) ≐
      ap2 (sumF (rowB (doubleCosetZB3 H U f).pos)) M (pairT A z) := hrb_eq _
  have hneg_eq : Γ ⊢[PRAAx] inst2 (doubleCosetZB3 H U f).rows.neg A (pairT M z) ≐
      ap2 (sumF (rowB (doubleCosetZB3 H U f).neg)) M (pairT A z) := hrb_eq _
  let rowZB : ZB := ⟨rowB (doubleCosetZB3 H U f).pos, rowB (doubleCosetZB3 H U f).neg⟩
  have hrow_eq : ZT.toZ Γ ((doubleCosetZB3 H U f).rows.val A (pairT M z)) =
      ZT.toZ Γ (rowZB.sum M (pairT A z)) := by
    simp only [ZT.toZ, ZB.val, ZB.sum, rowZB]
    rw [natEq hpos_eq, natEq hneg_eq]
  have hsc : ZT.toZ Γ (rowZB.sum M (pairT A z)) =
      ZT.toZ Γ (ZT.ofNat (inst2 H A zH)) *
        ZT.toZ Γ ((cosetEvalZB U f).sum M (pairT (pairT (pairT p N) (pairT A zU)) zf)) := by
    refine ZB.toZ_sum_scale rowZB (cosetEvalZB U f) (ZT.ofNat (inst2 H A zH)) M
      (pairT A z) (pairT (pairT (pairT p N) (pairT A zU)) zf) ?_
    ipra_enter [_hY] using [ZB.subst_val, ZT.subst_eq, ZT.subst_ofNat, subst_inst2, subst_pairT]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let zU1 := Syn.shift zU
    let zH1 := Syn.shift zH; let zf1 := Syn.shift zf; let A1 := Syn.shift A
    let Y : PTm (n + 1) := var 0
    let z1 := pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)
    let Δ := lt Y (Syn.shift M) :: List.map Fm.shift Γ
    have hpt_pos := Fubini.row_pt (Γ := Δ) (doubleCosetZB3 H U f).pos A1 Y z1
    have hpt_neg := Fubini.row_pt (Γ := Δ) (doubleCosetZB3 H U f).neg A1 Y z1
    have hh : Δ ⊢[PRAAx] fstT z1 ≐ pairT (pairT p1 N1) zU1 := fst_pair _ _
    have hpN : Δ ⊢[PRAAx] fstT (fstT z1) ≐ pairT p1 N1 := (fst_congr hh).eqTrans (fst_pair _ _)
    have hp' : Δ ⊢[PRAAx] fstT (fstT (fstT z1)) ≐ p1 := (fst_congr hpN).eqTrans (fst_pair _ _)
    have hN' : Δ ⊢[PRAAx] sndT (fstT (fstT z1)) ≐ N1 := (snd_congr hpN).eqTrans (snd_pair _ _)
    have hzU' : Δ ⊢[PRAAx] sndT (fstT z1) ≐ zU1 := (snd_congr hh).eqTrans (snd_pair _ _)
    have hHf : Δ ⊢[PRAAx] sndT z1 ≐ pairT zH1 zf1 := snd_pair _ _
    have hzH' : Δ ⊢[PRAAx] fstT (sndT z1) ≐ zH1 := (fst_congr hHf).eqTrans (fst_pair _ _)
    have hzf' : Δ ⊢[PRAAx] sndT (sndT z1) ≐ zf1 := (snd_congr hHf).eqTrans (snd_pair _ _)
    have h3_pos : Δ ⊢[PRAAx] inst3 (doubleCosetZB3 H U f).pos A1 Y z1 ≐
        inst2 H A1 zH1 * inst2 f.pos (mul p1 N1 N1 N1 A1 (inst2 U Y zU1)) zf1 := by
      change Δ ⊢[PRAAx] Syn.subst ![A1, Y, z1] (doubleCosetZB3 H U f).pos ≐ _
      simp only [doubleCosetZB3, PTm.subst_mul, subst_inst2, subst_mul, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ipra_rw [hp', hN', hzU', hzH', hzf'] using [subst_inst2, subst_mul]
    have h3_neg : Δ ⊢[PRAAx] inst3 (doubleCosetZB3 H U f).neg A1 Y z1 ≐
        inst2 H A1 zH1 * inst2 f.neg (mul p1 N1 N1 N1 A1 (inst2 U Y zU1)) zf1 := by
      change Δ ⊢[PRAAx] Syn.subst ![A1, Y, z1] (doubleCosetZB3 H U f).neg ≐ _
      simp only [doubleCosetZB3, PTm.subst_mul, subst_inst2, subst_mul, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ipra_rw [hp', hN', hzU', hzH', hzf'] using [subst_inst2, subst_mul]
    have hce := cosetEvalZB_val (Γ := Δ) U f p1 N1 A1 zU1 zf1 Y
    have hz1_sh : Syn.shift z = z1 := by dsimp only [z, z1, p1, N1, zU1, zH1, zf1, Syn.shift]; simp only [subst_pairT]
    apply ZT.derive
    change ZT.toZ Δ (rowZB.val Y (pairT A1 (Syn.shift z))) =
      ZT.toZ Δ (ZT.ofNat (inst2 H A1 zH1) * (cosetEvalZB U f).val Y (pairT (pairT (pairT p1 N1) (pairT A1 zU1)) zf1))
    rw [hz1_sh, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_eq hce]
    simp only [ZT.toZ, ZB.val, rowZB]
    rw [natEq (hpt_pos.eqTrans h3_pos), natEq (hpt_neg.eqTrans h3_neg)]
    simp only [Q.mk_mul, map_mul]
    ring
  apply ZT.derive
  rw [hrow_eq, hsc, ZT.toZ_mul]

private theorem doubleCosetZB3_col_val (H U : PTm 2) (f : ZB) (p N zU zH zf Y K : PTm n) :
    let z := pairT (pairT (pairT p N) zU) (pairT zH zf)
    Γ ⊢[PRAAx] ZT.eq ((doubleCosetZB3 H U f).cols.val Y (pairT K z))
      ((indScaleZB H (mulRightZB f)).sum K
        (pairT zH (pairT (mulRightData p N (inst2 U Y zU) (frameInverse p N N (inst2 U Y zU))) zf))) := by
  intro z
  have hpos_eq : Γ ⊢[PRAAx] inst2 (doubleCosetZB3 H U f).cols.pos Y (pairT K z) ≐
      ap2 (sumF (colB (doubleCosetZB3 H U f).pos)) K (pairT Y z) := pB_at _ Y K z
  have hneg_eq : Γ ⊢[PRAAx] inst2 (doubleCosetZB3 H U f).cols.neg Y (pairT K z) ≐
      ap2 (sumF (colB (doubleCosetZB3 H U f).neg)) K (pairT Y z) := pB_at _ Y K z
  let colZB : ZB := ⟨colB (doubleCosetZB3 H U f).pos, colB (doubleCosetZB3 H U f).neg⟩
  have hcol_eq : ZT.toZ Γ ((doubleCosetZB3 H U f).cols.val Y (pairT K z)) =
      ZT.toZ Γ (colZB.sum K (pairT Y z)) := by
    simp only [ZT.toZ, ZB.val, ZB.sum, colZB]
    rw [natEq hpos_eq, natEq hneg_eq]
  have hcongr : ZT.toZ Γ (colZB.sum K (pairT Y z)) =
      ZT.toZ Γ ((indScaleZB H (mulRightZB f)).sum K
        (pairT zH (pairT (mulRightData p N (inst2 U Y zU) (frameInverse p N N (inst2 U Y zU))) zf))) := by
    refine ZB.toZ_sum_congr colZB (indScaleZB H (mulRightZB f)) _ _ K ?_
    ipra_enter [_hA] using [ZB.subst_val, ZT.subst_eq, subst_pairT, subst_mulRightData,
      subst_inst2, subst_frameInverse]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let zU1 := Syn.shift zU
    let zH1 := Syn.shift zH; let zf1 := Syn.shift zf; let Y1 := Syn.shift Y
    let A : PTm (n + 1) := var 0
    let z1 := pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)
    let Δ := lt A (Syn.shift K) :: List.map Fm.shift Γ
    have hpt_pos := Fubini.col_pt (Γ := Δ) (doubleCosetZB3 H U f).pos A Y1 z1
    have hpt_neg := Fubini.col_pt (Γ := Δ) (doubleCosetZB3 H U f).neg A Y1 z1
    have hh : Δ ⊢[PRAAx] fstT z1 ≐ pairT (pairT p1 N1) zU1 := fst_pair _ _
    have hpN : Δ ⊢[PRAAx] fstT (fstT z1) ≐ pairT p1 N1 := (fst_congr hh).eqTrans (fst_pair _ _)
    have hp' : Δ ⊢[PRAAx] fstT (fstT (fstT z1)) ≐ p1 := (fst_congr hpN).eqTrans (fst_pair _ _)
    have hN' : Δ ⊢[PRAAx] sndT (fstT (fstT z1)) ≐ N1 := (snd_congr hpN).eqTrans (snd_pair _ _)
    have hzU' : Δ ⊢[PRAAx] sndT (fstT z1) ≐ zU1 := (snd_congr hh).eqTrans (snd_pair _ _)
    have hHf : Δ ⊢[PRAAx] sndT z1 ≐ pairT zH1 zf1 := snd_pair _ _
    have hzH' : Δ ⊢[PRAAx] fstT (sndT z1) ≐ zH1 := (fst_congr hHf).eqTrans (fst_pair _ _)
    have hzf' : Δ ⊢[PRAAx] sndT (sndT z1) ≐ zf1 := (snd_congr hHf).eqTrans (snd_pair _ _)
    have h3_pos : Δ ⊢[PRAAx] inst3 (doubleCosetZB3 H U f).pos A Y1 z1 ≐
        inst2 H A zH1 * inst2 f.pos (mul p1 N1 N1 N1 A (inst2 U Y1 zU1)) zf1 := by
      change Δ ⊢[PRAAx] Syn.subst ![A, Y1, z1] (doubleCosetZB3 H U f).pos ≐ _
      simp only [doubleCosetZB3, PTm.subst_mul, subst_inst2, subst_mul, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ipra_rw [hp', hN', hzU', hzH', hzf'] using [subst_inst2, subst_mul]
    have h3_neg : Δ ⊢[PRAAx] inst3 (doubleCosetZB3 H U f).neg A Y1 z1 ≐
        inst2 H A zH1 * inst2 f.neg (mul p1 N1 N1 N1 A (inst2 U Y1 zU1)) zf1 := by
      change Δ ⊢[PRAAx] Syn.subst ![A, Y1, z1] (doubleCosetZB3 H U f).neg ≐ _
      simp only [doubleCosetZB3, PTm.subst_mul, subst_inst2, subst_mul, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ipra_rw [hp', hN', hzU', hzH', hzf'] using [subst_inst2, subst_mul]
    let Uinv1 := frameInverse p1 N1 N1 (inst2 U Y1 zU1)
    have hsc := indScaleZB_val (Γ := Δ) H (mulRightZB f) A zH1 (pairT (mulRightData p1 N1 (inst2 U Y1 zU1) Uinv1) zf1)
    have hmr := mulRightZB_val (Γ := Δ) f p1 N1 (inst2 U Y1 zU1) Uinv1 A zf1
    have hz1_sh : Syn.shift z = z1 := by dsimp only [z, z1, p1, N1, zU1, zH1, zf1, Syn.shift]; simp only [subst_pairT]
    apply ZT.derive
    change ZT.toZ Δ (colZB.val A (pairT Y1 (Syn.shift z))) =
      ZT.toZ Δ ((indScaleZB H (mulRightZB f)).val A (pairT zH1 (pairT (mulRightData p1 N1 (inst2 U Y1 zU1) Uinv1) zf1)))
    rw [hz1_sh, ZT.toZ_eq hsc, ZT.toZ_mul, ZT.toZ_eq hmr, ZT.toZ_ofNat]
    simp only [ZT.toZ, ZB.val, colZB]
    rw [natEq (hpt_pos.eqTrans h3_pos), natEq (hpt_neg.eqTrans h3_neg)]
    simp only [Q.mk_mul, map_mul]
    ring
  apply ZT.derive
  rw [hcol_eq, hcongr]

/-- 1. Right multiplication by an invertible matrix `U ∈ GL_N(𝔽_p)` permutes `M_N(𝔽_p)`. -/
theorem mulRight_permutes {p N U Uinv : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N U Uinv) :
    Γ ⊢[PRAAx] permutes mulRightBody mulRightInvBody (size p N N) (mulRightData p N U Uinv) := by
  have h1 := le_trans Common.one_le_two hp
  have hrev := basisChange_reverse hp hbc
  have hr1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 mulRightBody (var 0) (Syn.shift (mulRightData p N U Uinv))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_mulRightData]
    have hm := mulRightBody_at (Γ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ) (Syn.shift p) (Syn.shift N) (Syn.shift U) (Syn.shift Uinv) (var 0)
    exact lt_congr hm.eqSymm (.eqRefl _) (mul_lt _ _ _ (var 0) (Syn.shift U) h1)
  have hr2 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      lt (inst2 mulRightInvBody (var 0) (Syn.shift (mulRightData p N U Uinv))) (Syn.shift (size p N N))) := by
    ipra_enter [hA] with [h1] using [subst_lt, subst_size, subst_inst2, subst_mulRightData]
    have hm := mulRightInvBody_at (Γ := lt (var 0) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) :: List.map Fm.shift Γ) (Syn.shift p) (Syn.shift N) (Syn.shift U) (Syn.shift Uinv) (var 0)
    exact lt_congr hm.eqSymm (.eqRefl _) (mul_lt _ _ _ (var 0) (Syn.shift Uinv) h1)
  have hl : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 mulRightInvBody (inst2 mulRightBody (var 0) (Syn.shift (mulRightData p N U Uinv)))
        (Syn.shift (mulRightData p N U Uinv)) ≐ var 0) := by
    ipra_enter [hA] with [hp, h1, hrev] using [subst_lt, subst_size, subst_inst2, subst_mulRightData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let U1 := Syn.shift U; let Uinv1 := Syn.shift Uinv
    let A : PTm (n + 1) := var 0
    let Δ := lt A (size p1 N1 N1) :: List.map Fm.shift Γ
    have h1m := mulRightBody_at (Γ := Δ) p1 N1 U1 Uinv1 A
    have h2m := (congrInst2 mulRightInvBody h1m (.eqRefl _)).eqTrans
      (mulRightInvBody_at (Γ := Δ) p1 N1 U1 Uinv1 (mul p1 N1 N1 N1 A U1))
    have hinv : Δ ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 A U1) Uinv1 ≐ A :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N1 N1 N1 N1 A U1 Uinv1 h1).eqTrans
        ((mul_eq p1 N1 N1 N1 (.eqRefl A) hrev).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp hA))
    exact h2m.eqTrans hinv
  have hri : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 mulRightBody (inst2 mulRightInvBody (var 0) (Syn.shift (mulRightData p N U Uinv)))
        (Syn.shift (mulRightData p N U Uinv)) ≐ var 0) := by
    ipra_enter [hA] with [hp, h1, hbc] using [subst_lt, subst_size, subst_inst2, subst_mulRightData]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let U1 := Syn.shift U; let Uinv1 := Syn.shift Uinv
    let A : PTm (n + 1) := var 0
    let Δ := lt A (size p1 N1 N1) :: List.map Fm.shift Γ
    have h1m := mulRightInvBody_at (Γ := Δ) p1 N1 U1 Uinv1 A
    have h2m := (congrInst2 mulRightBody h1m (.eqRefl _)).eqTrans
      (mulRightBody_at (Γ := Δ) p1 N1 U1 Uinv1 (mul p1 N1 N1 N1 A Uinv1))
    have hinv : Δ ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 A Uinv1) U1 ≐ A :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N1 N1 N1 N1 A Uinv1 U1 h1).eqTrans
        ((mul_eq p1 N1 N1 N1 (.eqRefl A) hbc.andE₂.andE₂).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp hA))
    exact h2m.eqTrans hinv
  exact .andI hr1 (.andI hr2 (.andI hl hri))

/-- 2. A signed sum over a subset `H` of `M_N(𝔽_p)` closed under right multiplication by `U` and
`Uinv` is invariant under right multiplication by `U`. -/
theorem subgroup_signed_sum_mul_right_eq (H : PTm 2) (f : ZB)
    {p N U Uinv zH zf : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N U Uinv)
    (hbool : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 H (var 0) (Syn.shift zH) ≐ zero ⋎ inst2 H (var 0) (Syn.shift zH) ≐ one))
    (hclosed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 H (var 0) (Syn.shift zH) ≐ one ⟶
      inst2 H (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (var 0) (Syn.shift U)) (Syn.shift zH) ≐ one))
    (hclosed_inv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 H (var 0) (Syn.shift zH) ≐ one ⟶
      inst2 H (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (var 0) (Syn.shift Uinv)) (Syn.shift zH) ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB H f).sum (size p N N) (pairT zH zf))
      ((indScaleZB H (mulRightZB f)).sum (size p N N) (pairT zH (pairT (mulRightData p N U Uinv) zf))) := by
  have h1 := le_trans Common.one_le_two hp
  have hperm := mulRight_permutes hp hbc
  have hsw : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB H (mulRightZB f)).sum (size p N N) (pairT zH (pairT (mulRightData p N U Uinv) zf)))
      ((indScaleZB H f).sum (size p N N) (pairT zH zf)) := by
    refine signed_sum (embeds_of_permutes hperm) ?_
    ipra_enter [hA] with [hp, h1, hbc, hbool, hclosed, hclosed_inv]
      using [subst_lt, subst_le, subst_basisChange, subst_size, subst_inst2, subst_mul,
             subst_mulRightData, subst_pairT, ZT.subst_eq, ZB.subst_val]
    let p1 := Syn.shift p; let N1 := Syn.shift N; let U1 := Syn.shift U; let Uinv1 := Syn.shift Uinv
    let zH1 := Syn.shift zH; let zf1 := Syn.shift zf; let A : PTm (n + 1) := var 0
    let Δ := lt A (size p1 N1 N1) :: List.map Fm.shift Γ
    have hAU_eq : Δ ⊢[PRAAx] inst2 mulRightBody A (mulRightData p1 N1 U1 Uinv1) ≐ mul p1 N1 N1 N1 A U1 :=
      mulRightBody_at p1 N1 U1 Uinv1 A
    have hAU_lt : Δ ⊢[PRAAx] lt (mul p1 N1 N1 N1 A U1) (size p1 N1 N1) := mul_lt N1 N1 N1 A U1 h1
    have hback : Δ ⊢[PRAAx] mul p1 N1 N1 N1 (mul p1 N1 N1 N1 A U1) Uinv1 ≐ A :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N1 N1 N1 N1 A U1 Uinv1 h1).eqTrans
        ((mul_eq p1 N1 N1 N1 (.eqRefl A) (basisChange_reverse hp hbc)).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp hA))
    have hbA : Δ ⊢[PRAAx] inst2 H A zH1 ≐ zero ⋎ inst2 H A zH1 ≐ one := by
      have hq := Prf.allE A hbool
      simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
        PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact hq.impE hA
    have hbAU : Δ ⊢[PRAAx] inst2 H (mul p1 N1 N1 N1 A U1) zH1 ≐ zero ⋎
        inst2 H (mul p1 N1 N1 N1 A U1) zH1 ≐ one := by
      have hq := Prf.allE (mul p1 N1 N1 N1 A U1) hbool
      simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
        PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
        subst_up_shift_raw, subst_inst_shift_raw] at hq
      exact hq.impE hAU_lt
    have hHA_eq : Δ ⊢[PRAAx] inst2 H A zH1 ≐ inst2 H (mul p1 N1 N1 N1 A U1) zH1 := by
      refine .orE hbA ?_ ?_
      · have hA0 : (inst2 H A zH1 ≐ zero) :: Δ ⊢[PRAAx] inst2 H A zH1 ≐ zero := Prf.hyp0
        refine .orE hbAU.wk ?_ ?_
        · exact hA0.wk.eqTrans Prf.hyp0.eqSymm
        · let Δ2 := (inst2 H (mul p1 N1 N1 N1 A U1) zH1 ≐ one) :: (inst2 H A zH1 ≐ zero) :: Δ
          have hAU1 : Δ2 ⊢[PRAAx] inst2 H (mul p1 N1 N1 N1 A U1) zH1 ≐ one := Prf.hyp0
          have hci := hclosed_inv.wk (ψ := inst2 H A zH1 ≐ zero)
          have hci2 := hci.wk (ψ := inst2 H (mul p1 N1 N1 N1 A U1) zH1 ≐ one)
          simp only [subst_up_shift_raw] at hci2
          have hq := Prf.allE (mul p1 N1 N1 N1 A U1) hci2
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2, subst_mul,
            subst_one_local, Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq
          have hA1 := (congrInst2 H hback.wk.wk (.eqRefl zH1)).eqSymm.eqTrans ((hq.impE hAU_lt.wk.wk).impE hAU1)
          exact .botE _ (one_ne_zero _ (hA1.eqSymm.eqTrans hA0.wk))
      · let Δ1 := (inst2 H A zH1 ≐ one) :: Δ
        have hA1 : Δ1 ⊢[PRAAx] inst2 H A zH1 ≐ one := Prf.hyp0
        have hcl := hclosed.wk (ψ := inst2 H A zH1 ≐ one)
        simp only [subst_up_shift_raw] at hcl
        have hq := Prf.allE A hcl
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2, subst_mul,
          subst_one_local, Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq
        exact hA1.eqTrans ((hq.impE hA.wk).impE hA1).eqSymm
    have h1' := indScaleZB_val (Γ := Δ) H f (mul p1 N1 N1 N1 A U1) zH1 zf1
    have h2' := indScaleZB_val (Γ := Δ) H (mulRightZB f) A zH1 (pairT (mulRightData p1 N1 U1 Uinv1) zf1)
    have h3' := mulRightZB_val (Γ := Δ) f p1 N1 U1 Uinv1 A zf1
    have harg : Δ ⊢[PRAAx] ZT.eq ((indScaleZB H f).val (mul p1 N1 N1 N1 A U1) (pairT zH1 zf1))
        ((indScaleZB H f).val (inst2 mulRightBody A (mulRightData p1 N1 U1 Uinv1)) (pairT zH1 zf1)) := by
      apply ZT.derive
      have hpos := congrInst2 (indScaleZB H f).pos hAU_eq.eqSymm (.eqRefl (pairT zH1 zf1))
      have hneg := congrInst2 (indScaleZB H f).neg hAU_eq.eqSymm (.eqRefl (pairT zH1 zf1))
      simp only [ZT.toZ, ZB.val]
      rw [natEq hpos, natEq hneg]
    apply ZT.derive
    dsimp only [Δ, A, p1, N1, U1, Uinv1, zH1, zf1, Syn.shift] at h1' h2' h3' harg hHA_eq ⊢
    rw [ZT.toZ_eq h2', ZT.toZ_mul, ZT.toZ_ofNat, natEq hHA_eq, ZT.toZ_eq h3',
      ← ZT.toZ_ofNat, ← ZT.toZ_mul, ← ZT.toZ_eq h1', ZT.toZ_eq harg]
  apply ZT.derive
  exact (ZT.toZ_eq hsw).symm

/-- 3. Global vanishing from coset-wise vanishing under right multiplication by a nonempty family
`U(Y, zU) ∈ GL_N(𝔽_p)` (`Y < M`, `M ≥ 1`) preserving a boolean subset indicator `H`. -/
theorem subgroup_signed_sum_zero_of_coset_zero (H U : PTm 2) (f : ZB)
    {p N M zH zU zf : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hM : Γ ⊢[PRAAx] le one M)
    (hbool : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 H (var 0) (Syn.shift zH) ≐ zero ⋎ inst2 H (var 0) (Syn.shift zH) ≐ one))
    (hU_gl : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      isGL (Syn.shift p) (Syn.shift N) (inst2 U (var 0) (Syn.shift zU))))
    (hclosed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p N N))) ⟶
        inst2 H (var 0) (Syn.shift (Syn.shift zH)) ≐ one ⟶
        inst2 H (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 0)
          (inst2 U (var 1) (Syn.shift (Syn.shift zU)))) (Syn.shift (Syn.shift zH)) ≐ one)))
    (hclosed_inv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p N N))) ⟶
        inst2 H (var 0) (Syn.shift (Syn.shift zH)) ≐ one ⟶
        inst2 H (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 0)
          (frameInverse (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift N)) (inst2 U (var 1) (Syn.shift (Syn.shift zU)))))
          (Syn.shift (Syn.shift zH)) ≐ one)))
    (hcoset : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
      inst2 H (var 0) (Syn.shift zH) ≐ one ⟶
      ZT.eq ((cosetEvalZB U f).sum (Syn.shift M)
        (pairT (pairT (pairT (Syn.shift p) (Syn.shift N)) (pairT (var 0) (Syn.shift zU))) (Syn.shift zf)))
        (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB H f).sum (size p N N) (pairT zH zf)) (ZT.ofNat zero) := by
  let z3 := pairT (pairT (pairT p N) zU) (pairT zH zf)
  let D := doubleCosetZB3 H U f
  let S := (indScaleZB H f).sum (size p N N) (pairT zH zf)
  have hfub := ZB3.toZ_fubini (Γ := Γ) D (size p N N) M z3
  have hrows : ZT.toZ Γ (D.rows.sum (size p N N) (pairT M z3)) = 0 := by
    have hz : Γ ⊢[PRAAx] ZT.eq (D.rows.sum (size p N N) (pairT M z3))
        ((0 : ZB).sum (size p N N) (pairT M z3)) := by
      refine ZT.derive ?_
      refine ZB.toZ_sum_congr D.rows (0 : ZB) (pairT M z3) (pairT M z3) (size p N N) ?_
      ipra_enter [hA]
      let p1 := Syn.shift p; let N1 := Syn.shift N; let M1 := Syn.shift M
      let zH1 := Syn.shift zH; let zU1 := Syn.shift zU; let zf1 := Syn.shift zf
      let A : PTm (n + 1) := var 0
      let Δ := lt A (size p1 N1 N1) :: List.map Fm.shift Γ
      have hbool1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p1 N1 N1)) ⟶
          inst2 H (var 0) (Syn.shift zH1) ≐ zero ⋎ inst2 H (var 0) (Syn.shift zH1) ≐ one) := by
        have hs := (hbool.subst (fun i => var i.succ)).wk (ψ := lt A (size p1 N1 N1))
        dsimp only [p1, N1, zH1, Syn.shift, Fm.shift] at hs ⊢
        simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_size,
          subst_inst2, PTm.subst_zero, subst_one_local, Syn.subst_var, up_zero,
          subst_up_shift_raw] at hs ⊢
        exact hs
      have hcoset1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p1 N1 N1)) ⟶
          inst2 H (var 0) (Syn.shift zH1) ≐ one ⟶
          ZT.eq ((cosetEvalZB U f).sum (Syn.shift M1)
            (pairT (pairT (pairT (Syn.shift p1) (Syn.shift N1)) (pairT (var 0) (Syn.shift zU1))) (Syn.shift zf1)))
            (ZT.ofNat zero)) := by
        have hs := (hcoset.subst (fun i => var i.succ)).wk (ψ := lt A (size p1 N1 N1))
        dsimp only [p1, N1, M1, zH1, zU1, zf1, Syn.shift, Fm.shift] at hs ⊢
        simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
          subst_pairT, ZT.subst_eq, ZT.subst_ofNat, ZB.subst_sum, subst_one_local,
          PTm.subst_zero, Syn.subst_var, up_zero, subst_up_shift_raw] at hs ⊢
        exact hs
      have hHA_cases : Δ ⊢[PRAAx] inst2 H A zH1 ≐ zero ⋎ inst2 H A zH1 ≐ one := by
        have hq := Prf.allE A hbool1
        dsimp only [Syn.shift] at hq
        simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
          PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero,
          subst_inst_shift_raw] at hq
        exact hq.impE hA
      have hval_zero : Δ ⊢[PRAAx] ZT.eq ((0 : ZB).val A (pairT M1 (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)))) (ZT.ofNat zero) := by
        apply ZT.derive
        simp only [ZT.toZ, ZB.val, ZT.ofNat]
        change Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) A _)) -
          Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) A _)) =
          Groth.ι (Q.mk Δ zero) - Groth.ι (Q.mk Δ zero)
        ring
      have hrow := doubleCosetZB3_row_val (Γ := Δ) H U f p1 N1 zU1 zH1 zf1 A M1
      have hzero_rhs : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (inst2 H A zH1) *
          (cosetEvalZB U f).sum M1 (pairT (pairT (pairT p1 N1) (pairT A zU1)) zf1)) (ZT.ofNat zero) := by
        refine .orE hHA_cases ?_ ?_
        · apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq Prf.hyp0]
          simp only [Q.mk_zero, map_zero]
          ring
        · have hA1 : (inst2 H A zH1 ≐ one) :: Δ ⊢[PRAAx] inst2 H A zH1 ≐ one := Prf.hyp0
          have hq := Prf.allE A (hcoset1.wk (ψ := inst2 H A zH1 ≐ one))
          dsimp only [Syn.shift] at hq
          simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2, subst_pairT,
            ZT.subst_eq, ZT.subst_ofNat, ZB.subst_sum, subst_one_local, PTm.subst_zero,
            Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq
          have hcz := (hq.impE hA.wk).impE hA1
          apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_eq hcz, ZT.toZ_ofNat, ZT.toZ_ofNat]
          simp only [Q.mk_zero, map_zero]
          ring
      apply ZT.derive
      have hsh_pair' : pairT (Syn.subst (fun i => var i.succ) M) (Syn.subst (fun i => var i.succ) z3) =
          pairT M1 (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)) := by
        dsimp only [M1, z3, p1, N1, zU1, zH1, zf1, Syn.shift]; simp only [subst_pairT]
      rw [hsh_pair']
      have h1_eq : ZT.toZ Δ (D.rows.val A (pairT M1 (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)))) =
          ZT.toZ Δ (ZT.ofNat (inst2 H A zH1) * (cosetEvalZB U f).sum M1 (pairT (pairT (pairT p1 N1) (pairT A zU1)) zf1)) :=
        ZT.toZ_eq hrow
      exact (by rw [h1_eq, ZT.toZ_eq hzero_rhs, ← ZT.toZ_eq hval_zero] :
        ZT.toZ Δ (D.rows.val A (pairT M1 (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)))) =
          ZT.toZ Δ ((0 : ZB).val A (pairT M1 (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)))))
    rw [ZT.toZ_eq hz, ZB.toZ_sum_zeroB]
  have hcols : ZT.toZ Γ (D.cols.sum M (pairT (size p N N) z3)) =
      ZT.toZ Γ (ZT.ofNat M * S) := by
    have hconst_pos : ZT.toZ Γ (D.cols.sum M (pairT (size p N N) z3)) =
        ZT.toZ Γ ((⟨var 1, (zero : PTm 2)⟩ : ZB).sum M S.pos) -
        ZT.toZ Γ ((⟨var 1, (zero : PTm 2)⟩ : ZB).sum M S.neg) := by
      have hsub : ZT.toZ Γ (D.cols.sum M (pairT (size p N N) z3)) =
          ZT.toZ Γ ((⟨fstT (var 1), sndT (var 1)⟩ : ZB).sum M (pairT S.pos S.neg)) := by
        refine ZB.toZ_sum_congr D.cols ⟨fstT (var 1), sndT (var 1)⟩ _ _ M ?_
        ipra_enter [hY]
        let p1 := Syn.shift p; let N1 := Syn.shift N; let M1 := Syn.shift M
        let zH1 := Syn.shift zH; let zU1 := Syn.shift zU; let zf1 := Syn.shift zf
        let Y : PTm (n + 1) := var 0
        let Δ := lt Y M1 :: List.map Fm.shift Γ
        have hp1 : Δ ⊢[PRAAx] le two p1 := by
          have hs := (hp.subst (fun i => var i.succ)).wk (ψ := lt Y M1)
          dsimp only [Syn.shift, p1, Fm.shift] at hs ⊢
          simp only [subst_le, two, PTm.subst_succ, PTm.subst_zero] at hs ⊢
          exact hs
        have hbool1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p1 N1 N1)) ⟶
            inst2 H (var 0) (Syn.shift zH1) ≐ zero ⋎ inst2 H (var 0) (Syn.shift zH1) ≐ one) := by
          have hs := (hbool.subst (fun i => var i.succ)).wk (ψ := lt Y M1)
          dsimp only [p1, N1, zH1, Syn.shift, Fm.shift] at hs ⊢
          simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_size,
            subst_inst2, PTm.subst_zero, subst_one_local, Syn.subst_var, up_zero,
            subst_up_shift_raw] at hs ⊢
          exact hs
        have hU_gl1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M1) ⟶
            isGL (Syn.shift p1) (Syn.shift N1) (inst2 U (var 0) (Syn.shift zU1))) := by
          have hs := (hU_gl.subst (fun i => var i.succ)).wk (ψ := lt Y M1)
          dsimp only [p1, N1, M1, zU1, Syn.shift, Fm.shift] at hs ⊢
          simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_isGL, subst_inst2,
            Syn.subst_var, up_zero, subst_up_shift_raw] at hs ⊢
          exact hs
        have hclosed1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M1) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p1 N1 N1))) ⟶
              inst2 H (var 0) (Syn.shift (Syn.shift zH1)) ≐ one ⟶
              inst2 H (mul (Syn.shift (Syn.shift p1)) (Syn.shift (Syn.shift N1))
                (Syn.shift (Syn.shift N1)) (Syn.shift (Syn.shift N1)) (var 0)
                (inst2 U (var 1) (Syn.shift (Syn.shift zU1)))) (Syn.shift (Syn.shift zH1)) ≐ one)) := by
          have hs := (hclosed.subst (fun i => var i.succ)).wk (ψ := lt Y M1)
          dsimp only [p1, N1, M1, zH1, zU1, Syn.shift, Fm.shift] at hs ⊢
          simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
            subst_mul, subst_one_local, Syn.subst_var, up_zero,
            subst_up_shift_raw] at hs ⊢
          exact hs
        have hclosed_inv1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M1) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p1 N1 N1))) ⟶
              inst2 H (var 0) (Syn.shift (Syn.shift zH1)) ≐ one ⟶
              inst2 H (mul (Syn.shift (Syn.shift p1)) (Syn.shift (Syn.shift N1))
                (Syn.shift (Syn.shift N1)) (Syn.shift (Syn.shift N1)) (var 0)
                (frameInverse (Syn.shift (Syn.shift p1)) (Syn.shift (Syn.shift N1))
                  (Syn.shift (Syn.shift N1)) (inst2 U (var 1) (Syn.shift (Syn.shift zU1)))))
                (Syn.shift (Syn.shift zH1)) ≐ one)) := by
          have hs := (hclosed_inv.subst (fun i => var i.succ)).wk (ψ := lt Y M1)
          dsimp only [p1, N1, M1, zH1, zU1, Syn.shift, Fm.shift] at hs ⊢
          simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
            subst_mul, subst_frameInverse, subst_one_local, Syn.subst_var, up_zero,
            subst_up_shift_raw] at hs ⊢
          exact hs
        have hcol := doubleCosetZB3_col_val (Γ := Δ) H U f p1 N1 zU1 zH1 zf1 Y (size p1 N1 N1)
        have hq_gl := Prf.allE Y hU_gl1
        dsimp only [Syn.shift] at hq_gl
        simp only [Fm.subst_imp, subst_lt, subst_isGL, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift_raw] at hq_gl
        have hUY_gl := hq_gl.impE hY
        have hbc := (isGL_iff_basisChange hp1).mp hUY_gl
        have hcl1 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p1 N1 N1)) ⟶
            inst2 H (var 0) (Syn.shift zH1) ≐ one ⟶
            inst2 H (mul (Syn.shift p1) (Syn.shift N1) (Syn.shift N1) (Syn.shift N1)
              (var 0) (Syn.shift (inst2 U Y zU1))) (Syn.shift zH1) ≐ one) := by
          have hq1 := Prf.allE Y hclosed1
          dsimp only [Syn.shift] at hq1 ⊢
          simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_size,
            subst_inst2, subst_mul, subst_one_local, Syn.subst_var, Syn.inst_zero, up_zero,
            up_inst_one, subst_up_shift_raw, subst_inst_shift_raw] at hq1 ⊢
          exact hq1.impE hY
        have hcl2 : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p1 N1 N1)) ⟶
            inst2 H (var 0) (Syn.shift zH1) ≐ one ⟶
            inst2 H (mul (Syn.shift p1) (Syn.shift N1) (Syn.shift N1) (Syn.shift N1)
              (var 0) (Syn.shift (frameInverse p1 N1 N1 (inst2 U Y zU1)))) (Syn.shift zH1) ≐ one) := by
          have hq1 := Prf.allE Y hclosed_inv1
          dsimp only [Syn.shift] at hq1 ⊢
          simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_size,
            subst_inst2, subst_mul, subst_frameInverse, subst_one_local, Syn.subst_var,
            Syn.inst_zero, up_zero, up_inst_one, subst_up_shift_raw, subst_inst_shift_raw] at hq1 ⊢
          exact hq1.impE hY
        have hinv := subgroup_signed_sum_mul_right_eq H f (zf := zf1) hp1 hbc hbool1 hcl1 hcl2
        have hsh_p : pairT (size p1 N1 N1) (Syn.shift z3) =
            pairT (size p1 N1 N1) (pairT (pairT (pairT p1 N1) zU1) (pairT zH1 zf1)) := by
          dsimp only [z3, p1, N1, zU1, zH1, zf1, Syn.shift]; simp only [subst_pairT]
        have hS_sh : ZT.subst (fun i => var i.succ) S = (indScaleZB H f).sum (size p1 N1 N1) (pairT zH1 zf1) := by
          dsimp only [S, p1, N1, zH1, zf1, Syn.shift]; simp only [ZB.subst_sum, subst_size, subst_pairT]
        have hf_eq : Δ ⊢[PRAAx] fstT (pairT (Syn.shift S.pos) (Syn.shift S.neg)) ≐ Syn.shift S.pos := fst_pair _ _
        have hs_eq : Δ ⊢[PRAAx] sndT (pairT (Syn.shift S.pos) (Syn.shift S.neg)) ≐ Syn.shift S.neg := snd_pair _ _
        apply ZT.derive
        dsimp only [p1, N1, Syn.shift] at hsh_p
        dsimp only [Δ, Y, M1, p1, N1, zU1, zH1, zf1, Syn.shift] at hcol hinv hS_sh
        dsimp only [D, zU1, zH1, zf1, Syn.shift]
        rw [hsh_p]
        dsimp only [zU1, zH1, zf1, Syn.shift]
        rw [ZT.toZ_eq hcol, ← ZT.toZ_eq hinv, ← hS_sh]
        simp only [ZT.toZ, ZB.val, inst2_unfold, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp only [Δ, Y, M1, Syn.shift, ZT.subst] at hf_eq hs_eq ⊢
        rw [natEq hf_eq, natEq hs_eq]
      rw [hsub, ZB.toZ_sum, ZB.toZ_sum, ZB.toZ_sum]
      have h1_c := natEq (sum_congr_bounded (Γ := Γ) (fstT (var 1)) (var 1 : PTm 2) (pairT S.pos S.neg) S.pos M
        (by
          refine .allI (.impI ?_)
          rw [inst2_unfold, inst2_unfold]
          simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_one, Syn.shift, subst_pairT]
          exact fst_pair _ _))
      have h2_c := natEq (sum_congr_bounded (Γ := Γ) (sndT (var 1)) (var 1 : PTm 2) (pairT S.pos S.neg) S.neg M
        (by
          refine .allI (.impI ?_)
          rw [inst2_unfold, inst2_unfold]
          simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_one, Syn.shift, subst_pairT]
          exact snd_pair _ _))
      have hz0 := natEq (sum_zeroB (Γ := Γ) M S.pos)
      have hz1 := natEq (sum_zeroB (Γ := Γ) M S.neg)
      simp only [Q.mk_zero, map_zero] at hz0 hz1
      linear_combination h1_c - h2_c + hz0 - hz1
    have hp_c := natEq (sum_const_param (Γ := Γ) M S.pos)
    have hn_c := natEq (sum_const_param (Γ := Γ) M S.neg)
    have hz0 := natEq (sum_zeroB (Γ := Γ) M S.pos)
    have hz1 := natEq (sum_zeroB (Γ := Γ) M S.neg)
    simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at hp_c hn_c hz0 hz1
    rw [hconst_pos, ZB.toZ_sum, ZB.toZ_sum, ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    linear_combination hp_c - hn_c - hz0 + hz1
  apply zt_mul_eq_cancel_nat_left hM
  apply ZT.derive
  rw [← hcols, ← hfub, hrows, ZT.toZ_mul, ZT.toZ_ofNat]
  change 0 = _ * (Groth.ι (Q.mk Γ zero) - Groth.ι (Q.mk Γ zero))
  simp only [Q.mk_zero, map_zero, sub_self]
  ring

private theorem twoFlag_jointStab_mul {F G : PTm 2} {p N r s zF zG A W : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hA_gl : Γ ⊢[PRAAx] isGL p N A)
    (hA_stab : Γ ⊢[PRAAx] preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG)
    (hW_gl : Γ ⊢[PRAAx] isGL p N W)
    (hW_stab : Γ ⊢[PRAAx] preservesFlag F p N r W zF ⋏ preservesFlag G p N s W zG) :
    Γ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) (mul p N N N A W)
      (twoFlagJointStabData p N r s zF zG) ≐ one := by
  have hp2 := hp.andE₁
  have h1 := le_trans Common.one_le_two hp2
  have hbc : Γ ⊢[PRAAx] basisChange p N (twoFlagBasis F G p N r s zF zG)
      (twoFlagBasisInv F G p N r s zF zG) := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
  let x := pairT s (twoFlagData p N zF zG)
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  have hsumN : Γ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hA_mb := (twoFlag_mbu_iff_preserves hp hF hG hs1 hA_gl.andE₁).mpr hA_stab
  have hW_mb := (twoFlag_mbu_iff_preserves hp hF hG hs1 hW_gl.andE₁).mpr hW_stab
  have htr : Γ ⊢[PRAAx] isTransitiveMask lexDomMask (r * s) s := lexDomMask_isTransitive (r * s) s
  have hprod_mb := maskedBlockUpper_mul w lexDomMask h1 htr hA_mb hW_mb
  have hc := conjugate_mul_compat hp2 hbc hA_gl.andE₁ hW_gl.andE₁
  have hmat_eq : Γ ⊢[PRAAx]
      mul p (compSum w (r * s) x) (compSum w (r * s) x) (compSum w (r * s) x)
        (conjugate p N L P A) (conjugate p N L P W) ≐
      conjugate p N L P (mul p N N N A W) :=
    (mul_congr_size hsumN).eqTrans hc.eqSymm
  have hAW_mb := isMaskedBlockUpper_congr_mat w lexDomMask hmat_eq hprod_mb
  have hAW_gl := isGL_mul hp2 hA_gl hW_gl
  have hAW_stab := (twoFlag_mbu_iff_preserves hp hF hG hs1 hAW_gl.andE₁).mp hAW_mb
  exact (twoFlagJointStabInd_eq_one_iff hp hF hG hAW_gl.andE₁).mpr (.andI hAW_gl hAW_stab)

/-- 4. Right multiplication by a conjugate `V = P * U * L` of an element `U` in the concrete
two-flag masked block-upper-triangular stabilizer preserves `twoFlagJointStabInd F G` and its inverse. -/
theorem twoFlag_jointStab_mul_right_closed {F G : PTm 2} {p N r s zF zG U : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hU_gl : Γ ⊢[PRAAx] isGL p N U)
    (hU_mbu : let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
      let x := pairT s (twoFlagData p N zF zG)
      Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd w lexDomMask) U (mbuData p (r * s) x s) ≐ one) :
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let V := conjugate p N P L U
    Γ ⊢[PRAAx] isGL p N V ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one ⟶
        inst2 (twoFlagJointStabInd F G)
          (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (var 0) (Syn.shift V))
          (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one ⋏
        inst2 (twoFlagJointStabInd F G)
          (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (var 0)
            (frameInverse (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift V)))
          (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one) := by
  intro P L V
  have hp2 := hp.andE₁
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hrev := basisChange_swap hp2 hbc
  have hV_gl : Γ ⊢[PRAAx] isGL p N V := (isGL_conjugate_iff hp2 hrev hU_gl.andE₁).mpr hU_gl
  let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
  let x := pairT s (twoFlagData p N zF zG)
  have hU_mb := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s U).mp hU_mbu
  have hU_mb' : Γ ⊢[PRAAx] isMaskedBlockUpper w lexDomMask p (r * s) x s
      (conjugate p N L P V) := by
    have heq := conjugate_inverse hp2 hbc.andE₂.andE₂ hU_gl.andE₁
    exact isMaskedBlockUpper_congr_mat w lexDomMask heq.eqSymm hU_mb
  have hV_stab := (twoFlag_mbu_iff_preserves hp hF hG hs1 hV_gl.andE₁).mp hU_mb'
  have hVinv_gl := isGL_inv hp2 hV_gl
  have hVinv_stab := twoFlag_joint_stabilizer_inv hp hF hG hV_gl hV_stab
  refine .andI hV_gl ?_
  refine .allI (.impI (.impI ?_))
  let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let s1 := Syn.shift s
  let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let V1 := Syn.shift V
  let A : PTm (n + 1) := var 0
  let Δ := (inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one) ::
    lt A (Syn.shift (size p N N)) :: List.map Fm.shift Γ
  have hsz : Syn.shift (size p N N) = size p1 N1 N1 := subst_size _ p N N
  have hd : Syn.shift (twoFlagJointStabData p N r s zF zG) =
      twoFlagJointStabData p1 N1 r1 s1 zF1 zG1 := subst_twoFlagJointStabData _ p N r s zF zG
  have hA : Δ ⊢[PRAAx] lt A (size p1 N1 N1) := by
    have h : Δ ⊢[PRAAx] lt A (Syn.shift (size p N N)) :=
      Prf.wk (ψ := inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one)
        (Prf.hyp0 (Γ := List.map Fm.shift Γ) (φ := lt A (Syn.shift (size p N N))))
    exact (congrArg (fun t => Δ ⊢[PRAAx] lt A t) hsz).mp h
  have hA1 : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) ≐ one := by
    have h : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one :=
      Prf.hyp0
    exact (congrArg (fun t => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A t ≐ one) hd).mp h
  have lift : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
      (Δ ⊢[PRAAx] φ.subst (fun i => var i.succ)) := fun h =>
    ((h.subst (fun i => var i.succ)).wk (ψ := lt A (Syn.shift (size p N N)))).wk
      (ψ := inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one)
  have hp1 : Δ ⊢[PRAAx] prime p1 := by
    have h := lift hp; simp only [subst_prime_local] at h; exact h
  have hF1 : Δ ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := by
    have h := lift hF; simp only [subst_isFlag] at h; exact h
  have hG1 : Δ ⊢[PRAAx] isFlag G p1 N1 s1 zG1 := by
    have h := lift hG; simp only [subst_isFlag] at h; exact h
  have hs1' : Δ ⊢[PRAAx] le one s1 := by
    have h := lift hs1; simp only [subst_le, subst_one_local] at h; exact h
  have hV_gl1 : Δ ⊢[PRAAx] isGL p1 N1 V1 := by
    have h := lift hV_gl; simp only [subst_isGL] at h; exact h
  have hV_stab1 : Δ ⊢[PRAAx] preservesFlag F p1 N1 r1 V1 zF1 ⋏ preservesFlag G p1 N1 s1 V1 zG1 := by
    have h := lift hV_stab; simp only [Fm.subst_and, subst_preservesFlag] at h; exact h
  have hVinv_gl1 : Δ ⊢[PRAAx] isGL p1 N1 (frameInverse p1 N1 N1 V1) := by
    have h := lift hVinv_gl; simp only [subst_isGL, subst_frameInverse] at h; exact h
  have hVinv_stab1 : Δ ⊢[PRAAx] preservesFlag F p1 N1 r1 (frameInverse p1 N1 N1 V1) zF1 ⋏
      preservesFlag G p1 N1 s1 (frameInverse p1 N1 N1 V1) zG1 := by
    have h := lift hVinv_stab
    simp only [Fm.subst_and, subst_preservesFlag, subst_frameInverse] at h; exact h
  have hA_spec := (twoFlagJointStabInd_eq_one_iff hp1 hF1 hG1 hA).mp hA1
  have hr1 := twoFlag_jointStab_mul hp1 hF1 hG1 hs1' hA_spec.andE₁ hA_spec.andE₂ hV_gl1 hV_stab1
  have hr2 := twoFlag_jointStab_mul hp1 hF1 hG1 hs1' hA_spec.andE₁ hA_spec.andE₂ hVinv_gl1 hVinv_stab1
  have hr1' := (congrArg (fun t => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) (mul p1 N1 N1 N1 A V1) t ≐ one) hd.symm).mp hr1
  have hr2' := (congrArg (fun t => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) (mul p1 N1 N1 N1 A (frameInverse p1 N1 N1 V1)) t ≐ one) hd.symm).mp hr2
  exact .andI hr1' hr2'

/-! ## Section 2 — Concrete two-flag split-row geometry, invariance & strict-block cancellation -/

/-- Prefix dimension sum `a = Σ_{t < i*s} w(t)` strictly before row `i` of an `r × s` grid. -/
def rowSplitPre (A : PTm 2) (i s zA : PTm n) : PTm n :=
  compSum (lexCellWidth A) (i * s) (pairT s zA)

/-- Left-segment width `m = Σ_{t < c} w(i*s + t)` inside row `i`. -/
def rowSplitLeft (A : PTm 2) (i c s zA : PTm n) : PTm n :=
  ap2 (sumF (offB (lexCellWidth A))) c (pairT (i * s) (pairT s zA))

/-- Right-segment width `t = Σ_{t' < s - c} w(i*s + c + t')` inside row `i`. -/
def rowSplitRight (A : PTm 2) (i c s zA : PTm n) : PTm n :=
  ap2 (sumF (offB (lexCellWidth A))) (monus s c) (pairT (i * s + c) (pairT s zA))

/-- Suffix dimension sum `b = Σ_{u < r*s - (i+1)*s} w((i+1)*s + u)` strictly after row `i`. -/
def rowSplitPost (A : PTm 2) (r i s zA : PTm n) : PTm n :=
  ap2 (sumF (offB (lexCellWidth A))) (monus (r * s) (succ i * s)) (pairT (succ i * s) (pairT s zA))

private theorem subst_rowSplitPre {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i s zA : PTm k) :
    Syn.subst σ (rowSplitPre A i s zA) = rowSplitPre A (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp [rowSplitPre, subst_compSum_local, PTm.subst_mul, subst_pairT]

private theorem subst_rowSplitLeft {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i c s zA : PTm k) :
    Syn.subst σ (rowSplitLeft A i c s zA) =
      rowSplitLeft A (Syn.subst σ i) (Syn.subst σ c) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp [rowSplitLeft, subst_ap2, PTm.subst_mul, subst_pairT]

private theorem subst_rowSplitRight {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (i c s zA : PTm k) :
    Syn.subst σ (rowSplitRight A i c s zA) =
      rowSplitRight A (Syn.subst σ i) (Syn.subst σ c) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp [rowSplitRight, subst_ap2, PTm.subst_monus, PTm.subst_mul, PTm.subst_add, subst_pairT]

private theorem subst_rowSplitPost {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (rr i s zA : PTm k) :
    Syn.subst σ (rowSplitPost A rr i s zA) =
      rowSplitPost A (Syn.subst σ rr) (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ zA) := by
  simp [rowSplitPost, subst_ap2, PTm.subst_monus, PTm.subst_mul, PTm.subst_succ, subst_pairT]

/-- 5. Exact decomposition of `compSum (lexCellWidth A)` along a split of row `i` at column `c`. -/
theorem twoFlag_row_split_sum_eq (A : PTm 2) {r i c s zA : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s) :
    let w := lexCellWidth A
    let x := pairT s zA
    let a := rowSplitPre A i s zA
    let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA
    let b := rowSplitPost A r i s zA
    Γ ⊢[PRAAx]
      compSum w (i * s + c) x ≐ a + m ⋏
      compSum w (succ i * s) x ≐ a + (m + t) ⋏
      compSum w (r * s) x ≐ a + (m + t + b) := by
  intro w x a m t b
  have h1 : Γ ⊢[PRAAx] compSum w (i * s + c) x ≐ a + m :=
    sum_split_of_eq w (x := x) (.eqRefl (i * s + c))
  have hrow : Γ ⊢[PRAAx] succ i * s ≐ (i * s + c) + monus s c :=
    (succ_mul i s).eqTrans ((congrAdd (.eqRefl (i * s)) (eq_add_of_le hc)).eqTrans (add_assoc _ _ _).eqSymm)
  have h2 : Γ ⊢[PRAAx] compSum w (succ i * s) x ≐ a + (m + t) :=
    (sum_split_of_eq w (x := x) hrow).eqTrans ((congrAdd h1 (.eqRefl t)).eqTrans (add_assoc a m t))
  have hle_rs : Γ ⊢[PRAAx] le (succ i * s) (r * s) := mul_le_mul_right s hi
  have h3 : Γ ⊢[PRAAx] compSum w (r * s) x ≐ a + (m + t + b) :=
    (sum_split_of_eq w (x := x) (eq_add_of_le hle_rs)).eqTrans
      ((congrAdd h2 (.eqRefl b)).eqTrans (add_assoc a (m + t) b))
  exact .andI h1 (.andI h2 h3)

/-- 6. Grid coordinates `(quo k s, rem k s)` of `k = blockOf w (r*s) x pos` across the four
intervals of a row split at `(i, c)`. -/
theorem twoFlag_row_split_blockOf_bounds (A : PTm 2) {r i c s zA N pos : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hpos : Γ ⊢[PRAAx] lt pos N) :
    let w := lexCellWidth A
    let x := pairT s zA
    let a := rowSplitPre A i s zA
    let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA
    let k := blockOf w (r * s) x pos
    Γ ⊢[PRAAx]
      (lt pos a ⟶ lt (quo k s) i) ⋏
      (le a pos ⋏ lt pos (a + m) ⟶ quo k s ≐ i ⋏ lt (rem k s) c) ⋏
      (le (a + m) pos ⋏ lt pos (a + m + t) ⟶ quo k s ≐ i ⋏ le c (rem k s)) ⋏
      (le (a + m + t) pos ⟶ lt i (quo k s)) := by
  intro w x a m t k
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hpos_s : Γ ⊢[PRAAx] lt pos (compSum w (r * s) x) := lt_congr (.eqRefl pos) hsumN.eqSymm hpos
  have hb := blockOf_lt w hpos_s
  have hlo : Γ ⊢[PRAAx] le (compSum w k x) pos := hb.andE₂.andE₁
  have hhi : Γ ⊢[PRAAx] lt pos (compSum w (succ k) x) := hb.andE₂.andE₂
  have hs_pos := pos_of_le_one hs1
  have hdk : Γ ⊢[PRAAx] k ≐ quo k s * s + rem k s := pair_eta hs_pos k
  have hrk : Γ ⊢[PRAAx] lt (rem k s) s := rem_lt_of_one_le hs1
  have hk_row_lt : ∀ {Δ : List (Fm PTm n)} {j : PTm n},
      (Δ ⊢[PRAAx] le (compSum w k x) pos) →
      (Δ ⊢[PRAAx] lt pos (compSum w (succ k) x)) →
      (Δ ⊢[PRAAx] k ≐ quo k s * s + rem k s) →
      (Δ ⊢[PRAAx] lt (rem k s) s) →
      (Δ ⊢[PRAAx] le (compSum w (j * s) x) pos) →
      (Δ ⊢[PRAAx] lt pos (compSum w (succ j * s) x)) →
      (Δ ⊢[PRAAx] lt (quo k s) (succ j)) ∧ (Δ ⊢[PRAAx] le j (quo k s)) := by
    intro Δ j hloΔ hhiΔ hdkΔ hrkΔ hlo_j hhi_j
    have hk_ge : Δ ⊢[PRAAx] le (j * s) k := by
      refine .orE (lt_or_le k (j * s)) ?_ Prf.hyp0
      have hsucc : lt k (j * s) :: Δ ⊢[PRAAx] le (succ k) (j * s) := Prf.hyp0
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_of_lt_of_le hhiΔ.wk (compSum_mono_local w hsucc)) hlo_j.wk))
    have hk_lt : Δ ⊢[PRAAx] lt k (succ j * s) := by
      refine .orE (lt_or_le k (succ j * s)) Prf.hyp0 ?_
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hhi_j.wk (le_trans (compSum_mono_local w Prf.hyp0) hloΔ.wk)))
    have hq_ge : Δ ⊢[PRAAx] le j (quo k s) := by
      refine .orE (lt_or_le (quo k s) j) ?_ Prf.hyp0
      have hle_q : lt (quo k s) j :: Δ ⊢[PRAAx] le (succ (quo k s)) j := Prf.hyp0
      have hlt_js : lt (quo k s) j :: Δ ⊢[PRAAx] lt k (j * s) :=
        lt_of_lt_of_le (lt_congr hdkΔ.wk.eqSymm (succ_mul (quo k s) s).eqSymm
          (LeanProofs.IPRA.Order.add_lt_add_left (quo k s * s) hrkΔ.wk)) (mul_le_mul_right s hle_q)
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt_js hk_ge.wk))
    have hq_lt : Δ ⊢[PRAAx] lt (quo k s) (succ j) := by
      refine .orE (lt_or_le (quo k s) (succ j)) Prf.hyp0 ?_
      have hge_k : le (succ j) (quo k s) :: Δ ⊢[PRAAx] le (succ j * s) k :=
        le_trans (mul_le_mul_right s Prf.hyp0) (le_congr (.eqRefl _) hdkΔ.wk.eqSymm (le_add_right _ _))
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hk_lt.wk hge_k))
    exact ⟨hq_lt, hq_ge⟩
  have h1 : Γ ⊢[PRAAx] lt pos a ⟶ lt (quo k s) i := by
    refine .impI ?_
    have hlt_a : lt pos a :: Γ ⊢[PRAAx] lt pos (compSum w (i * s) x) := Prf.hyp0
    refine .orE (lt_or_le (quo k s) i) Prf.hyp0 ?_
    have hge_i : le i (quo k s) :: lt pos a :: Γ ⊢[PRAAx] le i (quo k s) := Prf.hyp0
    have hge_k : le i (quo k s) :: lt pos a :: Γ ⊢[PRAAx] le (i * s) k :=
      le_trans (mul_le_mul_right s hge_i) (le_congr (.eqRefl _) hdk.wk.wk.eqSymm (le_add_right _ _))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt_a.wk (le_trans (compSum_mono_local w hge_k) hlo.wk.wk)))
  have h2 : Γ ⊢[PRAAx] le a pos ⋏ lt pos (a + m) ⟶ quo k s ≐ i ⋏ lt (rem k s) c := by
    refine .impI ?_
    let Δ := (le a pos ⋏ lt pos (a + m)) :: Γ
    have hlo_p : Δ ⊢[PRAAx] le (compSum w (i * s) x) pos := Prf.hyp0.andE₁
    have hhi_c : Δ ⊢[PRAAx] lt pos (compSum w (i * s + c) x) :=
      lt_congr (.eqRefl pos) hsp.andE₁.wk.eqSymm Prf.hyp0.andE₂
    have hhi_s : Δ ⊢[PRAAx] lt pos (compSum w (succ i * s) x) :=
      lt_of_lt_of_le hhi_c (compSum_mono_local w (le_congr (.eqRefl _) (succ_mul i s).eqSymm (add_le_add_left (i * s) hc.wk)))
    have hq_eq : Δ ⊢[PRAAx] quo k s ≐ i := by
      have ⟨hql, hqg⟩ := hk_row_lt hlo.wk hhi.wk hdk.wk hrk.wk hlo_p hhi_s
      exact le_antisymm (Common.le_of_lt_succ hql) hqg
    have hk_lt_c : Δ ⊢[PRAAx] lt k (i * s + c) := by
      refine .orE (lt_or_le k (i * s + c)) Prf.hyp0 ?_
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hhi_c.wk (le_trans (compSum_mono_local w Prf.hyp0) hlo.wk.wk)))
    have hr_lt : Δ ⊢[PRAAx] lt (rem k s) c :=
      Order.lt_of_add_lt_add_left (lt_congr (hdk.wk.eqTrans (congrAdd (congrMul hq_eq (.eqRefl s)) (.eqRefl _))) (.eqRefl _) hk_lt_c)
    exact .andI hq_eq hr_lt
  have h3 : Γ ⊢[PRAAx] le (a + m) pos ⋏ lt pos (a + m + t) ⟶ quo k s ≐ i ⋏ le c (rem k s) := by
    refine .impI ?_
    let Δ := (le (a + m) pos ⋏ lt pos (a + m + t)) :: Γ
    have hlo_c : Δ ⊢[PRAAx] le (compSum w (i * s + c) x) pos :=
      le_congr hsp.andE₁.wk.eqSymm (.eqRefl pos) Prf.hyp0.andE₁
    have hlo_s : Δ ⊢[PRAAx] le (compSum w (i * s) x) pos :=
      le_trans (compSum_mono_local w (le_add_right (i * s) c)) hlo_c
    have hhi_s : Δ ⊢[PRAAx] lt pos (compSum w (succ i * s) x) :=
      lt_congr (.eqRefl pos) ((add_assoc a m t).eqTrans hsp.andE₂.andE₁.eqSymm).wk Prf.hyp0.andE₂
    have hq_eq : Δ ⊢[PRAAx] quo k s ≐ i := by
      have ⟨hql, hqg⟩ := hk_row_lt hlo.wk hhi.wk hdk.wk hrk.wk hlo_s hhi_s
      exact le_antisymm (Common.le_of_lt_succ hql) hqg
    have hk_ge_c : Δ ⊢[PRAAx] le (i * s + c) k := by
      refine .orE (lt_or_le k (i * s + c)) ?_ Prf.hyp0
      have hsucc : lt k (i * s + c) :: Δ ⊢[PRAAx] le (succ k) (i * s + c) := Prf.hyp0
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_of_lt_of_le hhi.wk.wk (compSum_mono_local w hsucc)) hlo_c.wk))
    have hr_ge : Δ ⊢[PRAAx] le c (rem k s) := by
      refine .orE (lt_or_le (rem k s) c) ?_ Prf.hyp0
      have hdk_eq : lt (rem k s) c :: Δ ⊢[PRAAx] i * s + rem k s ≐ k :=
        (congrAdd (congrMul hq_eq.wk.eqSymm (.eqRefl s)) (.eqRefl (rem k s))).eqTrans hdk.wk.wk.eqSymm
      have hlt_k : lt (rem k s) c :: Δ ⊢[PRAAx] lt k (i * s + c) :=
        lt_congr hdk_eq (.eqRefl (i * s + c)) (LeanProofs.IPRA.Order.add_lt_add_left (i * s) Prf.hyp0)
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt_k hk_ge_c.wk))
    exact .andI hq_eq hr_ge
  have h4 : Γ ⊢[PRAAx] le (a + m + t) pos ⟶ lt i (quo k s) := by
    refine .impI ?_
    let Δ := le (a + m + t) pos :: Γ
    have hlo_s : Δ ⊢[PRAAx] le (compSum w (succ i * s) x) pos :=
      le_congr ((add_assoc a m t).eqTrans hsp.andE₂.andE₁.eqSymm).wk (.eqRefl pos) Prf.hyp0
    have hk_ge : Δ ⊢[PRAAx] le (succ i * s) k := by
      refine .orE (lt_or_le k (succ i * s)) ?_ Prf.hyp0
      have hsucc : lt k (succ i * s) :: Δ ⊢[PRAAx] le (succ k) (succ i * s) := Prf.hyp0
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_of_lt_of_le hhi.wk.wk (compSum_mono_local w hsucc)) hlo_s.wk))
    refine .orE (lt_or_le i (quo k s)) Prf.hyp0 ?_
    have hlt_k : le (quo k s) i :: Δ ⊢[PRAAx] lt k (succ i * s) :=
      lt_of_lt_of_le (lt_congr hdk.wk.wk.eqSymm (succ_mul (quo k s) s).eqSymm
        (LeanProofs.IPRA.Order.add_lt_add_left (quo k s * s) hrk.wk.wk)) (mul_le_mul_right s (succ_le_succ Prf.hyp0))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt_k hk_ge.wk))
  exact .andI h1 (.andI h2 (.andI h3 h4))

/-- 7. Every embedded `midUnipotent` shear on a split row `(i, c)` belongs to both `GL_N(𝔽_p)`
and the masked block-upper-triangular stabilizer `maskedBlockUpperInd w lexDomMask`. -/
theorem twoFlag_row_split_midUnipotent_mem (A : PTm 2) {p N r i c s zA Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s)
    (hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hY : Γ ⊢[PRAAx] lt Y (size p (rowSplitLeft A i c s zA) (rowSplitRight A i c s zA))) :
    let w := lexCellWidth A
    let x := pairT s zA
    let a := rowSplitPre A i s zA
    let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA
    let b := rowSplitPost A r i s zA
    let U := midUnipotent p N a m t b Y
    Γ ⊢[PRAAx] isGL p N U ⋏
      inst2 (maskedBlockUpperInd w lexDomMask) U (mbuData p (r * s) x s) ≐ one := by
  intro w x a m t b U
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  have hgl := midUnipotent_isGL_of_two_le hp hn hY
  have hmb : Γ ⊢[PRAAx] isMaskedBlockUpper w lexDomMask p (r * s) x s U := by
    refine midUnipotent_isMaskedBlockUpper w lexDomMask hp hsumN hn hY ?_
    ipra_enter [hr, hc', hrect] with [hi, hc, hs1, hsumN]
      using [subst_lt, subst_le, subst_size, subst_blockOf, subst_inst2, subst_pairT,
             subst_compSum_local, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight,
             PTm.subst_add, PTm.subst_mul]
    let r1 := Syn.shift (Syn.shift r); let i1 := Syn.shift (Syn.shift i)
    let c1 := Syn.shift (Syn.shift c); let s1 := Syn.shift (Syn.shift s)
    let zA1 := Syn.shift (Syn.shift zA); let N1 := Syn.shift (Syn.shift N)
    let u : PTm (n + 2) := var 1; let v : PTm (n + 2) := var 0
    have hbu := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN hr
    have hbv := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN hc'
    dsimp only [a, m, t, x] at hrect hbu hbv hs1 ⊢
    simp only [subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_pairT] at hrect hbu hbv hs1 ⊢
    have hu := hbu.andE₂.andE₁.impE (.andI hrect.andE₁ hrect.andE₂.andE₁)
    have hv := hbv.andE₂.andE₂.andE₁.impE (.andI hrect.andE₂.andE₂.andE₁ hrect.andE₂.andE₂.andE₂)
    let ku := blockOf w (r1 * s1) (pairT s1 zA1) u
    let kv := blockOf w (r1 * s1) (pairT s1 zA1) v
    have hdu := pair_eta (pos_of_le_one hs1) ku
    have hdv := pair_eta (pos_of_le_one hs1) kv
    have hrem_lt : _ ⊢[PRAAx] lt (rem ku s1) (rem kv s1) := lt_of_lt_of_le hu.andE₂ hv.andE₂
    have hlt_k : _ ⊢[PRAAx] lt ku kv :=
      lt_congr (hdu.eqTrans (congrAdd (congrMul hu.andE₁ (.eqRefl s1)) (.eqRefl _))).eqSymm
        (hdv.eqTrans (congrAdd (congrMul hv.andE₁ (.eqRefl s1)) (.eqRefl _))).eqSymm
        (LeanProofs.IPRA.Order.add_lt_add_left (i1 * s1) hrem_lt)
    refine .andI (le_trans (le_succ_self _) hlt_k) (.impI (.impI ?_))
    have hmask := (lexDomMask_at ku kv s1).eqTrans (eqb_of_eq (le_trans (le_succ_self _) hrem_lt))
    exact LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hmask.wk.wk.eqSymm.eqTrans Prf.hyp0)
  exact .andI hgl ((maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s U).mpr hmb)

/-- 8. Every matrix `B` in `maskedBlockUpperInd w lexDomMask` has both vanishing hypotheses
needed by `mul_midUnipotent_diagBlock_mid` and `midUnipotent_coset_primary_cancel`. -/
theorem twoFlag_row_split_low_blocks_zero (A : PTm 2) {p N r i c s zA B : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hB_mbu : Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd (lexCellWidth A) lexDomMask) B
      (mbuData p (r * s) (pairT s zA) s) ≐ one) :
    let a := rowSplitPre A i s zA
    let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA
    Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift (m + t)) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
            (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) ⋏
      Fm.all (lt (var 0) (Syn.shift t) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
            (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
            (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
  intro a m t
  let w := lexCellWidth A
  let x := pairT s zA
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hmb := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s B).mp hB_mbu
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + rowSplitPost A r i s zA) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  refine .andI ?_ ?_
  · ipra_enter [hr', hc'] with [hi, hc, hs1, hsumN, hn, hmb]
      using [subst_lt, subst_le, subst_entry, subst_rowSplitPre, subst_rowSplitLeft,
             subst_rowSplitRight, subst_rowSplitPost, subst_compSum_local,
             subst_isMaskedBlockUpper, subst_pairT, PTm.subst_add, PTm.subst_mul, PTm.subst_zero]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let B2 := Syn.shift (Syn.shift B)
    let r2 := Syn.shift (Syn.shift r); let i2 := Syn.shift (Syn.shift i)
    let c2 := Syn.shift (Syn.shift c); let s2 := Syn.shift (Syn.shift s)
    let zA2 := Syn.shift (Syn.shift zA)
    let a2 := rowSplitPre A i2 s2 zA2; let m2 := rowSplitLeft A i2 c2 s2 zA2; let t2 := rowSplitRight A i2 c2 s2 zA2
    dsimp only [a, m, t, x] at hr' hc' hn hi hc hs1 hsumN hmb ⊢
    simp only [subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_pairT] at hr' hc' hn hi hc hs1 hsumN hmb ⊢
    let u : PTm (n + 2) := a2 + var 1; let v : PTm (n + 2) := var 0
    have huN : _ ⊢[PRAAx] lt u N2 :=
      lt_congr (.eqRefl u) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2
        (lt_of_lt_of_le hr' (le_add_right (m2 + t2) (rowSplitPost A r2 i2 s2 zA2))))
    have hvN : _ ⊢[PRAAx] lt v N2 :=
      lt_congr (.eqRefl v) hn.eqSymm (lt_of_lt_of_le hc' (le_add_right a2 (m2 + t2 + rowSplitPost A r2 i2 s2 zA2)))
    have hbu := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN huN
    have hbv := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN hvN
    have hqv : _ ⊢[PRAAx] lt (quo (blockOf w (r2 * s2) (pairT s2 zA2) v) s2) i2 := hbv.andE₁.impE hc'
    let Δ2 := lt (var 0) a2 :: lt (var 1) (m2 + t2) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hqu : Δ2 ⊢[PRAAx] quo (blockOf w (r2 * s2) (pairT s2 zA2) u) s2 ≐ i2 := by
      refine .orE (lt_or_le u (a2 + m2)) ?_ ?_
      · exact (hbu.wk.andE₂.andE₁.impE (.andI (le_add_right a2 (var 1)) Prf.hyp0)).andE₁
      · exact (hbu.wk.andE₂.andE₂.andE₁.impE (.andI Prf.hyp0
          (lt_congr (.eqRefl u) (add_assoc a2 m2 t2).eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 hr'.wk)))).andE₁
    have hforb := (lexDomMask_forbidden_iff hs1).mp (.orI₁ (lt_congr (.eqRefl _) hqu.eqSymm hqv))
    have hq := all2_lt_at hmb (lt_congr (.eqRefl u) hsumN.eqSymm huN) (lt_congr (.eqRefl v) hsumN.eqSymm hvN)
    dsimp only [Syn.shift] at hq
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
      subst_entry, subst_blockOf, PTm.subst_zero,
      subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
    have hz : _ ⊢[PRAAx] entry p2 (compSum w (r2 * s2) (pairT s2 zA2)) B2 u v ≐ zero := hq.impE hforb
    exact (by ipra_rw [hsumN.eqSymm] using [subst_entry] : _ ⊢[PRAAx] entry p2 N2 B2 u v ≐ _).eqTrans hz
  · ipra_enter [hr', hc'] with [hi, hc, hs1, hsumN, hn, hmb]
      using [subst_lt, subst_le, subst_entry, subst_rowSplitPre, subst_rowSplitLeft,
             subst_rowSplitRight, subst_rowSplitPost, subst_compSum_local,
             subst_isMaskedBlockUpper, subst_pairT, PTm.subst_add, PTm.subst_mul, PTm.subst_zero]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let B2 := Syn.shift (Syn.shift B)
    let r2 := Syn.shift (Syn.shift r); let i2 := Syn.shift (Syn.shift i)
    let c2 := Syn.shift (Syn.shift c); let s2 := Syn.shift (Syn.shift s)
    let zA2 := Syn.shift (Syn.shift zA)
    let a2 := rowSplitPre A i2 s2 zA2; let m2 := rowSplitLeft A i2 c2 s2 zA2
    let t2 := rowSplitRight A i2 c2 s2 zA2; let b2 := rowSplitPost A r2 i2 s2 zA2
    dsimp only [a, m, t, x] at hr' hc' hn hi hc hs1 hsumN hmb ⊢
    simp only [subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_pairT] at hr' hc' hn hi hc hs1 hsumN hmb ⊢
    let u : PTm (n + 2) := a2 + m2 + var 1; let v : PTm (n + 2) := a2 + var 0
    let Δ2 := lt (var 0) m2 :: lt (var 1) t2 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have huN : Δ2 ⊢[PRAAx] lt u N2 := by
      have h1_lt : Δ2 ⊢[PRAAx] lt (a2 + (m2 + var 1)) (a2 + (m2 + (t2 + b2))) :=
        LeanProofs.IPRA.Order.add_lt_add_left a2
          (LeanProofs.IPRA.Order.add_lt_add_left m2 (lt_of_lt_of_le hr' (le_add_right t2 b2)))
      have heq_r : Δ2 ⊢[PRAAx] a2 + (m2 + (t2 + b2)) ≐ N2 :=
        (congrAdd (.eqRefl a2) (add_assoc m2 t2 b2).eqSymm).eqTrans hn.eqSymm
      exact lt_congr (add_assoc a2 m2 (var 1)).eqSymm heq_r h1_lt
    have hvN : _ ⊢[PRAAx] lt v N2 :=
      lt_congr (.eqRefl v) hn.eqSymm
        (LeanProofs.IPRA.Order.add_lt_add_left a2
          (lt_of_lt_of_le hc' (le_trans (le_add_right m2 t2) (le_add_right (m2 + t2) b2))))
    have hbu := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN huN
    have hbv := twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN hvN
    have hrv : _ ⊢[PRAAx] lt (rem (blockOf w (r2 * s2) (pairT s2 zA2) v) s2) c2 :=
      (hbv.andE₂.andE₁.impE (.andI (le_add_right _ _) (LeanProofs.IPRA.Order.add_lt_add_left a2 hc'))).andE₂
    have hru : _ ⊢[PRAAx] le c2 (rem (blockOf w (r2 * s2) (pairT s2 zA2) u) s2) :=
      (hbu.andE₂.andE₂.andE₁.impE (.andI (le_add_right _ _) (LeanProofs.IPRA.Order.add_lt_add_left (a2 + m2) hr'))).andE₂
    have hforb := (lexDomMask_forbidden_iff hs1).mp (.orI₂ (lt_of_lt_of_le hrv hru))
    have hq := all2_lt_at hmb (lt_congr (.eqRefl u) hsumN.eqSymm huN) (lt_congr (.eqRefl v) hsumN.eqSymm hvN)
    dsimp only [Syn.shift] at hq
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
      subst_entry, subst_blockOf, PTm.subst_zero,
      subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
    have hz : _ ⊢[PRAAx] entry p2 (compSum w (r2 * s2) (pairT s2 zA2)) B2 u v ≐ zero := hq.impE hforb
    exact (by ipra_rw [hsumN.eqSymm] using [subst_entry] : _ ⊢[PRAAx] entry p2 N2 B2 u v ≐ _).eqTrans hz

/-- 9. Right multiplication by a row-`i` `midUnipotent` shear leaves every other row diagonal
block `i' ≠ i` strictly unchanged. -/
theorem twoFlag_row_split_other_rows_unchanged (A : PTm 2) {p N r i i' c s zA B Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i r) (hi' : Γ ⊢[PRAAx] lt i' r)
    (hne : Γ ⊢[PRAAx] neg (i' ≐ i)) (hc : Γ ⊢[PRAAx] le c s) (_hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hY : Γ ⊢[PRAAx] lt Y (size p (rowSplitLeft A i c s zA) (rowSplitRight A i c s zA))) :
    let a := rowSplitPre A i s zA; let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA; let b := rowSplitPost A r i s zA
    let a' := rowSplitPre A i' s zA; let w' := rowSplitLeft A i' s s zA
    let b' := rowSplitPost A r i' s zA
    Γ ⊢[PRAAx] diagBlock p N a' w' b' (mul p N N N B (midUnipotent p N a m t b Y)) ≐
      diagBlock p N a' w' b' B := by
  intro a m t b a' w' b'
  have h1 := le_trans Common.one_le_two hp
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hsp' := twoFlag_row_split_sum_eq A (zA := zA) hi' (le_refl s)
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  have hzero_r : Γ ⊢[PRAAx] rowSplitRight A i' s s zA ≐ zero :=
    (congrAp2 (sumF (offB (lexCellWidth A))) (monus_self s) (.eqRefl _)).eqTrans (sum_zero _ _)
  have hn' : Γ ⊢[PRAAx] N ≐ a' + (w' + b') :=
    hsumN.eqSymm.eqTrans (hsp'.andE₂.andE₂.eqTrans
      (congrAdd (.eqRefl a') (congrAdd ((congrAdd (.eqRefl w') hzero_r).eqTrans (add_zero w')) (.eqRefl b'))))
  refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
    (diagBlock_lt p N a' w' b' _ h1) (diagBlock_lt p N a' w' b' B h1) ?_
  unfold agree sameColumn
  ipra_enter [hc', hr'] with [hp, h1, hn, hn', hB, hY, hi, hi', hne, hc, hsumN]
    using [subst_lt, subst_le, subst_size, subst_entry, subst_diagBlock, subst_mul,
           subst_midUnipotent, subst_compSum_local, subst_pairT,
           subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost,
           PTm.subst_add, PTm.subst_mul]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let B2 := Syn.shift (Syn.shift B); let Y2 := Syn.shift (Syn.shift Y)
  let r2 := Syn.shift (Syn.shift r); let i2 := Syn.shift (Syn.shift i); let i2' := Syn.shift (Syn.shift i')
  let c2 := Syn.shift (Syn.shift c); let s2 := Syn.shift (Syn.shift s); let zA2 := Syn.shift (Syn.shift zA)
  let a2 := rowSplitPre A i2 s2 zA2; let m2 := rowSplitLeft A i2 c2 s2 zA2
  let t2 := rowSplitRight A i2 c2 s2 zA2; let b2 := rowSplitPost A r2 i2 s2 zA2
  let a2' := rowSplitPre A i2' s2 zA2; let w2' := rowSplitLeft A i2' s2 s2 zA2
  let b2' := rowSplitPost A r2 i2' s2 zA2
  dsimp only [a, m, t, b, a', w', b'] at h1 hp hB hn hn' hr' hc' hY hi hi' hne hc hsumN ⊢
  simp only [subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost] at h1 hp hB hn hn' hr' hc' hY hi hi' hne hc hsumN ⊢
  let Δ2 := lt (var 0) w2' :: lt (var 1) w2' :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hsp_sh := twoFlag_row_split_sum_eq A (Γ := Δ2) (r := r2) (i := i2) (c := c2) (s := s2) (zA := zA2) hi hc
  have hsp'_sh := twoFlag_row_split_sum_eq A (Γ := Δ2) (r := r2) (i := i2') (c := s2) (s := s2) (zA := zA2) hi' (le_refl s2)
  have hrm : Δ2 ⊢[PRAAx] lt (a2' + var 0) N2 :=
    lt_congr (.eqRefl _) hn'.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2' (lt_of_lt_of_le hr' (le_add_right w2' b2')))
  have hcm : Δ2 ⊢[PRAAx] lt (a2' + var 1) N2 :=
    lt_congr (.eqRefl _) hn'.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2' (lt_of_lt_of_le hc' (le_add_right w2' b2')))
  have hcond : Δ2 ⊢[PRAAx] (lt (a2' + var 1) (a2 + m2) ⋎ le (a2 + m2 + t2) (a2' + var 1)) ⋎
      Fm.all (lt (var 0) (Syn.shift m2) ⟶
        entry (Syn.shift p2) (Syn.shift N2) (Syn.shift B2) (Syn.shift (a2' + var 0)) (Syn.shift a2 + var 0) ≐ zero) := by
    refine .orI₁ (.orE (lt_or_le i2' i2) ?_ ?_)
    · have hle_is : lt i2' i2 :: Δ2 ⊢[PRAAx] le (succ i2' * s2) (i2 * s2) := mul_le_mul_right s2 Prf.hyp0
      have hlt_a : lt i2' i2 :: Δ2 ⊢[PRAAx] lt (a2' + var 1) a2 :=
        lt_of_lt_of_le (lt_congr (.eqRefl _) hsp'_sh.andE₁.wk.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2' hc'.wk))
          (compSum_mono_local (lexCellWidth A) (x := pairT s2 zA2) (le_congr (succ_mul i2' s2) (.eqRefl _) hle_is))
      exact .orI₁ (lt_of_lt_of_le hlt_a (le_add_right a2 m2))
    · have hlt_i : le i2 i2' :: Δ2 ⊢[PRAAx] lt i2 i2' :=
        .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 (.botE _ (hne.wk.wk.impE Prf.hyp0.eqSymm))
      have hle_is : le i2 i2' :: Δ2 ⊢[PRAAx] le (succ i2 * s2) (i2' * s2) := mul_le_mul_right s2 hlt_i
      have hle_a : le i2 i2' :: Δ2 ⊢[PRAAx] le (a2 + m2 + t2) a2' :=
        le_congr (hsp_sh.andE₂.andE₁.wk.eqTrans (add_assoc a2 m2 t2).eqSymm) (.eqRefl a2')
          (compSum_mono_local (lexCellWidth A) (x := pairT s2 zA2) hle_is)
      exact .orI₂ (le_trans hle_a (le_add_right a2' (var 1)))
  exact (diagBlock_at h1 hn' (mul_lt N2 N2 N2 B2 _ h1) hr' hc').eqTrans
    ((mul_midUnipotent_entry_unchanged hp hn hB hY hrm hcm hcond).eqTrans
      (diagBlock_at h1 hn' hB hr' hc').eqSymm)

/-- 10. Right multiplication by a row-`i` `midUnipotent` shear leaves every entry `(row, col)`
whose row and column lie in the same column index of the two-flag grid unchanged. -/
theorem twoFlag_row_split_same_col_entries_unchanged (A : PTm 2) {p N r i c s zA B Y row col : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s)
    (hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hB_mbu : Γ ⊢[PRAAx] inst2 (maskedBlockUpperInd (lexCellWidth A) lexDomMask) B
      (mbuData p (r * s) (pairT s zA) s) ≐ one)
    (hY : Γ ⊢[PRAAx] lt Y (size p (rowSplitLeft A i c s zA) (rowSplitRight A i c s zA)))
    (hrow : Γ ⊢[PRAAx] lt row N) (hcol : Γ ⊢[PRAAx] lt col N)
    (hsame : Γ ⊢[PRAAx] rem (blockOf (lexCellWidth A) (r * s) (pairT s zA) row) s ≐
      rem (blockOf (lexCellWidth A) (r * s) (pairT s zA) col) s) :
    let a := rowSplitPre A i s zA; let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA; let b := rowSplitPost A r i s zA
    Γ ⊢[PRAAx] entry p N (mul p N N N B (midUnipotent p N a m t b Y)) row col ≐
      entry p N B row col := by
  intro a m t b
  let w := lexCellWidth A
  let x := pairT s zA
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  have hmb := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s B).mp hB_mbu
  refine mul_midUnipotent_entry_unchanged hp hn hB hY hrow hcol ?_
  refine .orE (lt_or_le col (a + m)) (.orI₁ (.orI₁ Prf.hyp0)) ?_
  refine .orE (lt_or_le col (a + m + t)) ?_ (.orI₁ (.orI₂ Prf.hyp0))
  refine .orI₂ ?_
  have hcol_ge : _ ⊢[PRAAx] le c (rem (blockOf w (r * s) x col) s) :=
    ((twoFlag_row_split_blockOf_bounds A hi.wk.wk hc.wk.wk hs1.wk.wk hsumN.wk.wk hcol.wk.wk).andE₂.andE₂.andE₁.impE
      (.andI Prf.hyp0.wk Prf.hyp0)).andE₂
  have hrow_ge : _ ⊢[PRAAx] le c (rem (blockOf w (r * s) x row) s) :=
    le_congr (.eqRefl c) hsame.wk.wk.eqSymm hcol_ge
  ipra_enter [hk] with [hi := hi.wk.wk, hc := hc.wk.wk, hs1 := hs1.wk.wk,
      hsumN := hsumN.wk.wk, hn := hn.wk.wk, hmb := hmb.wk.wk, hrow := hrow.wk.wk, hrow_ge]
    using [subst_lt, subst_le, subst_entry, subst_rowSplitPre, subst_rowSplitLeft,
           subst_rowSplitRight, subst_rowSplitPost, subst_compSum_local,
           subst_isMaskedBlockUpper, subst_pairT, subst_blockOf, subst_rem_local,
           PTm.subst_add, PTm.subst_mul, PTm.subst_zero]
  let p1 := Syn.shift p; let N1 := Syn.shift N; let B1 := Syn.shift B
  let r1 := Syn.shift r; let i1 := Syn.shift i; let c1 := Syn.shift c; let s1 := Syn.shift s
  let zA1 := Syn.shift zA; let row1 := Syn.shift row
  let a1 := rowSplitPre A i1 s1 zA1; let m1 := rowSplitLeft A i1 c1 s1 zA1
  let t1 := rowSplitRight A i1 c1 s1 zA1; let b1 := rowSplitPost A r1 i1 s1 zA1
  dsimp only [a, m, t, b, x] at hk hn hi hc hs1 hsumN hmb hrow hrow_ge ⊢
  simp only [subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost, subst_pairT] at hk hn hi hc hs1 hsumN hmb hrow hrow_ge ⊢
  let col1 := a1 + var 0
  have hcol1N : _ ⊢[PRAAx] lt col1 N1 :=
    lt_congr (.eqRefl col1) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a1 (lt_of_lt_of_le hk (le_trans (le_add_right _ _) (le_add_right _ _))))
  have hk_lt : _ ⊢[PRAAx] lt (rem (blockOf w (r1 * s1) (pairT s1 zA1) col1) s1) c1 :=
    ((twoFlag_row_split_blockOf_bounds A hi hc hs1 hsumN hcol1N).andE₂.andE₁.impE
      (.andI (le_add_right _ _) (LeanProofs.IPRA.Order.add_lt_add_left a1 hk))).andE₂
  have hforb := (lexDomMask_forbidden_iff hs1).mp (.orI₂ (lt_of_lt_of_le hk_lt hrow_ge))
  have hq := all2_lt_at hmb (lt_congr (.eqRefl row1) hsumN.eqSymm hrow) (lt_congr (.eqRefl col1) hsumN.eqSymm hcol1N)
  dsimp only [Syn.shift] at hq
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
    subst_entry, subst_blockOf, PTm.subst_zero,
    subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
  exact (by ipra_rw [hsumN.eqSymm] using [subst_entry] : _ ⊢[PRAAx] entry p1 N1 B1 row1 col1 ≐ _).eqTrans (hq.impE hforb)

private def rowSplitUbody : PTm 2 :=
  let h := fstT (var 1); let pN := fstT h; let PL := sndT h
  let ab := sndT (var 1); let am := fstT ab; let tb := sndT ab
  conjugate (fstT pN) (sndT pN) (fstT PL) (sndT PL)
    (midUnipotent (fstT pN) (sndT pN) (fstT am) (sndT am) (fstT tb) (sndT tb) (var 0))

private theorem rowSplitUbody_at {k : ℕ} {Δ : List (Fm PTm k)}
    (p' N' P' L' a' m' t' b' Y' : PTm k) :
    Δ ⊢[PRAAx] inst2 rowSplitUbody Y'
        (pairT (pairT (pairT p' N') (pairT P' L')) (pairT (pairT a' m') (pairT t' b'))) ≐
      conjugate p' N' P' L' (midUnipotent p' N' a' m' t' b' Y') := by
  let z := pairT (pairT (pairT p' N') (pairT P' L')) (pairT (pairT a' m') (pairT t' b'))
  have hh : Δ ⊢[PRAAx] fstT z ≐ pairT (pairT p' N') (pairT P' L') := fst_pair _ _
  have hpN : Δ ⊢[PRAAx] fstT (fstT z) ≐ pairT p' N' := (fst_congr hh).eqTrans (fst_pair _ _)
  have hp' : Δ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p' := (fst_congr hpN).eqTrans (fst_pair _ _)
  have hN' : Δ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N' := (snd_congr hpN).eqTrans (snd_pair _ _)
  have hPL : Δ ⊢[PRAAx] sndT (fstT z) ≐ pairT P' L' := (snd_congr hh).eqTrans (snd_pair _ _)
  have hP' : Δ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ P' := (fst_congr hPL).eqTrans (fst_pair _ _)
  have hL' : Δ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ L' := (snd_congr hPL).eqTrans (snd_pair _ _)
  have hab : Δ ⊢[PRAAx] sndT z ≐ pairT (pairT a' m') (pairT t' b') := snd_pair _ _
  have ham : Δ ⊢[PRAAx] fstT (sndT z) ≐ pairT a' m' := (fst_congr hab).eqTrans (fst_pair _ _)
  have ha' : Δ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ a' := (fst_congr ham).eqTrans (fst_pair _ _)
  have hm' : Δ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ m' := (snd_congr ham).eqTrans (snd_pair _ _)
  have htb : Δ ⊢[PRAAx] sndT (sndT z) ≐ pairT t' b' := (snd_congr hab).eqTrans (snd_pair _ _)
  have ht' : Δ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ t' := (fst_congr htb).eqTrans (fst_pair _ _)
  have hb' : Δ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ b' := (snd_congr htb).eqTrans (snd_pair _ _)
  have hEq : inst2 rowSplitUbody Y' z =
      conjugate (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
        (fstT (sndT (fstT z))) (sndT (sndT (fstT z)))
        (midUnipotent (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
          (fstT (fstT (sndT z))) (sndT (fstT (sndT z)))
          (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) Y') := by
    rw [inst2_unfold]
    simp only [rowSplitUbody, subst_conjugate, subst_midUnipotent, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  ipra_rw [hp', hN', hP', hL', ha', hm', ht', hb'] using [subst_conjugate, subst_midUnipotent]

private theorem twoFlag_row_split_left_diag_isGL (A : PTm 2) {p N r i c s zA B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s)
    (hs1 : Γ ⊢[PRAAx] le one s)
    (hsumN : Γ ⊢[PRAAx] compSum (lexCellWidth A) (r * s) (pairT s zA) ≐ N)
    (hB_gl : Γ ⊢[PRAAx] isGL p N B)
    (hB_mb : Γ ⊢[PRAAx] isMaskedBlockUpper (lexCellWidth A) lexDomMask p (r * s) (pairT s zA) s B) :
    let a := rowSplitPre A i s zA; let m := rowSplitLeft A i c s zA
    let t := rowSplitRight A i c s zA; let b := rowSplitPost A r i s zA
    Γ ⊢[PRAAx] isGL p m (diagBlock p N a m (t + b) B) := by
  intro a m t b
  let w := lexCellWidth A
  let x := pairT s zA
  have hp2 := hp.andE₁
  have h1 := le_trans Common.one_le_two hp2
  have hsp := twoFlag_row_split_sum_eq A (zA := zA) hi hc
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  have hn_m : Γ ⊢[PRAAx] N ≐ a + (m + (t + b)) :=
    hn.eqTrans (congrAdd (.eqRefl a) (add_assoc m t b))
  let Binv := frameInverse p N N B
  have hBinv_gl : Γ ⊢[PRAAx] isGL p N Binv := isGL_inv hp2 hB_gl
  have hB_gl_c : Γ ⊢[PRAAx] isGL p (compSum w (r * s) x) B := by
    ipra_rw [hsumN] using [subst_isGL]
    exact hB_gl
  have hBinv_mb_c := maskedBlockUpper_inv w lexDomMask hp (lexDomMask_isTransitive (r * s) s) hB_gl_c hB_mb
  have hBinv_mb : Γ ⊢[PRAAx] isMaskedBlockUpper w lexDomMask p (r * s) x s Binv := by
    have hfi : Γ ⊢[PRAAx] frameInverse p (compSum w (r * s) x) (compSum w (r * s) x) B ≐ Binv := by
      dsimp only [Binv]; ipra_rw [hsumN] using [subst_frameInverse]
    exact isMaskedBlockUpper_congr_mat w lexDomMask hfi hBinv_mb_c
  have hBinv_mbu1 := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s Binv).mpr hBinv_mb
  have hlow_inv := twoFlag_row_split_low_blocks_zero A hi hc hs1 hsumN hBinv_mbu1
  have hBinv_low_m : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift Binv))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let ψr := lt (var 0) (Syn.shift m)
    let ψc := lt (var 0) (Syn.shift (Syn.shift a))
    let Gctx := ψc :: List.map Fm.shift (ψr :: List.map Fm.shift Γ)
    have hlow_lifted := ((hlow_inv.andE₁.subst (fun k => var k.succ)).wk (ψ := ψr)).subst (fun k => var k.succ)
      |>.wk (ψ := ψc)
    have hr_raw : Gctx ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift m)) := by
      have h := ((Prf.hyp0 (Ax := PRAAx) (Γ := List.map Fm.shift Γ) (φ := ψr)).subst (fun k => var k.succ)).wk (ψ := ψc)
      dsimp only [ψr, Syn.shift] at h ⊢
      simp only [subst_lt, Syn.subst_var] at h ⊢
      exact h
    have hmt : Syn.shift (Syn.shift (m + t)) = Syn.shift (Syn.shift m) + Syn.shift (Syn.shift t) := by
      dsimp only [Syn.shift]; simp only [PTm.subst_add]
    have hr_lt : Gctx ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift (m + t))) :=
      (congrArg (fun u => Gctx ⊢[PRAAx] lt (var 1) u) hmt.symm).mp
        (lt_of_lt_of_le hr_raw (le_add_right _ _))
    have hc_lt : Gctx ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift a)) := Prf.hyp0
    have hq1 := Prf.allE (var 1) hlow_lifted
    dsimp only [Syn.shift] at hq1
    simp only [Fm.subst_imp, Fm.subst_all, subst_lt, Syn.subst_var, up_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hq1
    have hq2 := Prf.allE (var 0) (hq1.impE hr_lt)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, PTm.subst_add, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq2
    exact hq2.impE hc_lt
  have hB_low_tb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (t + b)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N); let B2 := Syn.shift (Syn.shift B)
    let r2 := Syn.shift (Syn.shift r); let i2 := Syn.shift (Syn.shift i)
    let c2 := Syn.shift (Syn.shift c); let s2 := Syn.shift (Syn.shift s); let zA2 := Syn.shift (Syn.shift zA)
    let a2 := rowSplitPre A i2 s2 zA2; let m2 := rowSplitLeft A i2 c2 s2 zA2
    let t2 := rowSplitRight A i2 c2 s2 zA2; let b2 := rowSplitPost A r2 i2 s2 zA2
    have hgoal_ctx :
        lt (var 0) (Syn.shift (Syn.shift m)) ::
          List.map Fm.shift (lt (var 0) (Syn.shift (t + b)) :: List.map Fm.shift Γ) =
        lt (var 0) m2 :: lt (var 1) (t2 + b2) :: List.map Fm.shift (List.map Fm.shift Γ) := by
      simp only [List.map_cons, Fm.shift, subst_lt, PTm.subst_add, Syn.subst_var,
        m2, t2, b2, m, t, b, r2, i2, c2, s2, zA2, Syn.shift,
        subst_rowSplitLeft, subst_rowSplitRight, subst_rowSplitPost]
      rfl
    let C := lt (var 0) m2 :: lt (var 1) (t2 + b2) :: List.map Fm.shift (List.map Fm.shift Γ)
    have hr' : C ⊢[PRAAx] lt (var 1) (t2 + b2) :=
      Prf.wk (ψ := lt (var 0) m2) (Prf.hyp0 (Γ := List.map Fm.shift (List.map Fm.shift Γ)) (φ := lt (var 1) (t2 + b2)))
    have hc' : C ⊢[PRAAx] lt (var 0) m2 := Prf.hyp0
    have liftC : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (C ⊢[PRAAx] (φ.subst (fun k => var k.succ)).subst (fun k => var k.succ)) := fun h => by
      have h1 := ((h.subst (fun k => var k.succ)).subst (fun k => var k.succ)).wk (ψ := lt (var 1) (t2 + b2))
      exact h1.wk (ψ := lt (var 0) m2)
    have hi2 : C ⊢[PRAAx] lt i2 r2 := by
      have h := liftC hi; simp only [subst_lt] at h; exact h
    have hc2 : C ⊢[PRAAx] le c2 s2 := by
      have h := liftC hc; simp only [subst_le] at h; exact h
    have hs12 : C ⊢[PRAAx] le one s2 := by
      have h := liftC hs1; simp only [subst_le, subst_one_local] at h; exact h
    have hsumN2 : C ⊢[PRAAx] compSum w (r2 * s2) (pairT s2 zA2) ≐ N2 := by
      have h := liftC hsumN; simp only [Fm.subst_eq, subst_compSum_local, subst_pairT, PTm.subst_mul] at h; exact h
    have hn2 : C ⊢[PRAAx] N2 ≐ a2 + (m2 + (t2 + b2)) := by
      have h := liftC hn_m
      dsimp only [a, m, t, b] at h
      simp only [Fm.subst_eq, PTm.subst_add, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight,
        subst_rowSplitPost] at h
      exact h
    have hmb2 : C ⊢[PRAAx] isMaskedBlockUpper w lexDomMask p2 (r2 * s2) (pairT s2 zA2) s2 B2 := by
      have h := liftC hB_mb
      simp only [subst_isMaskedBlockUpper, subst_pairT, PTm.subst_mul] at h
      exact h
    let u : PTm (n + 2) := a2 + m2 + var 1
    let v : PTm (n + 2) := a2 + var 0
    have huN : C ⊢[PRAAx] lt u N2 :=
      lt_congr (add_assoc a2 m2 (var 1)).eqSymm hn2.eqSymm
        (LeanProofs.IPRA.Order.add_lt_add_left a2 (LeanProofs.IPRA.Order.add_lt_add_left m2 hr'))
    have hvN : C ⊢[PRAAx] lt v N2 :=
      lt_congr (.eqRefl v) hn2.eqSymm
        (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hc' (le_add_right m2 (t2 + b2))))
    have hbu := twoFlag_row_split_blockOf_bounds A hi2 hc2 hs12 hsumN2 huN
    have hbv := twoFlag_row_split_blockOf_bounds A hi2 hc2 hs12 hsumN2 hvN
    have hv_b := hbv.andE₂.andE₁.impE (.andI (le_add_right a2 (var 0)) (LeanProofs.IPRA.Order.add_lt_add_left a2 hc'))
    have hforb : C ⊢[PRAAx] lt (blockOf w (r2 * s2) (pairT s2 zA2) v) (blockOf w (r2 * s2) (pairT s2 zA2) u) ⋎
        (lt (blockOf w (r2 * s2) (pairT s2 zA2) u) (blockOf w (r2 * s2) (pairT s2 zA2) v) ⋏
          inst2 lexDomMask (pairT (blockOf w (r2 * s2) (pairT s2 zA2) u) (blockOf w (r2 * s2) (pairT s2 zA2) v)) s2 ≐ zero) := by
      refine .orE (lt_or_le (var 1) t2) ?_ ?_
      · have hru := (hbu.wk.andE₂.andE₂.andE₁.impE
          (.andI (le_add_right (a2 + m2) (var 1)) (LeanProofs.IPRA.Order.add_lt_add_left (a2 + m2) Prf.hyp0))).andE₂
        exact (lexDomMask_forbidden_iff hs12.wk).mp (.orI₂ (lt_of_lt_of_le hv_b.wk.andE₂ hru))
      · have hqu := hbu.wk.andE₂.andE₂.andE₂.impE (LeanProofs.IPRA.add_le_add_left (a2 + m2) Prf.hyp0)
        exact (lexDomMask_forbidden_iff hs12.wk).mp (.orI₁ (lt_congr hv_b.wk.andE₁.eqSymm (.eqRefl _) hqu))
    have hq := all2_lt_at hmb2 (lt_congr (.eqRefl u) hsumN2.eqSymm huN) (lt_congr (.eqRefl v) hsumN2.eqSymm hvN)
    dsimp only [Syn.shift] at hq
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
      subst_entry, subst_blockOf, PTm.subst_zero,
      subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
    have hz : C ⊢[PRAAx] entry p2 (compSum w (r2 * s2) (pairT s2 zA2)) B2 u v ≐ zero := hq.impE hforb
    have hres : C ⊢[PRAAx] entry p2 N2 B2 u v ≐ zero :=
      (by ipra_rw [hsumN2.eqSymm] using [subst_entry] : C ⊢[PRAAx] entry p2 N2 B2 u v ≐ _).eqTrans hz
    have h_a_eq : Syn.shift (Syn.shift a) = a2 := by dsimp only [a, a2, i2, s2, zA2, Syn.shift]; simp only [subst_rowSplitPre]
    have h_m_eq : Syn.shift (Syn.shift m) = m2 := by dsimp only [m, m2, i2, c2, s2, zA2, Syn.shift]; simp only [subst_rowSplitLeft]
    let φres := entry p2 N2 B2 (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
      (Syn.shift (Syn.shift a) + var 0) ≐ zero
    have hres' : C ⊢[PRAAx] φres := by
      dsimp only [φres]; rw [h_a_eq, h_m_eq]; exact hres
    exact (congrArg (fun ctx => ctx ⊢[PRAAx] φres) hgoal_ctx.symm).mp hres'
  have hmul_d := diagBlock_mul_of_blockUpper h1 hn_m hBinv_gl.andE₁ hB_gl.andE₁ hBinv_low_m hB_low_tb
  have hprod : Γ ⊢[PRAAx] mul p N N N Binv B ≐ unit p N :=
    (frameInverse_spec hB_gl.andE₂).andE₂
  have hu := diagBlock_unit hp2 hn_m
  have hdu : Γ ⊢[PRAAx] diagBlock p N a m (t + b) (mul p N N N Binv B) ≐
      diagBlock p N a m (t + b) (unit p N) := by
    ipra_rw [hprod] using [subst_diagBlock]
  exact isGL_of_left_inv (diagBlock_lt p N a m (t + b) B h1) (diagBlock_lt p N a m (t + b) Binv h1)
    (hmul_d.eqSymm.eqTrans (hdu.eqTrans hu))

private theorem twoFlag_split_row_coset_zero {F G : PTm 2} (f K : ZB)
    {p N r s zF zG d H i c zf zK A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hv : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hm : Γ ⊢[PRAAx] le one (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))
    (ht : Γ ⊢[PRAAx] le one (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))
    (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hA1 : Γ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one)
    (hf_A :
      let A_tbl := cellDimBody (twoFlagDimTable F G); let zA := twoFlagData p N zF zG
      let a := rowSplitPre A_tbl i s zA; let m := rowSplitLeft A_tbl i c s zA
      let t := rowSplitRight A_tbl i c s zA; let b := rowSplitPost A_tbl r i s zA
      let P := twoFlagBasis F G p N r s zF zG; let L := twoFlagBasisInv F G p N r s zF zG
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p m t)) ⟶
        ZT.eq (f.val (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (Syn.shift A)
            (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
              (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
                (Syn.shift t) (Syn.shift b) (var 0)))) (Syn.shift zf))
          (K.val (Syn.shift A) (Syn.shift zK) *
            primaryValue (Syn.shift p) (Syn.shift (m + t)) (Syn.shift d) (Syn.shift H)
              (diagBlock (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift (m + t)) (Syn.shift b)
                (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P)
                  (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (Syn.shift A)
                    (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
                      (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
                        (Syn.shift t) (Syn.shift b) (var 0))))))))) :
    let A_tbl := cellDimBody (twoFlagDimTable F G); let zA := twoFlagData p N zF zG
    let a := rowSplitPre A_tbl i s zA; let m := rowSplitLeft A_tbl i c s zA
    let t := rowSplitRight A_tbl i c s zA; let b := rowSplitPost A_tbl r i s zA
    let P := twoFlagBasis F G p N r s zF zG; let L := twoFlagBasisInv F G p N r s zF zG
    let zU := pairT (pairT (pairT p N) (pairT P L)) (pairT (pairT a m) (pairT t b))
    Γ ⊢[PRAAx] ZT.eq ((cosetEvalZB rowSplitUbody f).sum (size p m t)
      (pairT (pairT (pairT p N) (pairT A zU)) zf)) (ZT.ofNat zero) := by
  intro A_tbl zA a m t b P L zU
  let w := lexCellWidth A_tbl
  let x := pairT s zA
  have hp2 := hp.andE₁
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hsumN : Γ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hsp := twoFlag_row_split_sum_eq A_tbl (zA := zA) hi hc
  have hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b) := hsumN.eqSymm.eqTrans hsp.andE₂.andE₂
  have hA_spec := (twoFlagJointStabInd_eq_one_iff hp hF hG hA).mp hA1
  have hB_mb := (twoFlag_mbu_iff_preserves hp hF hG hs1 hA).mpr hA_spec.andE₂
  have hB_mbu1 := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s (conjugate p N L P A)).mpr hB_mb
  have hlow := twoFlag_row_split_low_blocks_zero A_tbl hi hc hs1 hsumN hB_mbu1
  have hB_gl := (isGL_conjugate_iff hp2 hbc hA).mpr hA_spec.andE₁
  have hD_gl := twoFlag_row_split_left_diag_isGL A_tbl hp hi hc hs1 hsumN hB_gl hB_mb
  refine midUnipotent_coset_primary_cancel (cosetEvalZB rowSplitUbody f) (K.val A zK)
    hv hbc hn hm ht hA hlow.andE₁ hlow.andE₂ hD_gl ?_
  refine .allI (.impI ?_)
  let Y : PTm (n + 1) := var 0
  let Δ := lt Y (Syn.shift (size p m t)) :: List.map Fm.shift Γ
  have hY : Δ ⊢[PRAAx] lt Y (Syn.shift (size p m t)) := Prf.hyp0
  have hq0 := Prf.allE Y (hf_A.subst (fun k => var k.succ))
  dsimp only [Syn.shift] at hq0
  simp only [Fm.subst_imp, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
    subst_lt, subst_size, subst_mul, subst_conjugate, subst_midUnipotent, subst_diagBlock,
    subst_primaryValue, PTm.subst_add, Syn.subst_var, up_zero,
    Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq0
  have hq := hq0.wk (ψ := lt Y (Syn.shift (size p m t)))
  have hY' : Δ ⊢[PRAAx] lt Y (size (Syn.shift p) (Syn.shift m) (Syn.shift t)) :=
    (congrArg (fun u => Δ ⊢[PRAAx] lt Y u) (subst_size _ p m t)).mp hY
  dsimp only [m, t, zA, A_tbl] at hY'
  have hfac := hq.impE hY'
  have hce := cosetEvalZB_val (Γ := Δ) rowSplitUbody f
    (Syn.shift p) (Syn.shift N) (Syn.shift A) (Syn.shift zU) (Syn.shift zf) Y
  have hzU_eq : Syn.shift zU =
      pairT (pairT (pairT (Syn.shift p) (Syn.shift N)) (pairT (Syn.shift P) (Syn.shift L)))
        (pairT (pairT (Syn.shift a) (Syn.shift m)) (pairT (Syn.shift t) (Syn.shift b))) := by
    dsimp only [Syn.shift, zU]; simp only [subst_pairT]
  have heqU := rowSplitUbody_at (Δ := Δ) (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
    (Syn.shift a) (Syn.shift m) (Syn.shift t) (Syn.shift b) Y
  rw [← hzU_eq] at heqU
  have hmat_eq : Δ ⊢[PRAAx] mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N)
      (Syn.shift A) (inst2 rowSplitUbody Y (Syn.shift zU)) ≐
      mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N)
        (Syn.shift A) (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
          (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
            (Syn.shift t) (Syn.shift b) Y)) :=
    mul_eq _ _ _ _ (.eqRefl _) heqU
  have hpos_f := congrInst2 f.pos hmat_eq (.eqRefl (Syn.shift zf))
  have hneg_f := congrInst2 f.neg hmat_eq (.eqRefl (Syn.shift zf))
  have hpair_eq : Syn.shift (pairT (pairT (pairT p N) (pairT A zU)) zf) =
      pairT (pairT (pairT (Syn.shift p) (Syn.shift N)) (pairT (Syn.shift A) (Syn.shift zU))) (Syn.shift zf) := by
    dsimp only [Syn.shift]; simp only [subst_pairT]
  have h_f_eq : Δ ⊢[PRAAx] ZT.eq
      (f.val (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N)
        (Syn.shift A) (inst2 rowSplitUbody Y (Syn.shift zU))) (Syn.shift zf))
      (f.val (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N)
        (Syn.shift A) (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
          (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
            (Syn.shift t) (Syn.shift b) Y))) (Syn.shift zf)) := by
    apply ZT.derive
    change Groth.ι (Q.mk Δ (inst2 f.pos _ _)) - Groth.ι (Q.mk Δ (inst2 f.neg _ _)) =
      Groth.ι (Q.mk Δ (inst2 f.pos _ _)) - Groth.ι (Q.mk Δ (inst2 f.neg _ _))
    rw [natEq hpos_f, natEq hneg_f]
  apply ZT.derive
  dsimp only [Δ, Y] at hce h_f_eq ⊢
  rw [hpair_eq, ZT.toZ_eq hce, ZT.toZ_eq h_f_eq]
  have hfac' := ZT.toZ_eq hfac
  dsimp only [Δ, Y, P, L, a, m, t, b, zA, A_tbl, Syn.shift] at hfac' ⊢
  simp only [ZB.subst_val, PTm.subst_add] at hfac' ⊢
  exact hfac'

/-- 11. Concrete split-row strict-block cancellation over the two-flag joint stabilizer
`twoFlagJointStabInd F G`. -/
theorem twoFlag_split_row_stabilizer_cancel {F G : PTm 2} (f K : ZB)
    {p N r s zF zG d H i c zf zK : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hv : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i r) (hc : Γ ⊢[PRAAx] le c s) (hs1 : Γ ⊢[PRAAx] le one s)
    (hm : Γ ⊢[PRAAx] le one (rowSplitLeft (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))
    (ht : Γ ⊢[PRAAx] le one (rowSplitRight (cellDimBody (twoFlagDimTable F G)) i c s (twoFlagData p N zF zG)))
    (hf_fac :
      let A_tbl := cellDimBody (twoFlagDimTable F G); let zA := twoFlagData p N zF zG
      let a := rowSplitPre A_tbl i s zA; let m := rowSplitLeft A_tbl i c s zA
      let t := rowSplitRight A_tbl i c s zA; let b := rowSplitPost A_tbl r i s zA
      let P := twoFlagBasis F G p N r s zF zG; let L := twoFlagBasisInv F G p N r s zF zG
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p m t))) ⟶
          ZT.eq (f.val (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 1)
              (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift L))
                (midUnipotent (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                  (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift m))
                  (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0))))
            (Syn.shift (Syn.shift zf)))
            (K.val (var 1) (Syn.shift (Syn.shift zK)) *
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
                          (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0)))))))))) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB (twoFlagJointStabInd F G) f).sum (size p N N)
      (pairT (twoFlagJointStabData p N r s zF zG) zf)) (ZT.ofNat zero) := by
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let zA := twoFlagData p N zF zG
  let w := lexCellWidth A_tbl
  let x := pairT s zA
  let a := rowSplitPre A_tbl i s zA
  let m := rowSplitLeft A_tbl i c s zA
  let t := rowSplitRight A_tbl i c s zA
  let b := rowSplitPost A_tbl r i s zA
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  let hp2 := hp.andE₁
  let h1 := le_trans Common.one_le_two hp2
  let hsumN : Γ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  let zU := pairT (pairT (pairT p N) (pairT P L)) (pairT (pairT a m) (pairT t b))
  refine subgroup_signed_sum_zero_of_coset_zero (twoFlagJointStabInd F G) rowSplitUbody f
    (M := size p m t) (zU := zU) hp2 (size_ge_one h1) ?_ ?_ ?_ ?_ ?_
  · refine .allI (.impI ?_)
    have hd : Syn.shift (twoFlagJointStabData p N r s zF zG) =
        twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) :=
      subst_twoFlagJointStabData _ p N r s zF zG
    rw [hd]
    exact twoFlagJointStabInd_cases F G _ _ _ _ _ _ (var 0)
  · refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (size p m t)) :: List.map Fm.shift Γ
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ.subst (fun k => var k.succ)) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt (var 0) (Syn.shift (size p m t)))
    have hp1 : Δ ⊢[PRAAx] prime (Syn.shift p) := by
      have h := lift1 hp; simp only [subst_prime_local] at h; exact h
    have hp21 : Δ ⊢[PRAAx] le two (Syn.shift p) := hp1.andE₁
    have hF1 : Δ ⊢[PRAAx] isFlag F (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift zF) := by
      have h := lift1 hF; simp only [subst_isFlag] at h; exact h
    have hG1 : Δ ⊢[PRAAx] isFlag G (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift zG) := by
      have h := lift1 hG; simp only [subst_isFlag] at h; exact h
    have hi1 : Δ ⊢[PRAAx] lt (Syn.shift i) (Syn.shift r) := by
      have h := lift1 hi; simp only [subst_lt] at h; exact h
    have hc1 : Δ ⊢[PRAAx] le (Syn.shift c) (Syn.shift s) := by
      have h := lift1 hc; simp only [subst_le] at h; exact h
    have hs11 : Δ ⊢[PRAAx] le one (Syn.shift s) := by
      have h := lift1 hs1; simp only [subst_le, subst_one_local] at h; exact h
    have hsumN1 : Δ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (Syn.shift r * Syn.shift s)
        (pairT (Syn.shift s) (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG))) ≐
        Syn.shift N := by
      have h := lift1 hsumN
      dsimp only [w, x, zA] at h
      simp only [Fm.subst_eq, subst_compSum_local, subst_pairT, PTm.subst_mul, subst_twoFlagData] at h
      exact h
    have hY : Δ ⊢[PRAAx] lt (var 0)
        (size (Syn.shift p)
          (rowSplitLeft A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
            (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
          (rowSplitRight A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
            (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))) := by
      have h := Prf.hyp0 (Ax := PRAAx) (Γ := List.map Fm.shift Γ) (φ := lt (var 0) (Syn.shift (size p m t)))
      have hsz : Syn.shift (size p m t) = size (Syn.shift p)
          (rowSplitLeft A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
            (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)))
          (rowSplitRight A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
            (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG))) := by
        dsimp only [Syn.shift, m, t, zA]
        simp only [subst_size, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData]
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt (var 0) u) hsz).mp h
    have hmem := twoFlag_row_split_midUnipotent_mem A_tbl hp21 hi1 hc1 hs11 hsumN1 hY
    have hcl := twoFlag_jointStab_mul_right_closed hp1 hF1 hG1 hs11 hmem.andE₁ hmem.andE₂
    have heq := rowSplitUbody_at (Δ := Δ) (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
      (Syn.shift a) (Syn.shift m) (Syn.shift t) (Syn.shift b) (var 0)
    have hcl_gl : Δ ⊢[PRAAx] isGL (Syn.shift p) (Syn.shift N)
        (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
          (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
            (Syn.shift t) (Syn.shift b) (var 0))) := by
      have hP_eq : twoFlagBasis F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) = Syn.shift P := (subst_twoFlagBasis _ F G p N r s zF zG).symm
      have hL_eq : twoFlagBasisInv F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) = Syn.shift L := (subst_twoFlagBasisInv _ F G p N r s zF zG).symm
      have ha_eq : rowSplitPre A_tbl (Syn.shift i) (Syn.shift s)
          (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)) = Syn.shift a := by
        dsimp only [Syn.shift, a, zA]; simp only [subst_rowSplitPre, subst_twoFlagData]
      have hm_eq : rowSplitLeft A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
          (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)) = Syn.shift m := by
        dsimp only [Syn.shift, m, zA]; simp only [subst_rowSplitLeft, subst_twoFlagData]
      have ht_eq : rowSplitRight A_tbl (Syn.shift i) (Syn.shift c) (Syn.shift s)
          (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)) = Syn.shift t := by
        dsimp only [Syn.shift, t, zA]; simp only [subst_rowSplitRight, subst_twoFlagData]
      have hb_eq : rowSplitPost A_tbl (Syn.shift r) (Syn.shift i) (Syn.shift s)
          (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)) = Syn.shift b := by
        dsimp only [Syn.shift, b, zA]; simp only [subst_rowSplitPost, subst_twoFlagData]
      have h := hcl.andE₁
      rw [hP_eq, hL_eq, ha_eq, hm_eq, ht_eq, hb_eq] at h
      exact h
    have hzU_eq : Syn.shift zU =
        pairT (pairT (pairT (Syn.shift p) (Syn.shift N)) (pairT (Syn.shift P) (Syn.shift L)))
          (pairT (pairT (Syn.shift a) (Syn.shift m)) (pairT (Syn.shift t) (Syn.shift b))) := by
      dsimp only [Syn.shift, zU]; simp only [subst_pairT]
    rw [hzU_eq]
    ipra_rw [heq] using [subst_isGL]
    exact hcl_gl
  · refine .allI (.impI (.allI (.impI (.impI ?_))))
    let Y : PTm (n + 2) := var 1
    let A : PTm (n + 2) := var 0
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let r2 := Syn.shift (Syn.shift r); let s2 := Syn.shift (Syn.shift s)
    let zF2 := Syn.shift (Syn.shift zF); let zG2 := Syn.shift (Syn.shift zG)
    let i2 := Syn.shift (Syn.shift i); let c2 := Syn.shift (Syn.shift c)
    let a2 := Syn.shift (Syn.shift a); let m2 := Syn.shift (Syn.shift m)
    let t2 := Syn.shift (Syn.shift t); let b2 := Syn.shift (Syn.shift b)
    let P2 := Syn.shift (Syn.shift P); let L2 := Syn.shift (Syn.shift L)
    let zU2 := Syn.shift (Syn.shift zU)
    let ψY := lt (var 0) (Syn.shift (size p m t))
    let ψA := lt (var 0) (Syn.shift (Syn.shift (size p N N)))
    let ψA1 := inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG))) ≐ one
    let Δ := ψA1 :: ψA :: List.map Fm.shift (ψY :: List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] (φ.subst (fun k => var k.succ)).subst (fun k => var k.succ)) := fun h =>
      (((h.subst (fun k => var k.succ)).wk (ψ := ψY)).subst (fun k => var k.succ)).wk (ψ := ψA) |>.wk (ψ := ψA1)
    have hp1 : Δ ⊢[PRAAx] prime p2 := by
      have h := lift2 hp; simp only [subst_prime_local] at h; exact h
    have hF1 : Δ ⊢[PRAAx] isFlag F p2 N2 r2 zF2 := by
      have h := lift2 hF; simp only [subst_isFlag] at h; exact h
    have hG1 : Δ ⊢[PRAAx] isFlag G p2 N2 s2 zG2 := by
      have h := lift2 hG; simp only [subst_isFlag] at h; exact h
    have hi1 : Δ ⊢[PRAAx] lt i2 r2 := by
      have h := lift2 hi; simp only [subst_lt] at h; exact h
    have hc1 : Δ ⊢[PRAAx] le c2 s2 := by
      have h := lift2 hc; simp only [subst_le] at h; exact h
    have hs11 : Δ ⊢[PRAAx] le one s2 := by
      have h := lift2 hs1; simp only [subst_le, subst_one_local] at h; exact h
    have hsumN1 : Δ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r2 * s2)
        (pairT s2 (twoFlagData p2 N2 zF2 zG2)) ≐ N2 := by
      have h := lift2 hsumN
      dsimp only [w, x, zA] at h
      simp only [Fm.subst_eq, subst_compSum_local, subst_pairT, PTm.subst_mul, subst_twoFlagData] at h
      exact h
    have hY_raw : Δ ⊢[PRAAx] lt Y (Syn.shift (Syn.shift (size p m t))) := by
      have h := (((Prf.hyp0 (Ax := PRAAx) (Γ := List.map Fm.shift Γ) (φ := ψY)).subst (fun k => var k.succ)).wk (ψ := ψA)).wk (ψ := ψA1)
      dsimp only [ψY, Y, Syn.shift] at h ⊢
      simp only [subst_lt, Syn.subst_var] at h ⊢
      exact h
    have hY : Δ ⊢[PRAAx] lt Y (size p2 (rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))
        (rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))) := by
      have hsz : Syn.shift (Syn.shift (size p m t)) = size p2
          (rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))
          (rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2)) := by
        dsimp only [Syn.shift, p2, m, t, i2, c2, s2, N2, zF2, zG2, zA]
        simp only [subst_size, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData]
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt Y u) hsz).mp hY_raw
    have hA : Δ ⊢[PRAAx] lt A (size p2 N2 N2) := by
      have h : Δ ⊢[PRAAx] ψA := Prf.wk (ψ := ψA1) (Prf.hyp0 (Γ := List.map Fm.shift (ψY :: List.map Fm.shift Γ)) (φ := ψA))
      have hsz : Syn.shift (Syn.shift (size p N N)) = size p2 N2 N2 := by
        dsimp only [Syn.shift, p2, N2]; simp only [subst_size]
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt A u) hsz).mp h
    have hA1 : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zG2) ≐ one := by
      have h : Δ ⊢[PRAAx] ψA1 := Prf.hyp0
      have hd : Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG)) = twoFlagJointStabData p2 N2 r2 s2 zF2 zG2 := by
        dsimp only [Syn.shift, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagJointStabData]
      exact (congrArg (fun u => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A u ≐ one) hd).mp h
    have hmem := twoFlag_row_split_midUnipotent_mem A_tbl hp1.andE₁ hi1 hc1 hs11 hsumN1 hY
    have hcl := twoFlag_jointStab_mul_right_closed hp1 hF1 hG1 hs11 hmem.andE₁ hmem.andE₂
    have hq := Prf.allE A hcl.andE₂
    dsimp only [Syn.shift] at hq
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
      subst_mul, subst_frameInverse, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw] at hq
    have hres := ((hq.impE hA).impE hA1).andE₁
    have hP_eq : twoFlagBasis F G p2 N2 r2 s2 zF2 zG2 = P2 := by
      dsimp only [Syn.shift, P2, P, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagBasis]
    have hL_eq : twoFlagBasisInv F G p2 N2 r2 s2 zF2 zG2 = L2 := by
      dsimp only [Syn.shift, L2, L, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagBasisInv]
    have ha_eq : rowSplitPre A_tbl i2 s2 (twoFlagData p2 N2 zF2 zG2) = a2 := by
      dsimp only [Syn.shift, a2, a, zA, p2, N2, i2, s2, zF2, zG2]; simp only [subst_rowSplitPre, subst_twoFlagData]
    have hm_eq : rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2) = m2 := by
      dsimp only [Syn.shift, m2, m, zA, p2, N2, i2, c2, s2, zF2, zG2]; simp only [subst_rowSplitLeft, subst_twoFlagData]
    have ht_eq : rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2) = t2 := by
      dsimp only [Syn.shift, t2, t, zA, p2, N2, i2, c2, s2, zF2, zG2]; simp only [subst_rowSplitRight, subst_twoFlagData]
    have hb_eq : rowSplitPost A_tbl r2 i2 s2 (twoFlagData p2 N2 zF2 zG2) = b2 := by
      dsimp only [Syn.shift, b2, b, zA, p2, N2, r2, i2, s2, zF2, zG2]; simp only [subst_rowSplitPost, subst_twoFlagData]
    have hd_eq : twoFlagJointStabData p2 N2 r2 s2 zF2 zG2 =
        Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG)) := by
      dsimp only [Syn.shift, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagJointStabData]
    rw [hP_eq, hL_eq, ha_eq, hm_eq, ht_eq, hb_eq, hd_eq] at hres
    have hzU_eq : zU2 = pairT (pairT (pairT p2 N2) (pairT P2 L2)) (pairT (pairT a2 m2) (pairT t2 b2)) := by
      dsimp only [Syn.shift, zU2, zU, p2, N2, P2, L2, a2, m2, t2, b2]; simp only [subst_pairT]
    have heq := rowSplitUbody_at (Δ := Δ) p2 N2 P2 L2 a2 m2 t2 b2 Y
    dsimp only [zU2] at hzU_eq
    rw [hzU_eq]
    ipra_rw [heq] using [subst_inst2, subst_mul]
    exact hres
  · refine .allI (.impI (.allI (.impI (.impI ?_))))
    let Y : PTm (n + 2) := var 1
    let A : PTm (n + 2) := var 0
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let r2 := Syn.shift (Syn.shift r); let s2 := Syn.shift (Syn.shift s)
    let zF2 := Syn.shift (Syn.shift zF); let zG2 := Syn.shift (Syn.shift zG)
    let i2 := Syn.shift (Syn.shift i); let c2 := Syn.shift (Syn.shift c)
    let a2 := Syn.shift (Syn.shift a); let m2 := Syn.shift (Syn.shift m)
    let t2 := Syn.shift (Syn.shift t); let b2 := Syn.shift (Syn.shift b)
    let P2 := Syn.shift (Syn.shift P); let L2 := Syn.shift (Syn.shift L)
    let zU2 := Syn.shift (Syn.shift zU)
    let ψY := lt (var 0) (Syn.shift (size p m t))
    let ψA := lt (var 0) (Syn.shift (Syn.shift (size p N N)))
    let ψA1 := inst2 (twoFlagJointStabInd F G) (var 0) (Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG))) ≐ one
    let Δ := ψA1 :: ψA :: List.map Fm.shift (ψY :: List.map Fm.shift Γ)
    have lift2 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) →
        (Δ ⊢[PRAAx] (φ.subst (fun k => var k.succ)).subst (fun k => var k.succ)) := fun h =>
      (((h.subst (fun k => var k.succ)).wk (ψ := ψY)).subst (fun k => var k.succ)).wk (ψ := ψA) |>.wk (ψ := ψA1)
    have hp1 : Δ ⊢[PRAAx] prime p2 := by
      have h := lift2 hp; simp only [subst_prime_local] at h; exact h
    have hF1 : Δ ⊢[PRAAx] isFlag F p2 N2 r2 zF2 := by
      have h := lift2 hF; simp only [subst_isFlag] at h; exact h
    have hG1 : Δ ⊢[PRAAx] isFlag G p2 N2 s2 zG2 := by
      have h := lift2 hG; simp only [subst_isFlag] at h; exact h
    have hi1 : Δ ⊢[PRAAx] lt i2 r2 := by
      have h := lift2 hi; simp only [subst_lt] at h; exact h
    have hc1 : Δ ⊢[PRAAx] le c2 s2 := by
      have h := lift2 hc; simp only [subst_le] at h; exact h
    have hs11 : Δ ⊢[PRAAx] le one s2 := by
      have h := lift2 hs1; simp only [subst_le, subst_one_local] at h; exact h
    have hsumN1 : Δ ⊢[PRAAx] compSum (lexCellWidth A_tbl) (r2 * s2)
        (pairT s2 (twoFlagData p2 N2 zF2 zG2)) ≐ N2 := by
      have h := lift2 hsumN
      dsimp only [w, x, zA] at h
      simp only [Fm.subst_eq, subst_compSum_local, subst_pairT, PTm.subst_mul, subst_twoFlagData] at h
      exact h
    have hY_raw : Δ ⊢[PRAAx] lt Y (Syn.shift (Syn.shift (size p m t))) := by
      have h := (((Prf.hyp0 (Ax := PRAAx) (Γ := List.map Fm.shift Γ) (φ := ψY)).subst (fun k => var k.succ)).wk (ψ := ψA)).wk (ψ := ψA1)
      dsimp only [ψY, Y, Syn.shift] at h ⊢
      simp only [subst_lt, Syn.subst_var] at h ⊢
      exact h
    have hY : Δ ⊢[PRAAx] lt Y (size p2 (rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))
        (rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))) := by
      have hsz : Syn.shift (Syn.shift (size p m t)) = size p2
          (rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2))
          (rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2)) := by
        dsimp only [Syn.shift, p2, m, t, i2, c2, s2, N2, zF2, zG2, zA]
        simp only [subst_size, subst_rowSplitLeft, subst_rowSplitRight, subst_twoFlagData]
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt Y u) hsz).mp hY_raw
    have hA : Δ ⊢[PRAAx] lt A (size p2 N2 N2) := by
      have h : Δ ⊢[PRAAx] ψA := Prf.wk (ψ := ψA1) (Prf.hyp0 (Γ := List.map Fm.shift (ψY :: List.map Fm.shift Γ)) (φ := ψA))
      have hsz : Syn.shift (Syn.shift (size p N N)) = size p2 N2 N2 := by
        dsimp only [Syn.shift, p2, N2]; simp only [subst_size]
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt A u) hsz).mp h
    have hA1 : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p2 N2 r2 s2 zF2 zG2) ≐ one := by
      have h : Δ ⊢[PRAAx] ψA1 := Prf.hyp0
      have hd : Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG)) = twoFlagJointStabData p2 N2 r2 s2 zF2 zG2 := by
        dsimp only [Syn.shift, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagJointStabData]
      exact (congrArg (fun u => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A u ≐ one) hd).mp h
    have hmem := twoFlag_row_split_midUnipotent_mem A_tbl hp1.andE₁ hi1 hc1 hs11 hsumN1 hY
    have hcl := twoFlag_jointStab_mul_right_closed hp1 hF1 hG1 hs11 hmem.andE₁ hmem.andE₂
    have hq := Prf.allE A hcl.andE₂
    dsimp only [Syn.shift] at hq
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
      subst_mul, subst_frameInverse, subst_one_local, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift_raw] at hq
    have hres := ((hq.impE hA).impE hA1).andE₂
    have hP_eq : twoFlagBasis F G p2 N2 r2 s2 zF2 zG2 = P2 := by
      dsimp only [Syn.shift, P2, P, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagBasis]
    have hL_eq : twoFlagBasisInv F G p2 N2 r2 s2 zF2 zG2 = L2 := by
      dsimp only [Syn.shift, L2, L, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagBasisInv]
    have ha_eq : rowSplitPre A_tbl i2 s2 (twoFlagData p2 N2 zF2 zG2) = a2 := by
      dsimp only [Syn.shift, a2, a, zA, p2, N2, i2, s2, zF2, zG2]; simp only [subst_rowSplitPre, subst_twoFlagData]
    have hm_eq : rowSplitLeft A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2) = m2 := by
      dsimp only [Syn.shift, m2, m, zA, p2, N2, i2, c2, s2, zF2, zG2]; simp only [subst_rowSplitLeft, subst_twoFlagData]
    have ht_eq : rowSplitRight A_tbl i2 c2 s2 (twoFlagData p2 N2 zF2 zG2) = t2 := by
      dsimp only [Syn.shift, t2, t, zA, p2, N2, i2, c2, s2, zF2, zG2]; simp only [subst_rowSplitRight, subst_twoFlagData]
    have hb_eq : rowSplitPost A_tbl r2 i2 s2 (twoFlagData p2 N2 zF2 zG2) = b2 := by
      dsimp only [Syn.shift, b2, b, zA, p2, N2, r2, i2, s2, zF2, zG2]; simp only [subst_rowSplitPost, subst_twoFlagData]
    have hd_eq : twoFlagJointStabData p2 N2 r2 s2 zF2 zG2 =
        Syn.shift (Syn.shift (twoFlagJointStabData p N r s zF zG)) := by
      dsimp only [Syn.shift, p2, N2, r2, s2, zF2, zG2]; simp only [subst_twoFlagJointStabData]
    rw [hP_eq, hL_eq, ha_eq, hm_eq, ht_eq, hb_eq, hd_eq] at hres
    have hzU_eq : zU2 = pairT (pairT (pairT p2 N2) (pairT P2 L2)) (pairT (pairT a2 m2) (pairT t2 b2)) := by
      dsimp only [Syn.shift, zU2, zU, p2, N2, P2, L2, a2, m2, t2, b2]; simp only [subst_pairT]
    have heq := rowSplitUbody_at (Δ := Δ) p2 N2 P2 L2 a2 m2 t2 b2 Y
    dsimp only [zU2] at hzU_eq
    rw [hzU_eq]
    ipra_rw [heq] using [subst_inst2, subst_mul, subst_frameInverse]
    exact hres
  · refine .allI (.impI (.impI ?_))
    let A : PTm (n + 1) := var 0
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let s1 := Syn.shift s
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let d1 := Syn.shift d; let H1 := Syn.shift H
    let i1 := Syn.shift i; let c1 := Syn.shift c; let zf1 := Syn.shift zf; let zK1 := Syn.shift zK
    let ψA := lt A (Syn.shift (size p N N))
    let ψA1 := inst2 (twoFlagJointStabInd F G) A (Syn.shift (twoFlagJointStabData p N r s zF zG)) ≐ one
    let Δ := ψA1 :: ψA :: List.map Fm.shift Γ
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ.subst (fun k => var k.succ)) :=
      fun h => ((h.subst (fun k => var k.succ)).wk (ψ := ψA)).wk (ψ := ψA1)
    have hp1 : Δ ⊢[PRAAx] prime p1 := by
      have h := lift1 hp; simp only [subst_prime_local] at h; exact h
    have hF1 : Δ ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := by
      have h := lift1 hF; simp only [subst_isFlag] at h; exact h
    have hG1 : Δ ⊢[PRAAx] isFlag G p1 N1 s1 zG1 := by
      have h := lift1 hG; simp only [subst_isFlag] at h; exact h
    have hv1 : Δ ⊢[PRAAx] valid p1 d1 H1 := by
      have h := lift1 hv; simp only [subst_valid] at h; exact h
    have hi1 : Δ ⊢[PRAAx] lt i1 r1 := by
      have h := lift1 hi; simp only [subst_lt] at h; exact h
    have hc1 : Δ ⊢[PRAAx] le c1 s1 := by
      have h := lift1 hc; simp only [subst_le] at h; exact h
    have hs11 : Δ ⊢[PRAAx] le one s1 := by
      have h := lift1 hs1; simp only [subst_le, subst_one_local] at h; exact h
    have hm1 : Δ ⊢[PRAAx] le one (rowSplitLeft A_tbl i1 c1 s1 (twoFlagData p1 N1 zF1 zG1)) := by
      have h := lift1 hm; simp only [subst_le, subst_one_local, subst_rowSplitLeft, subst_twoFlagData] at h; exact h
    have ht1 : Δ ⊢[PRAAx] le one (rowSplitRight A_tbl i1 c1 s1 (twoFlagData p1 N1 zF1 zG1)) := by
      have h := lift1 ht; simp only [subst_le, subst_one_local, subst_rowSplitRight, subst_twoFlagData] at h; exact h
    have hA : Δ ⊢[PRAAx] lt A (size p1 N1 N1) := by
      have h : Δ ⊢[PRAAx] ψA := Prf.wk (ψ := ψA1) (Prf.hyp0 (Γ := List.map Fm.shift Γ) (φ := ψA))
      have hsz : Syn.shift (size p N N) = size p1 N1 N1 := subst_size _ p N N
      exact (congrArg (fun u => Δ ⊢[PRAAx] lt A u) hsz).mp h
    have hA1 : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) ≐ one := by
      have h : Δ ⊢[PRAAx] ψA1 := Prf.hyp0
      have hd : Syn.shift (twoFlagJointStabData p N r s zF zG) = twoFlagJointStabData p1 N1 r1 s1 zF1 zG1 :=
        subst_twoFlagJointStabData _ p N r s zF zG
      exact (congrArg (fun u => Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A u ≐ one) hd).mp h
    have hq0 := Prf.allE A (hf_fac.subst (fun k => var k.succ))
    dsimp only [Syn.shift] at hq0
    simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inst2,
      subst_twoFlagJointStabData, subst_one_local, subst_mul, subst_conjugate,
      subst_midUnipotent, subst_diagBlock, subst_primaryValue, ZT.subst_eq, ZT.subst_mul,
      ZB.subst_val, PTm.subst_add, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight,
      subst_rowSplitPost, subst_twoFlagBasis, subst_twoFlagBasisInv, subst_twoFlagData,
      Syn.subst_var, up_zero, up_up_shift_one, up_inst_one, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw] at hq0
    have hq := (hq0.wk (ψ := ψA)).wk (ψ := ψA1)
    have hf_A := (hq.impE hA).impE hA1
    have hcz := twoFlag_split_row_coset_zero f K (zf := zf1) (zK := zK1)
      hp1 hF1 hG1 hv1 hi1 hc1 hs11 hm1 ht1 hA hA1 (by
        dsimp only [Syn.shift, p1, N1, r1, s1, zF1, zG1, d1, H1, i1, c1, zf1, zK1]
        simp only [subst_size, subst_rowSplitPre, subst_rowSplitLeft, subst_rowSplitRight,
          subst_rowSplitPost, subst_twoFlagBasis, subst_twoFlagBasisInv, subst_twoFlagData,
          PTm.subst_add]
        exact hf_A)
    have hP_eq : twoFlagBasis F G p1 N1 r1 s1 zF1 zG1 = Syn.shift P := (subst_twoFlagBasis _ F G p N r s zF zG).symm
    have hL_eq : twoFlagBasisInv F G p1 N1 r1 s1 zF1 zG1 = Syn.shift L := (subst_twoFlagBasisInv _ F G p N r s zF zG).symm
    have ha_eq : rowSplitPre A_tbl i1 s1 (twoFlagData p1 N1 zF1 zG1) = Syn.shift a := by
      dsimp only [Syn.shift, a, zA, p1, N1, i1, s1, zF1, zG1]; simp only [subst_rowSplitPre, subst_twoFlagData]
    have hm_eq : rowSplitLeft A_tbl i1 c1 s1 (twoFlagData p1 N1 zF1 zG1) = Syn.shift m := by
      dsimp only [Syn.shift, m, zA, p1, N1, i1, c1, s1, zF1, zG1]; simp only [subst_rowSplitLeft, subst_twoFlagData]
    have ht_eq : rowSplitRight A_tbl i1 c1 s1 (twoFlagData p1 N1 zF1 zG1) = Syn.shift t := by
      dsimp only [Syn.shift, t, zA, p1, N1, i1, c1, s1, zF1, zG1]; simp only [subst_rowSplitRight, subst_twoFlagData]
    have hb_eq : rowSplitPost A_tbl r1 i1 s1 (twoFlagData p1 N1 zF1 zG1) = Syn.shift b := by
      dsimp only [Syn.shift, b, zA, p1, N1, r1, i1, s1, zF1, zG1]; simp only [subst_rowSplitPost, subst_twoFlagData]
    dsimp only [] at hcz
    rw [hP_eq, hL_eq, ha_eq, hm_eq, ht_eq, hb_eq] at hcz
    have hzU_eq : Syn.shift zU =
        pairT (pairT (pairT p1 N1) (pairT (Syn.shift P) (Syn.shift L)))
          (pairT (pairT (Syn.shift a) (Syn.shift m)) (pairT (Syn.shift t) (Syn.shift b))) := by
      dsimp only [Syn.shift, zU, p1, N1]; simp only [subst_pairT]
    have hM_eq : Syn.shift (size p m t) = size p1 (Syn.shift m) (Syn.shift t) := subst_size _ p m t
    rw [hzU_eq, hM_eq]
    exact hcz

/-- 12. Exact symmetric split-column strict-block cancellation over `twoFlagJointStabInd F G`,
obtained by swapping `(F, G)` and invoking `twoFlag_split_row_stabilizer_cancel`. -/
theorem twoFlag_split_col_stabilizer_cancel {F G : PTm 2} (f K : ZB)
    {p N r s zF zG d H j c' zf zK : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hv : Γ ⊢[PRAAx] valid p d H)
    (hj : Γ ⊢[PRAAx] lt j s) (hc' : Γ ⊢[PRAAx] le c' r) (hr1 : Γ ⊢[PRAAx] le one r)
    (hm : Γ ⊢[PRAAx] le one (rowSplitLeft (cellDimBody (twoFlagDimTable G F)) j c' r (twoFlagData p N zG zF)))
    (ht : Γ ⊢[PRAAx] le one (rowSplitRight (cellDimBody (twoFlagDimTable G F)) j c' r (twoFlagData p N zG zF)))
    (hf_fac :
      let A_tbl := cellDimBody (twoFlagDimTable G F); let zA := twoFlagData p N zG zF
      let a := rowSplitPre A_tbl j r zA; let m := rowSplitLeft A_tbl j c' r zA
      let t := rowSplitRight A_tbl j c' r zA; let b := rowSplitPost A_tbl s j r zA
      let P := twoFlagBasis G F p N s r zG zF; let L := twoFlagBasisInv G F p N s r zG zF
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        inst2 (twoFlagJointStabInd G F) (var 0) (Syn.shift (twoFlagJointStabData p N s r zG zF)) ≐ one ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p m t))) ⟶
          ZT.eq (f.val (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) (var 1)
              (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift L))
                (midUnipotent (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
                  (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift m))
                  (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0))))
            (Syn.shift (Syn.shift zf)))
            (K.val (var 1) (Syn.shift (Syn.shift zK)) *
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
                          (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift b)) (var 0)))))))))) :
    Γ ⊢[PRAAx] ZT.eq ((indScaleZB (twoFlagJointStabInd F G) f).sum (size p N N)
      (pairT (twoFlagJointStabData p N r s zF zG) zf)) (ZT.ofNat zero) := by
  have hswap := twoFlag_split_row_stabilizer_cancel f K hp hG hF hv hj hc' hr1 hm ht hf_fac
  have heq : Γ ⊢[PRAAx] ZT.eq
      ((indScaleZB (twoFlagJointStabInd F G) f).sum (size p N N)
        (pairT (twoFlagJointStabData p N r s zF zG) zf))
      ((indScaleZB (twoFlagJointStabInd G F) f).sum (size p N N)
        (pairT (twoFlagJointStabData p N s r zG zF) zf)) := by
    apply ZT.derive
    refine ZB.toZ_sum_congr (indScaleZB (twoFlagJointStabInd F G) f)
      (indScaleZB (twoFlagJointStabInd G F) f) _ _ (size p N N) ?_
    refine .allI (.impI ?_)
    let p1 := Syn.shift p; let N1 := Syn.shift N; let r1 := Syn.shift r; let s1 := Syn.shift s
    let zF1 := Syn.shift zF; let zG1 := Syn.shift zG; let zf1 := Syn.shift zf; let A : PTm (n + 1) := var 0
    let Δ := lt A (Syn.shift (size p N N)) :: List.map Fm.shift Γ
    have lift1 : ∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ.subst (fun k => var k.succ)) :=
      fun h => (h.subst (fun k => var k.succ)).wk (ψ := lt A (Syn.shift (size p N N)))
    have hp1 : Δ ⊢[PRAAx] prime p1 := by
      have h := lift1 hp; simp only [subst_prime_local] at h; exact h
    have hF1 : Δ ⊢[PRAAx] isFlag F p1 N1 r1 zF1 := by
      have h := lift1 hF; simp only [subst_isFlag] at h; exact h
    have hG1 : Δ ⊢[PRAAx] isFlag G p1 N1 s1 zG1 := by
      have h := lift1 hG; simp only [subst_isFlag] at h; exact h
    have hA : Δ ⊢[PRAAx] lt A (size p1 N1 N1) :=
      (congrArg (fun u => Δ ⊢[PRAAx] lt A u) (subst_size _ p N N)).mp Prf.hyp0
    have hind : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) ≐
        inst2 (twoFlagJointStabInd G F) A (twoFlagJointStabData p1 N1 s1 r1 zG1 zF1) := by
      refine .orE (twoFlagJointStabInd_cases F G p1 N1 r1 s1 zF1 zG1 A) ?_ ?_
      · let φ0 := inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) ≐ zero
        let φ1_g := inst2 (twoFlagJointStabInd G F) A (twoFlagJointStabData p1 N1 s1 r1 zG1 zF1) ≐ one
        let φ0_g := inst2 (twoFlagJointStabInd G F) A (twoFlagJointStabData p1 N1 s1 r1 zG1 zF1) ≐ zero
        have h0 : φ0 :: Δ ⊢[PRAAx] φ0 := Prf.hyp0
        refine .orE (twoFlagJointStabInd_cases G F p1 N1 s1 r1 zG1 zF1 A) ?_ ?_
        · exact (h0.wk (ψ := φ0_g)).eqTrans Prf.hyp0.eqSymm
        · have h1_g : φ1_g :: φ0 :: Δ ⊢[PRAAx] φ1_g := Prf.hyp0
          have hs := (twoFlagJointStabInd_eq_one_iff
            ((hp1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hG1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hF1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hA.wk (ψ := φ0)).wk (ψ := φ1_g))).mp h1_g
          have h1' := (twoFlagJointStabInd_eq_one_iff
            ((hp1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hF1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hG1.wk (ψ := φ0)).wk (ψ := φ1_g))
            ((hA.wk (ψ := φ0)).wk (ψ := φ1_g))).mpr
            (.andI hs.andE₁ (.andI hs.andE₂.andE₂ hs.andE₂.andE₁))
          exact .botE _ (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _
            (h1'.eqSymm.eqTrans (h0.wk (ψ := φ1_g))))
      · let φ1_f := inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) ≐ one
        have h1_f : φ1_f :: Δ ⊢[PRAAx] φ1_f := Prf.hyp0
        have hs := (twoFlagJointStabInd_eq_one_iff
          (hp1.wk (ψ := φ1_f)) (hF1.wk (ψ := φ1_f)) (hG1.wk (ψ := φ1_f)) (hA.wk (ψ := φ1_f))).mp h1_f
        have h1' := (twoFlagJointStabInd_eq_one_iff
          (hp1.wk (ψ := φ1_f)) (hG1.wk (ψ := φ1_f)) (hF1.wk (ψ := φ1_f)) (hA.wk (ψ := φ1_f))).mpr
          (.andI hs.andE₁ (.andI hs.andE₂.andE₂ hs.andE₂.andE₁))
        exact h1_f.eqTrans h1'.eqSymm
    have hv1 := indScaleZB_val (Γ := Δ) (twoFlagJointStabInd F G) f A (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) zf1
    have hv2 := indScaleZB_val (Γ := Δ) (twoFlagJointStabInd G F) f A (twoFlagJointStabData p1 N1 s1 r1 zG1 zF1) zf1
    have hd1 : Syn.shift (pairT (twoFlagJointStabData p N r s zF zG) zf) =
        pairT (twoFlagJointStabData p1 N1 r1 s1 zF1 zG1) zf1 := by
      dsimp only [Syn.shift, p1, N1, r1, s1, zF1, zG1, zf1]; simp only [subst_pairT, subst_twoFlagJointStabData]
    have hd2 : Syn.shift (pairT (twoFlagJointStabData p N s r zG zF) zf) =
        pairT (twoFlagJointStabData p1 N1 s1 r1 zG1 zF1) zf1 := by
      dsimp only [Syn.shift, p1, N1, r1, s1, zF1, zG1, zf1]; simp only [subst_pairT, subst_twoFlagJointStabData]
    rw [hd1, hd2]
    apply ZT.derive
    rw [ZT.toZ_eq hv1, ZT.toZ_eq hv2, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq hind]
  apply ZT.derive
  rw [ZT.toZ_eq heq, ZT.toZ_eq hswap]

#print axioms mulRight_permutes
#print axioms subgroup_signed_sum_mul_right_eq
#print axioms subgroup_signed_sum_zero_of_coset_zero
#print axioms twoFlag_jointStab_mul_right_closed
#print axioms twoFlag_row_split_sum_eq
#print axioms twoFlag_row_split_blockOf_bounds
#print axioms twoFlag_row_split_midUnipotent_mem
#print axioms twoFlag_row_split_low_blocks_zero
#print axioms twoFlag_row_split_other_rows_unchanged
#print axioms twoFlag_row_split_same_col_entries_unchanged
#print axioms twoFlag_split_row_stabilizer_cancel
#print axioms twoFlag_split_col_stabilizer_cancel

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCancellation
