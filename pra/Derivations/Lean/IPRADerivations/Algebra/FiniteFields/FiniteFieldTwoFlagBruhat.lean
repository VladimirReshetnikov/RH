import IPRADerivations.Algebra.FiniteFields.FiniteFieldSubspaceSplitting
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder

/-! # Finite-field flags, two-flag common splitting, and Bruhat joint-stabilizer block-triangularity in iPRA

General GRH-free module (zero direct or transitive `GRH/` imports; zero `sorryAx`;
standard Lean axioms only) building on `FiniteFieldSubspaceSplitting` and
`PackedRectangle` to construct adapted bases for flags and concrete 2D common
splittings of two flags in `𝔽_p^N`:

1. **Section 1 — Subspace invariance & block-triangularity under basis change**:
   - `preservesSubspace_at`, `preservesSubspace_of_cols`, `preservesSubspace_unit`,
     `preservesSubspace_mul`, `preservesSubspace_inter`, `preservesSubspace_sum`
   - `entry_colVec_eq`, `colVec_mul_eq`, `coord_lower_zero_iff`
   - `preservesSubspace_iff_conjugate_lower_zero`,
     `conjugate_eq_triangular_of_preserves`
2. **Section 2 — Finite flags & constructive adapted basis in `GL_N(𝔽_p)`**:
   - `isFlag_{subspace,step,le,zero,top,dim_mono,dim_zero,dim_top}`
   - `flagBasis_spec` (constructive greedy flag basis `M_j` with `rem M_{j+1} (size p N d_j) = M_j`
     and full `basisChange p N M_s L_s`)
   - `flag_stabilizer_entry_zero`, `flag_stabilizer_iff`
3. **Section 3 — Concrete 2D two-flag common splitting (`P ∈ GL_N(𝔽_p)`)**:
   - Modular-law cell complement `cellComplement_spec` inside `F_{i+1} ∩ G_{j+1}`
     giving `U(i,j) ∩ V_{i,j} = {0}` and `U(i,j) + V_{i,j} = U(i,j+1)`
   - Lex-ordered cumulative basis `twoFlagBasis_spec` (`basisChange p N P L`,
     every column in `cell (i, j)` lies in `F_{i+1} ∩ G_{j+1}`, and exact 2D
     inclusion-exclusion width identity)
   - `twoFlag_row_prefix_spans`, `twoFlag_col_subset_spans`, `twoFlag_rect_subset_spans`
4. **Section 4 — Bruhat joint-stabilizer block-triangularity**:
   - `coord_vanish_outside_span` (for a full basis `P` with inverse `L`, if
     `v` lies in the span of a subset `S` of columns of `P`, then `(L * v)_r = 0`
     for every `r ∉ S`)
   - `twoFlag_joint_stabilizer_entry_zero`, `twoFlag_joint_stabilizer_iff`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat

open_ipra exports
open LeanProofs.IPRA.PTm (subst_add)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry add mul subst_mul unit subst_unit
   horizontal subst_horizontal vertical subst_vertical conjugate subst_conjugate
   triangular subst_triangular basisChange subst_basisChange
   frameTest subst_frameTest frameInverse subst_frameInverse frameResidual subst_frameResidual
   dims subst_dims ext agree sameColumn mul_at mul_lt unit_lt unit_at unit_mul mul_unit
   zero_lt frameTest_of add_lt horizontal_lt horizontal_eq horizontal_parts horizontal_eta horizontal_first
   horizontal_last horizontal_components vertical_lt vertical_eq vertical_top vertical_bottom
   vertical_components vertical_zero mul_horizontal mul_horizontal_vertical triangular_lt
   triangular_eq triangular_components basisChange_reverse conjugate_inverse
   frameInverse_spec frame_cancel width_le_height lowerPart upperPart
   lowerPart_lt upperPart_lt vertical_parts args factor factor_at dot)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB all_elim all_intro exB wit ex_intro ex_elim ex_none ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and column helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (two : PTm k) = two := by
  simp only [two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem up_one_local {k r : ℕ} (σ : Fin (k + 1) → PTm r) :
    Syn.up σ 1 = Syn.shift (σ 0) :=
  Syn.up_succ σ 0

private theorem up_two_local {k r : ℕ} (σ : Fin (k + 2) → PTm r) :
    Syn.up σ 2 = Syn.shift (σ 1) :=
  Syn.up_succ σ 1

private theorem inst_one_local {k : ℕ} (t : PTm (k + 1)) :
    Syn.inst t 1 = var 0 :=
  Syn.inst_succ t 0

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_inst_up_shift {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t)
      (Syn.subst (Syn.up (fun i : Fin k => var i.succ))
        (Syn.subst (fun i : Fin k => var i.succ) u)) =
    Syn.subst (fun i : Fin k => var i.succ) u :=
  (congrArg (Syn.subst (Syn.inst t))
    (Syn.subst_up_shift (fun i : Fin k => var i.succ) u)).trans
    (Syn.subst_inst_shift t (Syn.subst (fun i : Fin k => var i.succ) u))

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem size_one_eq_pw (p N : PTm n) :
    Γ ⊢[PRAAx] size p N one ≐ pw p N :=
  Common.pw_one (pw p N)

private theorem size_zero_eq_one (p N : PTm n) :
    Γ ⊢[PRAAx] size p N zero ≐ one :=
  pw_zero (pw p N)

private theorem size_zero_rows_eq_one (p k : PTm n) :
    Γ ⊢[PRAAx] size p zero k ≐ one :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.size_eq p zero k).eqTrans
    ((congrAp2 powF (mul_zero k) (.eqRefl p)).eqTrans (pw_zero p))

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (Common.le_of_lt_succ h) (zero_le a)

private theorem lt_of_add_succ_le {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + succ b) c) :
    Γ ⊢[PRAAx] lt (a + b) c :=
  lt_of_lt_of_le (lt_congr (.eqRefl (a + b)) (add_succ a b).eqSymm (le_refl (succ (a + b)))) h

private theorem one_lt_one : Γ ⊢[PRAAx] lt zero one := by
  change Γ ⊢[PRAAx] le (succ zero) (succ zero)
  exact le_refl (succ zero)

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem size_congr_k {p N k₁ k₂ : PTm n} (h : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p N k₁ ≐ size p N k₂ := by
  ipra_rw [h] using [subst_size]

private theorem colVec_congr_mat {p N M₁ M₂ j : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] colVec p N M₁ j ≐ colVec p N M₂ j := by
  ipra_rw [h] using [subst_colVec]

private theorem colVec_congr_idx {p N M j₁ j₂ : PTm n} (h : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] colVec p N M j₁ ≐ colVec p N M j₂ := by
  ipra_rw [h] using [subst_colVec]

private theorem entry_congr_mat {p m i j A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] entry p m A i j ≐ entry p m B i j := by
  ipra_rw [h] using [subst_entry]

private theorem digit_zero_val {p k : PTm n} :
    Γ ⊢[PRAAx] digit p zero k ≐ zero := by
  unfold digit
  exact (congrAp2 remF (quo_zero (pw p k)) (.eqRefl p)).eqTrans (rem_zero p)

private theorem entry_zero_col {p N v i : PTm n} :
    Γ ⊢[PRAAx] entry p N v i zero ≐ digit p v i := by
  unfold entry
  ipra_rw [zero_mul, zero_add] using [subst_digit]

private theorem entry_zero_mat {p N i j : PTm n} :
    Γ ⊢[PRAAx] entry p N zero i j ≐ zero := by
  unfold entry
  exact digit_zero_val

private theorem rem_rem_size {p N k₁ k₂ M : PTm n}
    (hle : Γ ⊢[PRAAx] le k₁ k₂) :
    Γ ⊢[PRAAx] rem (rem M (size p N k₂)) (size p N k₁) ≐ rem M (size p N k₁) := by
  have hfac : Γ ⊢[PRAAx] size p N k₂ ≐ size p N k₁ * size p N (monus k₂ k₁) :=
    (congrAp2 powF (eq_add_of_le hle) (.eqRefl (pw p N))).eqTrans (pw_add (pw p N) k₁ (monus k₂ k₁))
  exact Division.rem_rem_of_factor hfac

private theorem rem_horizontal_left {p N k A B : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] lt A (size p N k)) :
    Γ ⊢[PRAAx] rem (horizontal p N k A B) (size p N k) ≐ A := by
  unfold horizontal
  have hpos := Common.pos_of_one_le (zero_lt N k hp)
  have h1 : Γ ⊢[PRAAx] rem (A + B * size p N k) (size p N k) ≐ rem A (size p N k) :=
    (congrAp2 remF (congrAdd (.eqRefl A) (mul_comm B (size p N k))) (.eqRefl _)).eqTrans
      (Division.rem_add_mul A (size p N k) B)
  exact h1.eqTrans (rem_of_lt hpos hA)

private theorem frameTest_congr_both {p t l₁ l₂ M₁ M₂ : PTm n}
    (hl : Γ ⊢[PRAAx] l₁ ≐ l₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p t l₁ M₁ ≐ frameTest p t l₂ M₂ := by
  ipra_rw [hl, hM] using [subst_frameTest]

private theorem frameTest_congr_mat {p t l M M' : PTm n} (h : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] frameTest p t l M ≐ frameTest p t l M' :=
  frameTest_congr_both (.eqRefl l) h

private theorem spansSubspace_congr {W : PTm 2} {p N d₁ d₂ B₁ B₂ z : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hB : Γ ⊢[PRAAx] B₁ ≐ B₂)
    (h : Γ ⊢[PRAAx] spansSubspace W p N d₁ B₁ z) :
    Γ ⊢[PRAAx] spansSubspace W p N d₂ B₂ z := by
  ipra_rw [hd, hB] at h using [subst_spansSubspace]
  exact h

private theorem colsInSubspace_congr {W : PTm 2} {p N d₁ d₂ B₁ B₂ z : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hB : Γ ⊢[PRAAx] B₁ ≐ B₂)
    (h : Γ ⊢[PRAAx] colsInSubspace W p N d₁ B₁ z) :
    Γ ⊢[PRAAx] colsInSubspace W p N d₂ B₂ z := by
  ipra_rw [hd, hB] at h using [subst_colsInSubspace]
  exact h

private theorem colsInSubspace_of_subOf {W₁ W₂ : PTm 2} {p N d M z₁ z₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hsub : Γ ⊢[PRAAx] subOf W₁ W₂ p N z₁ z₂)
    (hcols : Γ ⊢[PRAAx] colsInSubspace W₁ p N d M z₁) :
    Γ ⊢[PRAAx] colsInSubspace W₂ p N d M z₂ := by
  unfold colsInSubspace
  ipra_enter [hj] with [h1, hsub, hcols] using [subst_inst2, subst_colVec]
  exact subOf_at hsub (colVec_lt (Syn.shift p) (Syn.shift N) (Syn.shift M) (var 0) h1)
    (colsInSubspace_at hcols hj)

/-- Entry `(r, zero)` of column `c` of `M` equals entry `(r, c)` of `M`. -/
theorem entry_colVec_eq {p N M r c : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] entry p N (colVec p N M c) r zero ≐ entry p N M r c := by
  refine entry_zero_col.eqTrans ?_
  unfold colVec entry
  have h1 := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_block M c hp hr
  refine h1.eqTrans ?_
  ipra_rw [mul_comm N c] using [subst_digit]

/-- Column `c` of a matrix product `A * P` equals `A` applied to column `c` of `P`. -/
theorem colVec_mul_eq {p N k A P c : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] lt c k) :
    Γ ⊢[PRAAx] colVec p N (mul p N N k A P) c ≐ mul p N N one A (colVec p N P c) := by
  refine ext hp (colVec_lt p N _ c hp) (mul_lt N N one A _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj, hr] with [hp, hc] using [subst_entry, subst_colVec, subst_mul]
  have hj0 := eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_colVec, subst_mul]
  let p' := Syn.shift (Syn.shift p)
  let N' := Syn.shift (Syn.shift N)
  let k' := Syn.shift (Syn.shift k)
  let A' := Syn.shift (Syn.shift A)
  let P' := Syn.shift (Syn.shift P)
  let c' := Syn.shift (Syn.shift c)
  let r : PTm (n + 2) := var 0
  have hL := (entry_colVec_eq hp hr).eqTrans (mul_at N' A' P' hp hr hc)
  have hR := mul_at N' A' (colVec p' N' P' c') hp hr one_lt_one
  refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
  unfold dot
  refine congrAp2 remF ?_ (.eqRefl p')
  refine sum_congr_bounded factor factor _ _ N' ?_
  ipra_enter [hs] with [hp, hr] using [subst_inst2]
  let p'' := Syn.shift p'
  let N'' := Syn.shift N'
  let A'' := Syn.shift A'
  let P'' := Syn.shift P'
  let c'' := Syn.shift c'
  let r' := Syn.shift r
  let s : PTm (n + 3) := var 0
  exact (factor_at p'' N'' N'' A'' P'' r' c'' s).eqTrans
    ((congrMul (.eqRefl _) (entry_colVec_eq (p := p'') (N := N'') (M := P'') (r := s) (c := c'') hp hs).eqSymm).eqTrans
      (factor_at p'' N'' N'' A'' (colVec p'' N'' P'' c'') r' zero s).eqSymm)

/-- Column `c` of the identity matrix `unit p N` equals the `c`-th standard basis vector. -/
theorem entry_unit_col {p N r c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] entry p N (colVec p N (unit p N) c) r zero ≐ eqb c r :=
  (entry_colVec_eq (le_trans Common.one_le_two hp) hr).eqTrans (unit_at hp hr hc)

/-- A column vector `v < size p N one` vanishes iff all entries `entry p N v r zero` vanish. -/
theorem col_eq_zero_iff {p N v : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] v ≐ zero) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift v) (var 0) zero ≐ zero)) := by
  constructor
  · intro hv0
    ipra_enter [hr] with [hv0] using [subst_entry]
    exact (entry_congr_mat hv0).eqTrans entry_zero_mat
  · intro hall
    refine ext hp hv (zero_lt N one hp) ?_
    unfold agree sameColumn
    ipra_enter [hj, hr] with [hp, hall] using [subst_lt, subst_entry]
    have hj0 := eq_zero_of_lt_one hj
    ipra_rw [hj0] using [subst_entry]
    have hq := Prf.allE (var 0) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero] at hq
    exact (hq.impE hr).eqTrans entry_zero_mat.eqSymm

/-- For `P = [B | C]` of width `N = k + r`, multiplying `P` by `vertical p k r one c 0`
equals `B * c`. -/
theorem mul_horizontal_zero_right {p N k r B C c : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hsp : Γ ⊢[PRAAx] N ≐ k + r)
    (hB : Γ ⊢[PRAAx] lt B (size p N k)) :
    Γ ⊢[PRAAx] mul p N N one (horizontal p N k B C) (vertical p k r one c zero) ≐
      mul p N k one B c :=
  (mul_horizontal_vertical one C c zero hp hsp hB).eqTrans
    ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N one
      (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N r one C hp)).eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero hp (mul_lt N k one B c hp)))

/-- Column `j < k` of `P = horizontal p N k B C` equals column `j` of `B`. -/
theorem col_horizontal_eq_left {p N k B C j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] colVec p N (horizontal p N k B C) j ≐ colVec p N B j :=
  colVec_horizontal_left C j hp hj

/-- For a full basis `P` with inverse `L` (`basisChange p N P L`), multiplying `L` by
column `c < N` of `P` gives the `c`-th standard basis column of `unit p N`. -/
theorem inv_mul_basis_col {p N P L c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] mul p N N one L (colVec p N P c) ≐ colVec p N (unit p N) c :=
  (colVec_mul_eq (le_trans Common.one_le_two hp) hc).eqSymm.eqTrans
    (colVec_congr_mat hb.andE₂.andE₂)

/-- Coordinate vanishing from basis span: if `P` is a full `N × N` basis with inverse `L`
(`basisChange p N P L`) and `v = P * u` where `u_r = 0` for `r`, then `(L * v)_r = 0`. -/
theorem coord_eq_of_mul_basis {p N P L u : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hu : Γ ⊢[PRAAx] lt u (size p N one)) :
    Γ ⊢[PRAAx] mul p N N one L (mul p N N one P u) ≐ u :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one L P u
    (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one
      hb.andE₂.andE₂ (.eqRefl u)).eqTrans (unit_mul hp hu))

/-- Entry `(r, c)` of `conjugate p N L P A = L * A * P` equals entry `(r, zero)` of
`L * (A * colVec p N P c)`. -/
theorem entry_conjugate_eq {p N P L A r c : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] entry p N (conjugate p N L P A) r c ≐
      entry p N (mul p N N one L (mul p N N one A (colVec p N P c))) r zero := by
  unfold conjugate
  have h1 := (entry_colVec_eq (M := mul p N N N (mul p N N N L A) P) (c := c) hp hr).eqSymm
  have h2 := colVec_mul_eq (p := p) (N := N) (k := N) (A := mul p N N N L A) (P := P) hp hc
  have h3 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one L A
    (colVec p N P c) hp
  exact h1.eqTrans (entry_congr_mat (h2.eqTrans h3))

-- ============================================================================
-- Section 1: Operator invariance & subspace stabilizer block-triangularity
-- ============================================================================

/-- Object-level predicate: matrix `A` preserves subspace `W(·, z)` of `𝔽_p^N`. -/
def preservesSubspace (W : PTm 2) (p N A z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    neg (inst2 W (var 0) (Syn.shift z) ≐ zero) ⟶
    neg (inst2 W (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) one (Syn.shift A) (var 0))
      (Syn.shift z) ≐ zero))

@[simp] theorem subst_preservesSubspace {r : ℕ} (σ : Fin n → PTm r)
    (W : PTm 2) (p N A z : PTm n) :
    (preservesSubspace W p N A z).subst σ =
      preservesSubspace W (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ A) (Syn.subst σ z) := by
  simp only [preservesSubspace, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_size, subst_inst2, subst_mul, subst_one_local,
    Syn.subst_var, Syn.subst_up_shift, ConciseIPRA.PTm.subst_zero]
  rfl

theorem preservesSubspace_at {W : PTm 2} {p N A z v : PTm n}
    (h : Γ ⊢[PRAAx] preservesSubspace W p N A z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hWv : Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 W (mul p N N one A v) z ≐ zero) := by
  have ha := Prf.allE v h
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
    subst_mul, subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at ha
  exact (ha.impE hv).impE hWv

/-- `A` preserves `W` if `A` maps every column of a spanning split frame `B` into `W`. -/
theorem preservesSubspace_of_cols {W : PTm 2} {p N d B A z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hB : Γ ⊢[PRAAx] lt B (size p N d))
    (hf : Γ ⊢[PRAAx] frameTest p N d B ≐ one)
    (hsp : Γ ⊢[PRAAx] spansSubspace W p N d B z)
    (hcols : Γ ⊢[PRAAx] colsInSubspace W p N d (mul p N N d A B) z) :
    Γ ⊢[PRAAx] preservesSubspace W p N A z := by
  have h1 := le_trans Common.one_le_two hp
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [hp, h1, hW, hB, hf, hsp, hcols]
    using [subst_size, subst_inst2, subst_mul, subst_spansSubspace, subst_colsInSubspace]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d' := Syn.shift d
  let B' := Syn.shift B
  let A' := Syn.shift A
  let z' := Syn.shift z
  let vv : PTm (n + 1) := var 0
  have hin := (spansSubspace_iff hsp hv).mp hWv
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp hB hf hv).mp hin
  have hmem := subspace_mul_mem hp hW (mul_lt N' N' d' A' B' h1) hcols hc
  have heq : _ ⊢[PRAAx] mul p' N' d' one (mul p' N' N' d' A' B') c ≐ mul p' N' N' one A' vv :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N' N' d' one A' B' c h1).eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl A') hmc)
  exact .impI (hmem.wk.impE ((congrInst2 W heq.wk (.eqRefl z')).eqTrans .hyp0))

theorem preservesSubspace_unit {W : PTm 2} {p N z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] preservesSubspace W p N (unit p N) z := by
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [hp] using [subst_size, subst_inst2, subst_mul, subst_unit]
  exact .impI (hWv.wk.impE ((congrInst2 W (unit_mul hp hv).wk.eqSymm (.eqRefl _)).eqTrans .hyp0))

theorem preservesSubspace_mul {W : PTm 2} {p N A B z : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] preservesSubspace W p N A z)
    (hB : Γ ⊢[PRAAx] preservesSubspace W p N B z) :
    Γ ⊢[PRAAx] preservesSubspace W p N (mul p N N N A B) z := by
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [hp, hA, hB] using [subst_size, subst_inst2, subst_mul]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let A' := Syn.shift A
  let B' := Syn.shift B
  let z' := Syn.shift z
  let vv : PTm (n + 1) := var 0
  have hBv := preservesSubspace_at hB hv hWv
  have hABv := preservesSubspace_at hA (mul_lt N' N' one B' vv hp) hBv
  have heq := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N' N' N' one A' B' vv hp
  exact .impI (hABv.wk.impE ((congrInst2 W heq.wk.eqSymm (.eqRefl z')).eqTrans .hyp0))

theorem preservesSubspace_inter {W₁ W₂ : PTm 2} {p N A z₁ z₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] preservesSubspace W₁ p N A z₁)
    (h₂ : Γ ⊢[PRAAx] preservesSubspace W₂ p N A z₂) :
    Γ ⊢[PRAAx] preservesSubspace (interInd W₁ W₂) p N A (pairT z₁ z₂) := by
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [h₁, h₂] using [subst_size, subst_inst2, subst_mul, subst_pairT]
  have pair := (interInd_ne_zero_iff W₁ W₂ _ (Syn.shift z₁) (Syn.shift z₂)).mp hWv
  exact (interInd_ne_zero_iff W₁ W₂ _ (Syn.shift z₁) (Syn.shift z₂)).mpr
    (.andI (preservesSubspace_at h₁ hv pair.andE₁) (preservesSubspace_at h₂ hv pair.andE₂))

theorem preservesSubspace_sum {W₁ W₂ : PTm 2} {p N A z₁ z₂ : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (h₁ : Γ ⊢[PRAAx] preservesSubspace W₁ p N A z₁)
    (h₂ : Γ ⊢[PRAAx] preservesSubspace W₂ p N A z₂) :
    Γ ⊢[PRAAx] preservesSubspace (sumInd W₁ W₂) p N A (sumData p N z₁ z₂) := by
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [hp, h₁, h₂] using [subst_size, subst_inst2, subst_mul, subst_sumData]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let A' := Syn.shift A
  let z₁' := Syn.shift z₁
  let z₂' := Syn.shift z₂
  have e := sumInd_elim hp hv hWv
  have hmem := sumInd_intro hp
    (mul_lt N' N' one A' _ hp) (preservesSubspace_at h₁ e.andE₁ e.andE₂.andE₂.andE₂.andE₁)
    (mul_lt N' N' one A' _ hp) (preservesSubspace_at h₂ e.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂)
  have heq := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add N' N' one A' _ _ hp).eqSymm.eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl A') e.andE₂.andE₂.andE₁)
  exact .impI (hmem.wk.impE ((congrInst2 (sumInd W₁ W₂) heq.wk (.eqRefl (sumData p' N' z₁' z₂'))).eqTrans .hyp0))

/-- For a split basis `P = [B | C]` with inverse `L` where `B` spans `W` of width `k`,
a vector `v < size p N one` belongs to `W` iff the lower block `r ∈ [k, N)` of `L * v` vanishes. -/
theorem coord_lower_zero_iff {W : PTm 2} {p N k r B C P L z v : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hsp : Γ ⊢[PRAAx] N ≐ k + r)
    (hB : Γ ⊢[PRAAx] lt B (size p N k))
    (hfB : Γ ⊢[PRAAx] frameTest p N k B ≐ one)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N k B z)
    (hP_eq : Γ ⊢[PRAAx] P ≐ horizontal p N k B C)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) ↔
    (Γ ⊢[PRAAx] lowerPart p k r one (mul p N N one L v) ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  let u := mul p N N one L v
  have hu_lt : Γ ⊢[PRAAx] lt u (size p N one) := mul_lt N N one L v h1
  have hPu : Γ ⊢[PRAAx] mul p N N one P u ≐ v :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one P L v h1).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one
        (basisChange_reverse hp hb) (.eqRefl v)).eqTrans (unit_mul hp hv))
  constructor
  · intro hWv
    have hin := (spansSubspace_iff hspan hv).mp hWv
    obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp hB hfB hv).mp hin
    have hP_cz : Γ ⊢[PRAAx] mul p N N one P (vertical p k r one c zero) ≐ v :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one hP_eq (.eqRefl _)).eqTrans
        ((mul_horizontal_zero_right h1 hsp hB).eqTrans hmc)
    have hu_eq : Γ ⊢[PRAAx] u ≐ vertical p k r one c zero :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one (.eqRefl L) hP_cz.eqSymm).eqTrans
        (coord_eq_of_mul_basis hp hb (vertical_lt one c zero h1 hsp))
    have hvp := vertical_parts h1 hsp hu_lt
    exact (vertical_components h1 (upperPart_lt k r one u h1) (lowerPart_lt k r one u h1)
      hc (zero_lt r one h1) (hvp.eqTrans hu_eq)).andE₂
  · intro hlow
    have hvp : Γ ⊢[PRAAx] u ≐ vertical p k r one (upperPart p k r one u) zero :=
      (vertical_parts h1 hsp hu_lt).eqSymm.eqTrans
        (vertical_eq p k r one (.eqRefl (upperPart p k r one u)) hlow)
    have hBc : Γ ⊢[PRAAx] mul p N k one B (upperPart p k r one u) ≐ v :=
      (mul_horizontal_zero_right h1 hsp hB).eqSymm.eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one hP_eq.eqSymm hvp.eqSymm).eqTrans hPu)
    have hin := (inFrameSpan_iff_coord hp hB hfB hv).mpr ⟨upperPart p k r one u, upperPart_lt k r one u h1, hBc⟩
    exact (spansSubspace_iff hspan hv).mpr hin

/-- Entrywise characterization of `preservesSubspace` in a split basis `P = [B | C]`
with inverse `L`: `A` preserves `W = im(B)` iff the lower-left `(N - k) × k` block of
`conjugate p N L P A = L * A * P` vanishes identically. -/
theorem preservesSubspace_iff_conjugate_lower_zero {W : PTm 2} {p N k r B C P L A z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hsp : Γ ⊢[PRAAx] N ≐ k + r)
    (hB : Γ ⊢[PRAAx] lt B (size p N k))
    (hfB : Γ ⊢[PRAAx] frameTest p N k B ≐ one)
    (hB_cols : Γ ⊢[PRAAx] colsInSubspace W p N k B z)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N k B z)
    (hP_eq : Γ ⊢[PRAAx] P ≐ horizontal p N k B C)
    (hb : Γ ⊢[PRAAx] basisChange p N P L) :
    (Γ ⊢[PRAAx] preservesSubspace W p N A z) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (Syn.shift (Syn.shift (conjugate p N L P A)))
          (Syn.shift (Syn.shift k) + var 0) (var 1) ≐ zero))) := by
  have h1 := le_trans Common.one_le_two hp
  constructor
  · intro hpres
    ipra_enter [hc, hi] with [hp, h1, hsp, hB, hfB, hB_cols, hspan, hP_eq, hb, hpres]
      using [subst_entry, subst_conjugate]
    let p' := Syn.shift (Syn.shift p)
    let N' := Syn.shift (Syn.shift N)
    let k' := Syn.shift (Syn.shift k)
    let r' := Syn.shift (Syn.shift r)
    let B' := Syn.shift (Syn.shift B)
    let C' := Syn.shift (Syn.shift C)
    let P' := Syn.shift (Syn.shift P)
    let L' := Syn.shift (Syn.shift L)
    let A' := Syn.shift (Syn.shift A)
    let z' := Syn.shift (Syn.shift z)
    let c : PTm (n + 2) := var 1
    let i : PTm (n + 2) := var 0
    have hcN : _ ⊢[PRAAx] lt c N' := lt_of_lt_of_le hc (le_congr (.eqRefl k') hsp.eqSymm (le_add_right k' r'))
    have hkiN : _ ⊢[PRAAx] lt (k' + i) N' := lt_congr (.eqRefl _) hsp.eqSymm (Order.add_lt_add_left k' hi)
    have hcolP : _ ⊢[PRAAx] colVec p' N' P' c ≐ colVec p' N' B' c :=
      (colVec_congr_mat hP_eq).eqTrans (col_horizontal_eq_left h1 hc)
    have hWBc := colsInSubspace_at hB_cols hc
    have hABc := preservesSubspace_at hpres (colVec_lt p' N' B' c h1) hWBc
    have hlow := (coord_lower_zero_iff hp hsp hB hfB hspan hP_eq hb
      (mul_lt N' N' one A' (colVec p' N' B' c) h1)).mp hABc
    have he1 := entry_conjugate_eq (P := P') (L := L') (A := A') h1 hkiN hcN
    have he2 : _ ⊢[PRAAx] entry p' N' (mul p' N' N' one L' (mul p' N' N' one A' (colVec p' N' P' c))) (k' + i) zero ≐
        entry p' N' (mul p' N' N' one L' (mul p' N' N' one A' (colVec p' N' B' c))) (k' + i) zero :=
      entry_congr_mat (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl L')
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl A') hcolP))
    have hbot := vertical_bottom
      (upperPart p' k' r' one (mul p' N' N' one L' (mul p' N' N' one A' (colVec p' N' B' c))))
      (lowerPart p' k' r' one (mul p' N' N' one L' (mul p' N' N' one A' (colVec p' N' B' c))))
      h1 hsp hi one_lt_one
    have hvp := vertical_parts h1 hsp (mul_lt N' N' one L' (mul p' N' N' one A' (colVec p' N' B' c)) h1)
    exact he1.eqTrans (he2.eqTrans ((entry_congr_mat hvp.eqSymm).eqTrans
      (hbot.eqTrans ((entry_congr_mat hlow).eqTrans entry_zero_mat))))
  · intro hzero
    refine preservesSubspace_of_cols hp hW hB hfB hspan ?_
    unfold colsInSubspace
    ipra_enter [hc] with [hp, h1, hsp, hB, hfB, hspan, hP_eq, hb, hzero]
      using [subst_inst2, subst_colVec, subst_mul]
    let p' := Syn.shift p
    let N' := Syn.shift N
    let k' := Syn.shift k
    let r' := Syn.shift r
    let B' := Syn.shift B
    let C' := Syn.shift C
    let P' := Syn.shift P
    let L' := Syn.shift L
    let A' := Syn.shift A
    let z' := Syn.shift z
    let c : PTm (n + 1) := var 0
    have hcN : _ ⊢[PRAAx] lt c N' := lt_of_lt_of_le hc (le_congr (.eqRefl k') hsp.eqSymm (le_add_right k' r'))
    have hcolAB : _ ⊢[PRAAx] colVec p' N' (mul p' N' N' k' A' B') c ≐
        mul p' N' N' one A' (colVec p' N' P' c) :=
      (colVec_mul_eq h1 hc).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl A')
          ((colVec_congr_mat (p := p') (N := N') (j := c) hP_eq).eqTrans (col_horizontal_eq_left h1 hc)).eqSymm)
    refine (coord_lower_zero_iff hp hsp hB hfB hspan hP_eq hb (colVec_lt p' N' _ c h1)).mpr ?_
    refine (col_eq_zero_iff h1 (lowerPart_lt k' r' one _ h1)).mpr ?_
    ipra_enter [hi] with [hp, h1, hsp, hc, hcN, hcolAB, hzero] using [subst_entry]
    let p'' := Syn.shift p'
    let N'' := Syn.shift N'
    let k'' := Syn.shift k'
    let r'' := Syn.shift r'
    let B'' := Syn.shift B'
    let P'' := Syn.shift P'
    let L'' := Syn.shift L'
    let A'' := Syn.shift A'
    let c' := Syn.shift c
    let i : PTm (n + 2) := var 0
    have hkiN : _ ⊢[PRAAx] lt (k'' + i) N'' := lt_congr (.eqRefl _) hsp.eqSymm (Order.add_lt_add_left k'' hi)
    have hvp := vertical_parts h1 hsp (mul_lt N'' N'' one L'' (colVec p'' N'' (mul p'' N'' N'' k'' A'' B'') c') h1)
    have hbot := vertical_bottom
      (upperPart p'' k'' r'' one (mul p'' N'' N'' one L'' (colVec p'' N'' (mul p'' N'' N'' k'' A'' B'') c')))
      (lowerPart p'' k'' r'' one (mul p'' N'' N'' one L'' (colVec p'' N'' (mul p'' N'' N'' k'' A'' B'') c')))
      h1 hsp hi one_lt_one
    have hq1 := Prf.allE c' hzero
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry, subst_conjugate, subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.up_zero, up_one_local,
      subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq1
    have hq2 := Prf.allE i (hq1.impE hc)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_conjugate, subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero] at hq2
    have hcent := (entry_conjugate_eq (P := P'') (L := L'') (A := A'') h1 hkiN hcN).eqSymm.eqTrans (hq2.impE hi)
    have hmat := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p'' N'' N'' one (.eqRefl L'') hcolAB
    exact hbot.eqSymm.eqTrans ((entry_congr_mat hvp).eqTrans ((entry_congr_mat hmat).eqTrans hcent))

/-- Block-triangular matrix form under a basis `P = [B | C]` adapted to an `A`-invariant subspace `W`:
`conjugate p N L P A = triangular p N k r D X T` for explicit diagonal/off-diagonal blocks. -/
theorem conjugate_eq_triangular_of_preserves {W : PTm 2} {p N k r B C P L A z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hsp : Γ ⊢[PRAAx] N ≐ k + r)
    (hB : Γ ⊢[PRAAx] lt B (size p N k))
    (hfB : Γ ⊢[PRAAx] frameTest p N k B ≐ one)
    (hB_cols : Γ ⊢[PRAAx] colsInSubspace W p N k B z)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N k B z)
    (hP_eq : Γ ⊢[PRAAx] P ≐ horizontal p N k B C)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hpres : Γ ⊢[PRAAx] preservesSubspace W p N A z) :
    ∃ D X T : PTm n,
      (Γ ⊢[PRAAx] lt D (size p k k)) ∧
      (Γ ⊢[PRAAx] lt X (size p k r)) ∧
      (Γ ⊢[PRAAx] lt T (size p r r)) ∧
      (Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N k r D X T) := by
  have h1 := le_trans Common.one_le_two hp
  let M := conjugate p N L P A
  have hM_lt : Γ ⊢[PRAAx] lt M (size p N N) :=
    mul_lt N N N (mul p N N N L A) P h1
  have hhp := horizontal_parts h1 hsp hM_lt
  let M₁ := rem M (size p N k)
  let M₂ := quo M (size p N k)
  let D := upperPart p k r k M₁
  let Z := lowerPart p k r k M₁
  let X := upperPart p k r r M₂
  let T := lowerPart p k r r M₂
  have hlow := (preservesSubspace_iff_conjugate_lower_zero hp hW hsp hB hfB hB_cols hspan hP_eq hb).mp hpres
  have hZ0 : Γ ⊢[PRAAx] Z ≐ zero := by
    refine ext h1 (lowerPart_lt k r k M₁ h1) (zero_lt r k h1) ?_
    unfold agree sameColumn
    ipra_enter [hc, hi] with [h1, hsp, hlow] using [subst_entry, subst_rem_local, subst_size]
    let p' := Syn.shift (Syn.shift p)
    let N' := Syn.shift (Syn.shift N)
    let k' := Syn.shift (Syn.shift k)
    let r' := Syn.shift (Syn.shift r)
    let M' := Syn.shift (Syn.shift M)
    let M₁' := rem M' (size p' N' k')
    let c : PTm (n + 2) := var 1
    let i : PTm (n + 2) := var 0
    have hkiN : _ ⊢[PRAAx] lt (k' + i) N' := lt_congr (.eqRefl _) hsp.eqSymm (Order.add_lt_add_left k' hi)
    have hvp := vertical_parts h1 hsp (div_mod_at (x := M') (Common.pos_of_one_le (zero_lt N' k' h1))).andE₂
    have hbot := vertical_bottom (upperPart p' k' r' k' M₁') (lowerPart p' k' r' k' M₁') h1 hsp hi hc
    have hcolM₁ := LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix (d := k') M' (pw_one_le h1 N') hc
    have hM₁_entry := (entry_colVec_eq (M := M₁') (c := c) h1 hkiN).eqSymm.eqTrans
      ((entry_congr_mat hcolM₁).eqTrans (entry_colVec_eq (M := M') (c := c) h1 hkiN))
    have hq1 := Prf.allE c hlow
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry, subst_conjugate, subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.up_zero, up_one_local,
      subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero] at hq1
    have hq2 := Prf.allE i (hq1.impE hc)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_conjugate, subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero] at hq2
    have hM'_eq : M' = conjugate (Syn.shift (Syn.shift p)) N'
        (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift A)) := by
      simp only [M', M, N', Syn.shift, subst_conjugate]
    have hM₁_entry' := hM₁_entry
    rw [hM'_eq] at hM₁_entry'
    have hZ'_eq : Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Z) = lowerPart p' k' r' k' M₁' := by
      simp only [Z, M₁, M₁', M', M, p', k', r', N', Syn.shift,
        LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.subst_lowerPart,
        subst_rem_local, subst_size]
    rw [hZ'_eq]
    exact hbot.eqSymm.eqTrans ((entry_congr_mat hvp).eqTrans
      (hM₁_entry'.eqTrans ((hq2.impE hi).eqTrans
        (entry_zero_mat
          (p := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p))
          (N := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) r))
          (i := var 0) (j := var 1)).eqSymm)))
  refine ⟨D, X, T, upperPart_lt k r k M₁ h1, upperPart_lt k r r M₂ h1, lowerPart_lt k r r M₂ h1, ?_⟩
  unfold triangular
  have h1_eq : Γ ⊢[PRAAx] M₁ ≐ vertical p k r k D zero :=
    (vertical_parts h1 hsp hhp.andE₁).eqSymm.eqTrans (vertical_eq p k r k (.eqRefl D) hZ0)
  have h2_eq : Γ ⊢[PRAAx] M₂ ≐ vertical p k r r X T :=
    (vertical_parts h1 hsp hhp.andE₂.andE₁).eqSymm
  exact hhp.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p N k h1_eq h2_eq)

-- ============================================================================
-- Section 2: Finite flags & constructive adapted basis in GL_N(𝔽_p)
-- ============================================================================

/-- Predicate asserting that `F` defines a complete flag `0 = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_s = 𝔽_p^N`. -/
def isFlag (F : PTm 2) (p N s z : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift s) ⟶
    isSubspace F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift z))) ⋏
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    subOf F F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift z))
      (pairT (succ (var 0)) (Syn.shift z))) ⋏
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    neg (inst2 F (var 0) (pairT zero (Syn.shift z)) ≐ zero) ⟶ var 0 ≐ zero) ⋏
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    neg (inst2 F (var 0) (pairT (Syn.shift s) (Syn.shift z)) ≐ zero))

@[simp] theorem subst_isFlag {r : ℕ} (σ : Fin n → PTm r) (F : PTm 2) (p N s z : PTm n) :
    (isFlag F p N s z).subst σ =
      isFlag F (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ s) (Syn.subst σ z) := by
  simp only [isFlag, Fm.subst_and, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_le, subst_lt, subst_size, subst_inst2, subst_isSubspace, subst_subOf, subst_pairT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.subst_up_shift]
  rfl

theorem isFlag_subspace {F : PTm 2} {p N s z j : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z) (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] isSubspace F p N (pairT j z) := by
  have ha := Prf.allE j hF.andE₁
  simp only [Fm.subst_imp, subst_le, subst_isSubspace, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hj

theorem isFlag_step {F : PTm 2} {p N s z j : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] subOf F F p N (pairT j z) (pairT (succ j) z) := by
  have ha := Prf.allE j hF.andE₂.andE₁
  simp only [Fm.subst_imp, subst_lt, subst_subOf, subst_pairT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hj

theorem isFlag_zero {F : PTm 2} {p N s z v : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 F v (pairT zero z) ≐ zero)) :
    Γ ⊢[PRAAx] v ≐ zero := by
  have ha := Prf.allE v hF.andE₂.andE₂.andE₁
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
    subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at ha
  exact (ha.impE hv).impE hmem

theorem isFlag_top {F : PTm 2} {p N s z v : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    Γ ⊢[PRAAx] neg (inst2 F v (pairT s z) ≐ zero) := by
  have ha := Prf.allE v hF.andE₂.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
    subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at ha
  exact ha.impE hv

private theorem isFlag_le_qf {F : PTm 2} {p N s z i v k : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 F v (pairT i z) ≐ zero)) :
    Γ ⊢[PRAAx] le (i + k) s ⟶ neg (inst2 F v (pairT (i + k) z) ≐ zero) := by
  ipra_induct k using [subst_le, subst_add, subst_inst2, subst_pairT]
  · refine .impI ?_
    ipra_rw [add_zero i] using [subst_inst2, subst_pairT]
    exact hmem.wk
  · ipra_step [ih] with [hF, hv] using [subst_le, subst_add, subst_inst2, subst_pairT]
    let s' := Syn.shift s
    let i' := Syn.shift i
    let k' : PTm (n + 1) := var 0
    refine .impI ?_
    have hcur := ih.wk.impE (le_of_lt (lt_of_add_succ_le Prf.hyp0))
    have hnext := subOf_at (isFlag_step hF.wk (lt_of_add_succ_le Prf.hyp0)) hv.wk hcur
    ipra_rw [add_succ i' k'] using [subst_inst2, subst_pairT]
    exact hnext

theorem isFlag_le {F : PTm 2} {p N s z i j : PTm n}
    (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hij : Γ ⊢[PRAAx] le i j) (hjs : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] subOf F F p N (pairT i z) (pairT j z) := by
  unfold subOf
  ipra_enter [hv, hmem] with [hF, hij, hjs] using [subst_size, subst_inst2, subst_pairT]
  have hres := (isFlag_le_qf (k := monus (Syn.shift j) (Syn.shift i)) hF hv hmem).impE
    (le_congr (eq_add_of_le hij) (.eqRefl (Syn.shift s)) hjs)
  ipra_rw [(eq_add_of_le hij).eqSymm] at hres using [subst_inst2, subst_pairT]
  exact hres

theorem isFlag_dim_zero {F : PTm 2} {p N s z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    Γ ⊢[PRAAx] subspaceDim F p N (pairT zero z) ≐ zero := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have b0 := subspaceBasis_spec hp (isFlag_subspace hF (zero_le s))
  have hft0 := frameTest_zero p N h1
  have hsp0 : Γ ⊢[PRAAx] spansSubspace F p N zero zero (pairT zero z) := by
    unfold spansSubspace
    ipra_enter [hv] with [hp, h1, hF, hft0] using [subst_size, subst_inst2, subst_inFrameSpan, subst_pairT]
    refine .andI (.impI ?_) (.impI ?_)
    · have hv0 := isFlag_zero hF.wk hv.wk Prf.hyp0
      exact (inFrameSpan_iff_coord hp.andE₁.wk (zero_lt _ zero h1.wk) hft0.wk hv.wk).mpr
        ⟨zero, zero_lt zero one h1.wk,
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero _ _ one _ h1.wk).eqTrans hv0.eqSymm⟩
    · obtain ⟨c, _, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁.wk (zero_lt _ zero h1.wk) hft0.wk hv.wk).mp Prf.hyp0
      have hv0 : _ ⊢[PRAAx] var 0 ≐ zero :=
        hmc.eqSymm.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.zero_mul_matrix _ _ one _ h1.wk)
      exact .impI ((isSubspace_zero (isFlag_subspace hF.wk (zero_le _))).wk.impE
        ((congrInst2 F hv0.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))
  exact frame_dim_eq_of_spansSubspace hp.andE₁
    b0.andE₂.andE₁ b0.andE₂.andE₂.andE₁ b0.andE₂.andE₂.andE₂.andE₂
    (zero_lt N zero h1) hft0 hsp0

theorem isFlag_dim_top {F : PTm 2} {p N s z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    Γ ⊢[PRAAx] subspaceDim F p N (pairT s z) ≐ N := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have bs := subspaceBasis_spec hp (isFlag_subspace hF (le_refl s))
  have hftN := frameTest_of (unit_lt N h1) (unit_mul hp.andE₁ (unit_lt N h1))
  have hres : Γ ⊢[PRAAx] frameResidual p N N (unit p N) ≐ zero :=
    (basisChange_of_full_frame hp.andE₁ (unit_lt N h1) hftN).andE₂
  have hspN : Γ ⊢[PRAAx] spansSubspace F p N N (unit p N) (pairT s z) := by
    unfold spansSubspace
    ipra_enter [hv] with [h1, hF, hres] using [subst_size, subst_inst2, subst_inFrameSpan, subst_pairT, subst_unit]
    refine .andI (.impI ?_) (.impI ?_)
    · exact .andI hv.wk ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq _ _ _ one hres.wk (.eqRefl _)).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.zero_mul_matrix _ _ one _ h1.wk))
    · exact isFlag_top hF.wk hv.wk
  exact frame_dim_eq_of_spansSubspace hp.andE₁
    bs.andE₂.andE₁ bs.andE₂.andE₂.andE₁ bs.andE₂.andE₂.andE₂.andE₂
    (unit_lt N h1) hftN hspN

/-- Predicate: `A` preserves every level `F_j` (`0 ≤ j ≤ s`) of a flag `F`. -/
def preservesFlag (F : PTm 2) (p N s A z : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift s) ⟶
    preservesSubspace F (Syn.shift p) (Syn.shift N) (Syn.shift A) (pairT (var 0) (Syn.shift z)))

@[simp] theorem subst_preservesFlag {r : ℕ} (σ : Fin n → PTm r)
    (F : PTm 2) (p N s A z : PTm n) :
    (preservesFlag F p N s A z).subst σ =
      preservesFlag F (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ s)
        (Syn.subst σ A) (Syn.subst σ z) := by
  simp only [preservesFlag, Fm.subst_all, Fm.subst_imp, subst_le, subst_preservesSubspace,
    subst_pairT, Syn.subst_var, Syn.subst_up_shift]
  rfl

theorem preservesFlag_at {F : PTm 2} {p N s A z j : PTm n}
    (h : Γ ⊢[PRAAx] preservesFlag F p N s A z) (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] preservesSubspace F p N A (pairT j z) := by
  have ha := Prf.allE j h
  simp only [Fm.subst_imp, subst_le, subst_preservesSubspace, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hj

/-! ### Constructive adapted basis for a finite flag -/

private def flagBasisStep (F : PTm 2) : PTm 3 :=
  let param := var 2
  let p := fstT param
  let N := fstT (sndT param)
  let z := sndT (sndT param)
  let j := var 0
  let st := var 1
  extendFrameIn F p N (fstT st) (sndT st) (pairT (succ j) z)

/-- Constructive greedy adapted basis frame for `F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_t`. -/
def flagBasisIter (F : PTm 2) (p N z t : PTm n) : PTm n :=
  ap2 (rec2 (pairT zero zero) (flagBasisStep F)) t (pairT p (pairT N z))

ipra_subst flagBasisIter

private theorem flagBasisIter_congr {F : PTm 2} {p N z t₁ t₂ : PTm n}
    (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] flagBasisIter F p N z t₁ ≐ flagBasisIter F p N z t₂ := by
  ipra_rw [h] using [subst_flagBasisIter]

private theorem flagBasisIter_zero (F : PTm 2) (p N z : PTm n) :
    Γ ⊢[PRAAx] flagBasisIter F p N z zero ≐ pairT zero zero := by
  unfold flagBasisIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [subst_pairT, ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

private theorem flagBasisIter_succ (F : PTm 2) (p N z t : PTm n) :
    Γ ⊢[PRAAx] flagBasisIter F p N z (succ t) ≐
      extendFrameIn F p N (fstT (flagBasisIter F p N z t)) (sndT (flagBasisIter F p N z t))
        (pairT (succ t) z) := by
  unfold flagBasisIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [flagBasisStep, subst_extendFrameIn, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ConciseIPRA.PTm.subst_succ]
  let param := pairT p (pairT N z)
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT param ≐ pairT N z := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT param) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT param) ≐ z := (snd_congr h1).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hz] using [subst_extendFrameIn, subst_pairT]

private def colsInBody (W : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let M := fstT (sndT (sndT a))
  let z := sndT (sndT (sndT a))
  inst2 W (colVec p N M (var 0)) z

private def colsInData (p N M z : PTm n) : PTm n := pairT (pairT p (pairT N (pairT M z))) zero

ipra_subst colsInData

private def colsInAllB (W : PTm 2) (p N d M z : PTm n) : PTm n :=
  allB (colsInBody W) d (colsInData p N M z)

ipra_subst colsInAllB [allB, subst_colsInData]

private theorem colsInBody_at (W : PTm 2) (p N M z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colsInBody W) j (colsInData p N M z) ≐
      inst2 W (colVec p N M j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, colsInData p N M z] (colsInBody W) ≐ _
  simp only [colsInBody, colsInData, subst_inst2, subst_colVec, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let a := fstT (pairT (pairT p (pairT N (pairT M z))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT M z)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT M z) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT M z := (snd_congr h1).eqTrans (snd_pair _ _)
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ M := (fst_congr h2).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ z := (snd_congr h2).eqTrans (snd_pair _ _)
  refine congrInst2 W ?_ hz
  ipra_rw [hp, hN, hM] using [subst_colVec]

private theorem colsInAllB_iff (W : PTm 2) (p N d M z : PTm n) :
    (Γ ⊢[PRAAx] colsInAllB W p N d M z ≐ one) ↔
    (Γ ⊢[PRAAx] colsInSubspace W p N d M z) := by
  constructor
  · intro h
    unfold colsInSubspace
    ipra_enter [hj] with [h] using [subst_inst2, subst_colVec]
    have hb := all_elim (colsInBody W) h hj
    exact .impI (hb.wk.impE ((colsInBody_at W _ _ _ _ _).wk.eqTrans .hyp0))
  · intro h
    refine all_intro (colsInBody W) ?_
    ipra_enter [hj] with [h] using [subst_colsInData]
    have hm := colsInSubspace_at h hj
    exact .impI (hm.wk.impE ((colsInBody_at W _ _ _ _ _).wk.eqSymm.eqTrans .hyp0))

private theorem prefix_rem_iter {F : PTm 2} {p N s z j : PTm n}
    (hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))
        (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (succ (var 0)))) ⋏
      (rem (sndT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (succ (var 0))))
          (size (Syn.shift p) (Syn.shift N)
            (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))) ≐
        sndT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))))
    (h1 : Γ ⊢[PRAAx] le one p)
    (hMj : Γ ⊢[PRAAx] lt (sndT (flagBasisIter F p N z j))
      (size p N (fstT (flagBasisIter F p N z j))))
    (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N z j)) (fstT (flagBasisIter F p N z s)) ⋏
      (rem (sndT (flagBasisIter F p N z s)) (size p N (fstT (flagBasisIter F p N z j))) ≐
        sndT (flagBasisIter F p N z j)) := by
  have hall : ∀ k : PTm n, Γ ⊢[PRAAx] le (j + k) s ⟶
      le (fstT (flagBasisIter F p N z j)) (fstT (flagBasisIter F p N z (j + k))) ⋏
      (rem (sndT (flagBasisIter F p N z (j + k))) (size p N (fstT (flagBasisIter F p N z j))) ≐
        sndT (flagBasisIter F p N z j)) := fun k => by
    ipra_induct k using [subst_le, subst_add, subst_flagBasisIter, subst_fstT, subst_sndT, subst_size]
    · refine .impI ?_
      ipra_rw [add_zero j] using [subst_flagBasisIter, subst_fstT, subst_sndT, subst_size]
      exact .andI (le_refl _) (rem_of_lt (Common.pos_of_one_le (zero_lt N _ h1.wk)) hMj.wk)
    · ipra_step [ih] with [hstep]
        using [subst_le, subst_add, subst_flagBasisIter, subst_fstT, subst_sndT, subst_size]
      let s' := Syn.shift s
      let j' := Syn.shift j
      let k' : PTm (n + 1) := var 0
      refine .impI ?_
      have hprev := ih.wk.impE (le_of_lt (lt_of_add_succ_le Prf.hyp0))
      have hq := Prf.allE (j' + k') (hstep.wk (ψ := le (j' + succ k') s'))
      simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le, subst_flagBasisIter,
        subst_fstT, subst_sndT, subst_size, subst_rem_local, ConciseIPRA.PTm.subst_succ,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
      have hst := hq.impE (lt_of_add_succ_le Prf.hyp0)
      have hle_new := le_trans hprev.andE₁ hst.andE₁
      have hrem_new := (rem_rem_size hprev.andE₁).eqSymm.eqTrans
        ((congrAp2 remF hst.andE₂ (.eqRefl _)).eqTrans hprev.andE₂)
      exact .andI (le_congr (.eqRefl _) (fst_congr (flagBasisIter_congr (add_succ j' k'))).eqSymm hle_new)
        ((congrAp2 remF (snd_congr (flagBasisIter_congr (add_succ j' k'))) (.eqRefl _)).eqTrans hrem_new)
  have h1s := (hall (monus s j)).impE (le_congr (eq_add_of_le hj) (.eqRefl s) (le_refl s))
  have hiter := flagBasisIter_congr (F := F) (p := p) (N := N) (z := z) (eq_add_of_le hj).eqSymm
  exact .andI (le_congr (.eqRefl _) (fst_congr hiter) h1s.andE₁)
    ((congrAp2 remF (snd_congr hiter.eqSymm) (.eqRefl _)).eqTrans h1s.andE₂)

private theorem flagBasis_step_info {F : PTm 2} {p N z t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hFt : Γ ⊢[PRAAx] isSubspace F p N (pairT (succ t) z))
    (hsub : Γ ⊢[PRAAx] subOf F F p N (pairT t z) (pairT (succ t) z))
    (hMt : Γ ⊢[PRAAx] lt (sndT (flagBasisIter F p N z t))
      (size p N (fstT (flagBasisIter F p N z t))))
    (hft : Γ ⊢[PRAAx] frameTest p N (fstT (flagBasisIter F p N z t))
      (sndT (flagBasisIter F p N z t)) ≐ one)
    (hcols : Γ ⊢[PRAAx] colsInSubspace F p N (fstT (flagBasisIter F p N z t))
      (sndT (flagBasisIter F p N z t)) (pairT t z)) :
    Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N z t)) (fstT (flagBasisIter F p N z (succ t))) ⋏
      (rem (sndT (flagBasisIter F p N z (succ t))) (size p N (fstT (flagBasisIter F p N z t))) ≐
        sndT (flagBasisIter F p N z t)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hcols_next := colsInSubspace_of_subOf h1 hsub hcols
  have hext := extendFrameIn_spec hp hFt hMt hft hcols_next
  have hst_eq := flagBasisIter_succ (Γ := Γ) F p N z t
  exact .andI (le_congr (.eqRefl _) (fst_congr hst_eq).eqSymm hext.andE₁)
    ((congrAp2 remF (snd_congr hst_eq) (.eqRefl _)).eqTrans hext.andE₂.andE₂.andE₂.andE₂.andE₁)

private theorem flagBasis_qf_inv {F : PTm 2} {p N s z j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hj : Γ ⊢[PRAAx] le j s) :
    Γ ⊢[PRAAx] lt (sndT (flagBasisIter F p N z j)) (size p N (fstT (flagBasisIter F p N z j))) ⋏
      (frameTest p N (fstT (flagBasisIter F p N z j)) (sndT (flagBasisIter F p N z j)) ≐ one) ⋏
      (colsInAllB F p N (fstT (flagBasisIter F p N z j)) (sndT (flagBasisIter F p N z j)) (pairT j z) ≐ one) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hstep_all : Γ ⊢[PRAAx] le j s ⟶
      lt (sndT (flagBasisIter F p N z j)) (size p N (fstT (flagBasisIter F p N z j))) ⋏
      (frameTest p N (fstT (flagBasisIter F p N z j)) (sndT (flagBasisIter F p N z j)) ≐ one) ⋏
      (colsInAllB F p N (fstT (flagBasisIter F p N z j)) (sndT (flagBasisIter F p N z j)) (pairT j z) ≐ one) := by
    ipra_induct j using [subst_le, subst_flagBasisIter, subst_fstT, subst_sndT,
      subst_size, subst_frameTest, subst_colsInAllB, subst_pairT]
    · refine .impI ?_
      have hs0 := flagBasisIter_zero (Γ := Γ) F p N z
      have hd0 := (fst_congr hs0).eqTrans (fst_pair zero zero)
      have hM0 := (snd_congr hs0).eqTrans (snd_pair zero zero)
      have hc0 := (colsInAllB_iff (Γ := Γ) F p N zero zero (pairT zero z)).mpr (colsInSubspace_zero F p N zero (pairT zero z))
      have hc0' : Γ ⊢[PRAAx] colsInAllB F p N (fstT (flagBasisIter F p N z zero))
          (sndT (flagBasisIter F p N z zero)) (pairT zero z) ≐ one := by
        ipra_rw [hd0, hM0] using [subst_colsInAllB]
        exact hc0
      exact .andI (lt_congr hM0.eqSymm.wk (size_congr_k hd0.eqSymm.wk) (zero_lt N zero h1.wk))
        (.andI ((frameTest_congr_both hd0 hM0).eqTrans (frameTest_zero p N h1)).wk hc0'.wk)
    · ipra_step [ih] with [hp, h1, hF]
        using [subst_le, subst_flagBasisIter, subst_fstT, subst_sndT,
          subst_size, subst_frameTest, subst_colsInAllB, subst_pairT]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let z' := Syn.shift z
      let t : PTm (n + 1) := var 0
      refine .impI ?_
      have hprev := ih.wk.impE (le_of_lt Prf.hyp0)
      have hcols_t := (colsInAllB_iff F p' N' _ _ (pairT t z')).mp hprev.andE₂.andE₂
      have hcols_next := colsInSubspace_of_subOf h1.wk (isFlag_step hF.wk Prf.hyp0) hcols_t
      have hext := extendFrameIn_spec hp.wk (isFlag_subspace hF.wk Prf.hyp0)
        hprev.andE₁ hprev.andE₂.andE₁ hcols_next
      have hst_eq := flagBasisIter_succ
        (Γ := le (succ t) (Syn.shift s) ::
          (le t (Syn.shift s) ⟶
            lt (sndT (flagBasisIter F p' N' z' t)) (size p' N' (fstT (flagBasisIter F p' N' z' t))) ⋏
            (frameTest p' N' (fstT (flagBasisIter F p' N' z' t)) (sndT (flagBasisIter F p' N' z' t)) ≐ one) ⋏
            (colsInAllB F p' N' (fstT (flagBasisIter F p' N' z' t)) (sndT (flagBasisIter F p' N' z' t)) (pairT t z') ≐ one)) ::
          List.map Fm.shift Γ)
        F p' N' z' t
      have hd_eq := fst_congr hst_eq
      have hM_eq := snd_congr hst_eq
      have hcols_s := (colsInAllB_iff F p' N' _ _ (pairT (succ t) z')).mpr
        (colsInSubspace_congr hd_eq.eqSymm hM_eq.eqSymm hext.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁)
      exact .andI (lt_congr hM_eq.eqSymm (size_congr_k hd_eq.eqSymm) hext.andE₂.andE₂.andE₁)
        (.andI ((frameTest_congr_both hd_eq hM_eq).eqTrans hext.andE₂.andE₂.andE₂.andE₁) hcols_s)
  exact hstep_all.impE hj

private theorem flagBasis_inv {F : PTm 2} {p N s z j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hj : Γ ⊢[PRAAx] le j s) :
    let st := flagBasisIter F p N z j
    let d := fstT st
    let M := sndT st
    Γ ⊢[PRAAx] (d ≐ subspaceDim F p N (pairT j z)) ⋏
      lt M (size p N d) ⋏ (frameTest p N d M ≐ one) ⋏
      colsInSubspace F p N d M (pairT j z) ⋏
      spansSubspace F p N d M (pairT j z) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hqf := flagBasis_qf_inv hp hF hj
  have hcols := (colsInAllB_iff F p N _ _ (pairT j z)).mp hqf.andE₂.andE₂
  refine .andI ?_ (.andI hqf.andE₁ (.andI hqf.andE₂.andE₁ (.andI hcols ?_)))
  · ipra_cases (zero_or_succ j) as [hj0, hjs] with [hp, h1, hF, hj, hqf]
    · have hs0 := flagBasisIter_zero (Γ := (j ≐ zero) :: Γ) F p N z
      have hd0 := (fst_congr hs0).eqTrans (fst_pair zero zero)
      have hiter := flagBasisIter_congr (F := F) (p := p) (N := N) (z := z) hj0
      have hdim0 : ((j ≐ zero) :: Γ) ⊢[PRAAx] subspaceDim F p N (pairT j z) ≐ zero := by
        ipra_rw [hj0] using [subst_subspaceDim, subst_pairT]
        exact isFlag_dim_zero hp hF
      exact (fst_congr hiter).eqTrans (hd0.eqTrans hdim0.eqSymm)
    · have hlt_s : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] lt (pred j) s :=
        lt_of_lt_of_le (le_refl (succ (pred j))) (le_congr hjs (.eqRefl s) hj)
      have hprev := flagBasis_qf_inv hp hF (le_of_lt hlt_s)
      have hcols_t := (colsInAllB_iff F p N _ _ (pairT (pred j) z)).mp hprev.andE₂.andE₂
      have hcols_next := colsInSubspace_of_subOf h1 (isFlag_step hF hlt_s) hcols_t
      have hext := extendFrameIn_spec hp (isFlag_subspace hF hlt_s) hprev.andE₁ hprev.andE₂.andE₁ hcols_next
      have hst_eq := flagBasisIter_succ (Γ := (j ≐ succ (pred j)) :: Γ) F p N z (pred j)
      have b_next := subspaceBasis_spec hp (isFlag_subspace hF hlt_s)
      have hd_dim := frame_dim_eq_of_spansSubspace hp.andE₁
        hext.andE₂.andE₂.andE₁ hext.andE₂.andE₂.andE₂.andE₁ hext.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
        b_next.andE₂.andE₁ b_next.andE₂.andE₂.andE₁ b_next.andE₂.andE₂.andE₂.andE₂
      have hiter := flagBasisIter_congr (F := F) (p := p) (N := N) (z := z) hjs
      have hdim_s : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] subspaceDim F p N (pairT (succ (pred j)) z) ≐ subspaceDim F p N (pairT j z) := by
        ipra_rw [hjs.eqSymm] using [subst_subspaceDim, subst_pairT]
      exact (fst_congr hiter).eqTrans ((fst_congr hst_eq).eqTrans (hd_dim.eqTrans hdim_s))
  · ipra_cases (zero_or_succ j) as [hj0, hjs] with [hp, h1, hF, hj, hqf]
    · have hs0 := flagBasisIter_zero (Γ := (j ≐ zero) :: Γ) F p N z
      have hd0 := (fst_congr hs0).eqTrans (fst_pair zero zero)
      have hM0 := (snd_congr hs0).eqTrans (snd_pair zero zero)
      have b0 := subspaceBasis_spec hp (isFlag_subspace hF (zero_le s))
      have hdz := isFlag_dim_zero hp hF
      have hBz := eq_zero_of_lt_one (lt_congr (.eqRefl _) ((size_congr_k hdz).eqTrans (size_zero_eq_one p N)) b0.andE₂.andE₁)
      have hsp0 := spansSubspace_congr (hd0.eqSymm) (hM0.eqSymm) (spansSubspace_congr hdz hBz b0.andE₂.andE₂.andE₂.andE₂)
      ipra_rw [hj0] using [subst_flagBasisIter, subst_fstT, subst_sndT, subst_spansSubspace, subst_pairT]
      exact hsp0
    · have hlt_s : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] lt (pred j) s :=
        lt_of_lt_of_le (le_refl (succ (pred j))) (le_congr hjs (.eqRefl s) hj)
      have hprev := flagBasis_qf_inv hp hF (le_of_lt hlt_s)
      have hcols_t := (colsInAllB_iff F p N _ _ (pairT (pred j) z)).mp hprev.andE₂.andE₂
      have hcols_next := colsInSubspace_of_subOf h1 (isFlag_step hF hlt_s) hcols_t
      have hext := extendFrameIn_spec hp (isFlag_subspace hF hlt_s) hprev.andE₁ hprev.andE₂.andE₁ hcols_next
      have hst_eq := flagBasisIter_succ (Γ := (j ≐ succ (pred j)) :: Γ) F p N z (pred j)
      ipra_rw [hjs] using [subst_spansSubspace, subst_pairT]
      exact spansSubspace_congr (fst_congr hst_eq).eqSymm (snd_congr hst_eq).eqSymm
        hext.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

/-- Full specification of the constructive adapted flag basis: at every `j ≤ s`,
`M_j = sndT (flagBasisIter F p N z j)` is a split frame of width
`d_j = subspaceDim F p N (pairT j z)` spanning `F_j`, nested with `rem M_{j+1} (size p N d_j) = M_j`,
and at `j = s` gives a full `N × N` invertible basis change `basisChange p N M_s (frameInverse p N N M_s)`. -/
theorem flagBasis_spec {F : PTm 2} {p N s z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    let st_s := flagBasisIter F p N z s
    let M_s := sndT st_s
    Γ ⊢[PRAAx] (fstT st_s ≐ N) ⋏
      basisChange p N M_s (frameInverse p N N M_s) ⋏
      Fm.all (le (var 0) (Syn.shift s) ⟶
        let st := flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)
        let d := fstT st
        let M := sndT st
        (d ≐ subspaceDim F (Syn.shift p) (Syn.shift N) (pairT (var 0) (Syn.shift z))) ⋏
        lt M (size (Syn.shift p) (Syn.shift N) d) ⋏
        (frameTest (Syn.shift p) (Syn.shift N) d M ≐ one) ⋏
        colsInSubspace F (Syn.shift p) (Syn.shift N) d M (pairT (var 0) (Syn.shift z)) ⋏
        spansSubspace F (Syn.shift p) (Syn.shift N) d M (pairT (var 0) (Syn.shift z)) ⋏
        (rem (Syn.shift M_s) (size (Syn.shift p) (Syn.shift N) d) ≐ M)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hstep_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))
        (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (succ (var 0)))) ⋏
      (rem (sndT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (succ (var 0))))
          (size (Syn.shift p) (Syn.shift N)
            (fstT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))) ≐
        sndT (flagBasisIter F (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0)))) := by
    ipra_enter [ht] with [hp, h1, hF] using [subst_le, subst_lt, subst_flagBasisIter, subst_fstT, subst_sndT, subst_size]
    have hcur := flagBasis_inv hp hF (le_of_lt ht)
    exact flagBasis_step_info hp (isFlag_subspace hF ht) (isFlag_step hF ht)
      hcur.andE₂.andE₁ hcur.andE₂.andE₂.andE₁ hcur.andE₂.andE₂.andE₂.andE₁
  have htop := flagBasis_inv hp hF (le_refl s)
  have hds : Γ ⊢[PRAAx] fstT (flagBasisIter F p N z s) ≐ N :=
    htop.andE₁.eqTrans (isFlag_dim_top hp hF)
  have hMs_lt : Γ ⊢[PRAAx] lt (sndT (flagBasisIter F p N z s)) (size p N N) :=
    lt_congr (.eqRefl _) (size_congr_k hds) htop.andE₂.andE₁
  have hMs_ft : Γ ⊢[PRAAx] frameTest p N N (sndT (flagBasisIter F p N z s)) ≐ one :=
    (frameTest_congr_both hds.eqSymm (.eqRefl _)).eqTrans htop.andE₂.andE₂.andE₁
  have hbc := (basisChange_of_full_frame hp.andE₁ hMs_lt hMs_ft).andE₁
  refine .andI hds (.andI hbc ?_)
  ipra_enter [hj] with [hp, h1, hF, hstep_all] using [subst_le, subst_flagBasisIter, subst_fstT, subst_sndT,
    subst_subspaceDim, subst_size, subst_frameTest, subst_colsInSubspace, subst_spansSubspace, subst_pairT]
  have hcur := flagBasis_inv hp hF hj
  refine .andI hcur.andE₁ (.andI hcur.andE₂.andE₁ (.andI hcur.andE₂.andE₂.andE₁
    (.andI hcur.andE₂.andE₂.andE₂.andE₁ (.andI hcur.andE₂.andE₂.andE₂.andE₂ ?_))))
  simp only [subst_up_shift_raw] at hstep_all
  exact (prefix_rem_iter hstep_all h1 hcur.andE₂.andE₁ hj).andE₂

/-- Flag stabilizer block-triangularity: if `A` preserves every level `F_j` (`j ≤ s`)
of a flag `F`, then in the adapted flag basis `P` with inverse `L`, entry `(r, c)` of
`L * A * P` vanishes whenever `d_j ≤ r < N` and `c < d_j`. -/
theorem flag_stabilizer_entry_zero {F : PTm 2} {p N s A z j r c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z)
    (hpres : Γ ⊢[PRAAx] preservesFlag F p N s A z)
    (hj : Γ ⊢[PRAAx] le j s)
    (hr : Γ ⊢[PRAAx] le (fstT (flagBasisIter F p N z j)) r)
    (hrN : Γ ⊢[PRAAx] lt r N)
    (hc : Γ ⊢[PRAAx] lt c (fstT (flagBasisIter F p N z j))) :
    let P := sndT (flagBasisIter F p N z s)
    let L := frameInverse p N N P
    Γ ⊢[PRAAx] entry p N (conjugate p N L P A) r c ≐ zero := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have spec := flagBasis_spec hp hF
  let P := sndT (flagBasisIter F p N z s)
  let L := frameInverse p N N P
  let st_j := flagBasisIter F p N z j
  let d := fstT st_j
  let B := sndT st_j
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := spec.andE₂.andE₁
  have hj_spec := Prf.allE j spec.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
    subst_fstT, subst_sndT, subst_subspaceDim, subst_size, subst_frameTest, subst_colsInSubspace,
    subst_spansSubspace, subst_pairT, subst_rem_local, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hj_spec
  have hjs := hj_spec.impE hj
  have hd_leN : Γ ⊢[PRAAx] le d N := le_of_lt (lt_of_le_of_lt hr hrN)
  have hsp : Γ ⊢[PRAAx] N ≐ d + monus N d := eq_add_of_le hd_leN
  have hparts := horizontal_parts h1 hsp (hbc.andE₁)
  let C := quo P (size p N d)
  have hP_eq : Γ ⊢[PRAAx] P ≐ horizontal p N d B C :=
    hparts.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p N d hjs.andE₂.andE₂.andE₂.andE₂.andE₂ (.eqRefl C))
  have hlow := (preservesSubspace_iff_conjugate_lower_zero hp.andE₁
    (isFlag_subspace hF hj) hsp hjs.andE₂.andE₁ hjs.andE₂.andE₂.andE₁
    hjs.andE₂.andE₂.andE₂.andE₁ hjs.andE₂.andE₂.andE₂.andE₂.andE₁ hP_eq hbc).mp
    (preservesFlag_at hpres hj)
  have hi_lt : Γ ⊢[PRAAx] lt (monus r d) (monus N d) :=
    Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hr) hsp hrN)
  have hq1 := Prf.allE c hlow
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry, subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.up_zero, up_one_local,
    Syn.subst_up_shift, Syn.subst_inst_shift] at hq1
  have hq2 := Prf.allE (monus r d) (hq1.impE hc)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at hq2
  have he := hq2.impE hi_lt
  ipra_rw [(eq_add_of_le hr).eqSymm] at he using [subst_entry]
  exact he

/-- Exact characterization of the flag stabilizer in the adapted flag basis `P` with inverse `L`:
`A` preserves every level `F_j` (`j ≤ s`) iff every lower block entry `(r, c)` of `L * A * P`
with `d_j ≤ r < N` and `c < d_j` vanishes. -/
theorem flag_stabilizer_iff {F : PTm 2} {p N s A z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N s z) :
    let P := sndT (flagBasisIter F p N z s)
    let L := frameInverse p N N P
    (Γ ⊢[PRAAx] preservesFlag F p N s A z) ↔
    (Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift s) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        Fm.all (lt (var 0) (fstT (flagBasisIter F (Syn.shift (Syn.shift (Syn.shift p)))
            (Syn.shift (Syn.shift (Syn.shift N))) (Syn.shift (Syn.shift (Syn.shift z))) (var 2))) ⟶
          le (fstT (flagBasisIter F (Syn.shift (Syn.shift (Syn.shift p)))
            (Syn.shift (Syn.shift (Syn.shift N))) (Syn.shift (Syn.shift (Syn.shift z))) (var 2))) (var 1) ⟶
          entry (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
            (Syn.shift (Syn.shift (Syn.shift (conjugate p N L P A)))) (var 1) (var 0) ≐ zero)))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  constructor
  · intro hpres
    ipra_enter [hj, hrN, hc, hr] with [hp, hF, hpres]
      using [subst_le, subst_lt, subst_flagBasisIter, subst_fstT, subst_entry, subst_conjugate]
    exact flag_stabilizer_entry_zero hp hF hpres hj hr hrN hc
  · intro hvan
    unfold preservesFlag
    ipra_enter [hj] with [hp, h1, hF, hvan] using [subst_le, subst_preservesSubspace, subst_pairT]
    let p' := Syn.shift p
    let N' := Syn.shift N
    let s' := Syn.shift s
    let A' := Syn.shift A
    let z' := Syn.shift z
    let j : PTm (n + 1) := var 0
    have spec := flagBasis_spec hp hF
    let P' := sndT (flagBasisIter F p' N' z' s')
    let L' := frameInverse p' N' N' P'
    have hbc : _ ⊢[PRAAx] basisChange p' N' P' L' := spec.andE₂.andE₁
    have hj_spec := Prf.allE j spec.andE₂.andE₂
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
      subst_fstT, subst_sndT, subst_subspaceDim, subst_size, subst_frameTest, subst_colsInSubspace,
      subst_spansSubspace, subst_pairT, subst_rem_local, subst_one_local,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hj_spec
    have hjs := hj_spec.impE hj
    let d := fstT (flagBasisIter F p' N' z' j)
    let B := sndT (flagBasisIter F p' N' z' j)
    have hd_leN : _ ⊢[PRAAx] le d N' :=
      le_congr hjs.andE₁.eqSymm (isFlag_dim_top hp hF)
        (subspace_dim_le_of_subset hp (isFlag_subspace hF hj) (isFlag_subspace hF (le_refl s'))
          (isFlag_le hF hj (le_refl s')))
    have hsp : _ ⊢[PRAAx] N' ≐ d + monus N' d := eq_add_of_le hd_leN
    have hparts := horizontal_parts h1 hsp hbc.andE₁
    let C := quo P' (size p' N' d)
    have hP_eq : _ ⊢[PRAAx] P' ≐ horizontal p' N' d B C :=
      hparts.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p' N' d hjs.andE₂.andE₂.andE₂.andE₂.andE₂ (.eqRefl C))
    refine (preservesSubspace_iff_conjugate_lower_zero hp.andE₁
      (isFlag_subspace hF hj) hsp hjs.andE₂.andE₁ hjs.andE₂.andE₂.andE₁
      hjs.andE₂.andE₂.andE₂.andE₁ hjs.andE₂.andE₂.andE₂.andE₂.andE₁ hP_eq hbc).mpr ?_
    ipra_enter [hc, hi] with [hsp, hj, hvan] using [subst_entry, subst_conjugate, subst_add]
    let p'' := Syn.shift (Syn.shift p')
    let N'' := Syn.shift (Syn.shift N')
    let j'' := Syn.shift (Syn.shift j)
    let d'' := Syn.shift (Syn.shift d)
    let c : PTm (n + 3) := var 1
    let i : PTm (n + 3) := var 0
    have hrN : _ ⊢[PRAAx] lt (d'' + i) N'' := lt_congr (.eqRefl _) hsp.eqSymm (Order.add_lt_add_left d'' hi)
    have hq1 := Prf.allE j'' hvan
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
      subst_fstT, subst_sndT, subst_frameInverse, subst_entry, subst_conjugate, Syn.subst_var, Syn.inst_zero,
      Syn.up_zero, up_one_local, up_two_local,
      subst_up_shift_raw, subst_inst_shift_raw] at hq1
    have hq2 := Prf.allE (d'' + i) (hq1.impE hj)
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
      subst_fstT, subst_sndT, subst_frameInverse, subst_entry, subst_conjugate, Syn.subst_var, Syn.inst_zero,
      Syn.up_zero, Syn.subst_up_shift, subst_up_shift_raw, Syn.subst_inst_shift, subst_inst_shift_raw] at hq2
    have hq3 := Prf.allE c (hq2.impE hrN)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_flagBasisIter,
      subst_fstT, subst_sndT, subst_frameInverse, subst_entry, subst_conjugate, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero] at hq3
    have hd''_eq : d'' = fstT (flagBasisIter F
        (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p)))
        (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N)))
        (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z)))
        j'') := by
      simp only [d'', d, p', N', z', Syn.shift, subst_fstT, subst_flagBasisIter]
      rfl
    have hP'_eq : Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) P') =
        sndT (flagBasisIter F
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p)))
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N)))
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z)))
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s)))) := by
      simp only [P', p', N', z', s', Syn.shift, subst_sndT, subst_flagBasisIter]
    have hL'_eq : Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) L') =
        frameInverse
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p)))
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N)))
          (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N)))
          (sndT (flagBasisIter F
            (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p)))
            (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N)))
            (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z)))
            (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) s))))) := by
      simp only [L', P', p', N', z', s', Syn.shift, subst_frameInverse, subst_sndT, subst_flagBasisIter]
    rw [← hL'_eq, ← hP'_eq, ← hd''_eq] at hq3
    exact (hq3.impE hc).impE (le_add_right d'' i)

-- ============================================================================
-- Section 3: Concrete 2D two-flag common splitting in GL_N(𝔽_p)
-- ============================================================================

/-- Entrywise coordinate vanishing outside a frame span: if `P` is a full `N × N` basis
with inverse `L` (`basisChange p N P L`), `v < size p N one`, and `v` equals a linear
combination of columns whose indices satisfy `pred(c) ≠ 0`, then for every row `r < N`
with `pred(r) = 0`, entry `(r, zero)` of `L * v` vanishes. -/
theorem coord_vanish_outside_cols {p N P L v : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (u : PTm n) (hu : Γ ⊢[PRAAx] lt u (size p N one))
    (hPu : Γ ⊢[PRAAx] mul p N N one P u ≐ v)
    (r : PTm n)
    (hzero : Γ ⊢[PRAAx] entry p N u r zero ≐ zero) :
    Γ ⊢[PRAAx] entry p N (mul p N N one L v) r zero ≐ zero := by
  have he := coord_eq_of_mul_basis hp hb hu
  have hmat := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one
    (.eqRefl L) hPu.eqSymm
  exact (entry_congr_mat (hmat.eqTrans he)).eqTrans hzero

private theorem subOf_sum_nested_pub {F₀ F₁ G₀ G₁ : PTm 2} {p N zF₀ zF₁ zG₀ zG₁ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hI₁₁ : Γ ⊢[PRAAx] isSubspace (interInd F₁ G₁) p N (pairT zF₁ zG₁))
    (hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁) :
    Γ ⊢[PRAAx] subOf (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) (interInd F₁ G₁) p N
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)) (pairT zF₁ zG₁) := by
  unfold subOf
  ipra_enter [hv, hmemB] with [h1, hI₁₁, hsubF, hsubG]
    using [subst_size, subst_inst2, subst_sumData, subst_pairT]
  have e := sumInd_elim h1 hv hmemB
  have p1 := (interInd_ne_zero_iff F₀ G₁ _ (Syn.shift zF₀) (Syn.shift zG₁)).mp e.andE₂.andE₂.andE₂.andE₁
  have p2 := (interInd_ne_zero_iff F₁ G₀ _ (Syn.shift zF₁) (Syn.shift zG₀)).mp e.andE₂.andE₂.andE₂.andE₂
  have h1_I₁₁ := (interInd_ne_zero_iff F₁ G₁ _ (Syn.shift zF₁) (Syn.shift zG₁)).mpr
    (.andI (subOf_at hsubF e.andE₁ p1.andE₁) p1.andE₂)
  have h2_I₁₁ := (interInd_ne_zero_iff F₁ G₁ _ (Syn.shift zF₁) (Syn.shift zG₁)).mpr
    (.andI p2.andE₁ (subOf_at hsubG e.andE₂.andE₁ p2.andE₂))
  have hsum := isSubspace_add hI₁₁ e.andE₁ h1_I₁₁ e.andE₂.andE₁ h2_I₁₁
  exact .impI (hsum.wk.impE ((congrInst2 (interInd F₁ G₁) e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))

private theorem subOf_inter_right {F₁ G₀ G₁ : PTm 2} {p N zF₁ zG₀ zG₁ : PTm n}
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁) :
    Γ ⊢[PRAAx] subOf (interInd F₁ G₀) (interInd F₁ G₁) p N (pairT zF₁ zG₀) (pairT zF₁ zG₁) := by
  unfold subOf
  ipra_enter [hw, hmem] with [hsubG] using [subst_size, subst_inst2, subst_pairT]
  have pair := (interInd_ne_zero_iff F₁ G₀ _ (Syn.shift zF₁) (Syn.shift zG₀)).mp hmem
  exact (interInd_ne_zero_iff F₁ G₁ _ (Syn.shift zF₁) (Syn.shift zG₁)).mpr
    (.andI pair.andE₁ (subOf_at hsubG hw pair.andE₂))

private theorem cell_disjoint_helper {F₀ F₁ G₀ G₁ : PTm 2}
    {p N dB MB a V zF₀ zF₁ zG₀ zG₁ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hI₁₁ : Γ ⊢[PRAAx] isSubspace (interInd F₁ G₁) p N (pairT zF₁ zG₁))
    (_hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁)
    (hspB : Γ ⊢[PRAAx] spansSubspace (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) p N dB MB
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)))
    (hV : Γ ⊢[PRAAx] lt V (size p N a))
    (hfV : Γ ⊢[PRAAx] frameTest p N a V ≐ one)
    (hcolsV : Γ ⊢[PRAAx] colsInSubspace (interInd F₁ G₁) p N a V (pairT zF₁ zG₁))
    (hdisj : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift dB) (Syn.shift MB) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (sumInd F₀ (interInd F₁ G₀)) (var 0)
        (Syn.shift (sumData p N zF₀ (pairT zF₁ zG₀))) ≐ zero) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
      var 0 ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsubI₁₀ := subOf_inter_right (F₁ := F₁) (zF₁ := zF₁) hsubG
  ipra_enter [hv, hU₀, hinV] with [hp, h1, hI₁₁, hsubI₁₀, hspB, hV, hfV, hcolsV, hdisj]
    using [subst_size, subst_inst2, subst_inFrameSpan, subst_sumData, subst_pairT]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let zF₀' := Syn.shift zF₀
  let zF₁' := Syn.shift zF₁
  let zG₀' := Syn.shift zG₀
  let zG₁' := Syn.shift zG₁
  let vv : PTm (n + 1) := var 0
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁ hV hfV hv).mp hinV
  have hv_mem := subspace_mul_mem hp.andE₁ hI₁₁ hV hcolsV hc
  have hv_I₁₁ :=
    Prf.impI (hv_mem.wk.impE ((congrInst2 (interInd F₁ G₁) hmc.wk (.eqRefl _)).eqTrans .hyp0))
  have e := sumInd_elim h1 hv hU₀
  have hv_comm := by
    have hs := sumInd_intro h1 e.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂ e.andE₁ e.andE₂.andE₂.andE₂.andE₁
    have heq := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N' one _ _ h1).eqTrans
      e.andE₂.andE₂.andE₁
    exact Prf.impI (hs.wk.impE ((congrInst2 (sumInd (interInd F₁ G₀) F₀) heq.wk (.eqRefl _)).eqTrans .hyp0))
  have hmod := (subspace_modular_law hp.andE₁ hI₁₁ hsubI₁₀ hv).mp
    ((interInd_ne_zero_iff (sumInd (interInd F₁ G₀) F₀) (interInd F₁ G₁) vv _ _).mpr (.andI hv_comm hv_I₁₁))
  have em := sumInd_elim h1 hv hmod
  have hpair := (interInd_ne_zero_iff F₀ (interInd F₁ G₁) _ zF₀' (pairT zF₁' zG₁')).mp em.andE₂.andE₂.andE₂.andE₂
  have hG₁ := ((interInd_ne_zero_iff F₁ G₁ _ zF₁' zG₁').mp hpair.andE₂).andE₂
  have hu_I₀₁ := (interInd_ne_zero_iff F₀ G₁ _ zF₀' zG₁').mpr (.andI hpair.andE₁ hG₁)
  have hv_B := by
    have hs := sumInd_intro h1 em.andE₂.andE₁ hu_I₀₁ em.andE₁ em.andE₂.andE₂.andE₂.andE₁
    have heq := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N' one _ _ h1).eqTrans
      em.andE₂.andE₂.andE₁
    exact Prf.impI (hs.wk.impE ((congrInst2 (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) heq.wk (.eqRefl _)).eqTrans .hyp0))
  have hinB := (spansSubspace_iff hspB hv).mp hv_B
  have hq := Prf.allE vv hdisj
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inFrameSpan,
    Syn.subst_var, Syn.inst_zero, subst_inst_up_shift, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] at hq
  exact ((hq.impE hv).impE hinB).impE hinV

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

private theorem cell_sum_combine {F₀ F₁ G₀ G₁ : PTm 2}
    {p N dB MB d₁₁ a V M zF₀ zF₁ zG₀ zG₁ vv f₀ w : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hU₀ : Γ ⊢[PRAAx] isSubspace (sumInd F₀ (interInd F₁ G₀)) p N (sumData p N zF₀ (pairT zF₁ zG₀)))
    (hI₁₀ : Γ ⊢[PRAAx] isSubspace (interInd F₁ G₀) p N (pairT zF₁ zG₀))
    (hsubB_U₀ : Γ ⊢[PRAAx] subOf (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) (sumInd F₀ (interInd F₁ G₀)) p N
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)) (sumData p N zF₀ (pairT zF₁ zG₀)))
    (hMB : Γ ⊢[PRAAx] lt MB (size p N dB))
    (hcolsB : Γ ⊢[PRAAx] colsInSubspace (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) p N dB MB
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)))
    (ha : Γ ⊢[PRAAx] d₁₁ ≐ dB + a)
    (hV : Γ ⊢[PRAAx] lt V (size p N a))
    (hfV : Γ ⊢[PRAAx] frameTest p N a V ≐ one)
    (hMeq : Γ ⊢[PRAAx] M ≐ horizontal p N dB MB V)
    (hfM : Γ ⊢[PRAAx] frameTest p N d₁₁ M ≐ one)
    (hspM : Γ ⊢[PRAAx] spansSubspace (interInd F₁ G₁) p N d₁₁ M (pairT zF₁ zG₁))
    (hf₀_lt : Γ ⊢[PRAAx] lt f₀ (size p N one))
    (hw_lt : Γ ⊢[PRAAx] lt w (size p N one))
    (hsum_eq : Γ ⊢[PRAAx] add p N one f₀ w ≐ vv)
    (hf₀_F₀ : Γ ⊢[PRAAx] neg (inst2 F₀ f₀ zF₀ ≐ zero))
    (hw_I₁₁ : Γ ⊢[PRAAx] neg (inst2 (interInd F₁ G₁) w (pairT zF₁ zG₁) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd (sumInd F₀ (interInd F₁ G₀)) spanInd) vv
      (sumData p N (sumData p N zF₀ (pairT zF₁ zG₀)) (spanData p N a V)) ≐ zero) := by
  let zU₀ := sumData p N zF₀ (pairT zF₁ zG₀)
  have hinM := (spansSubspace_iff hspM hw_lt).mp hw_I₁₁
  have hM_lt := lt_congr hMeq.eqSymm (.eqRefl _) (horizontal_lt ha hMB hV)
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁ hM_lt hfM hw_lt).mp hinM
  have hc_parts := vertical_parts h1 ha hc
  have hsplit : Γ ⊢[PRAAx] add p N one (mul p N dB one MB (upperPart p dB a one c))
      (mul p N a one V (lowerPart p dB a one c)) ≐ w :=
    (mul_horizontal_vertical one V (upperPart p dB a one c) (lowerPart p dB a one c)
      h1 ha hMB).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N d₁₁ one
        hMeq.eqSymm hc_parts).eqTrans hmc)
  have hB_U₀ := subspace_mul_mem hp.andE₁ hU₀ hMB (colsInSubspace_of_subOf h1 hsubB_U₀ hcolsB) (upperPart_lt dB a one c h1)
  have hf₀_U₀ : Γ ⊢[PRAAx] neg (inst2 (sumInd F₀ (interInd F₁ G₀)) f₀ zU₀ ≐ zero) := by
    have hs := sumInd_intro h1 hf₀_lt hf₀_F₀ (zero_lt N one h1) (isSubspace_zero hI₁₀)
    have hz := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hf₀_lt
    exact .impI (hs.wk.impE ((congrInst2 (sumInd F₀ (interInd F₁ G₀)) hz.wk (.eqRefl _)).eqTrans .hyp0))
  have hfB_U₀ := isSubspace_add hU₀ hf₀_lt hf₀_U₀ (mul_lt N dB one MB _ h1) hB_U₀
  have hVc_span : Γ ⊢[PRAAx] neg (inst2 spanInd (mul p N a one V (lowerPart p dB a one c)) (spanData p N a V) ≐ zero) := by
    have hinV : Γ ⊢[PRAAx] inFrameSpan p N a V (mul p N a one V (lowerPart p dB a one c)) :=
      (inFrameSpan_iff_coord hp.andE₁ hV hfV (mul_lt N a one V _ h1)).mpr
        ⟨lowerPart p dB a one c, lowerPart_lt dB a one c h1, .eqRefl _⟩
    exact (spanInd_ne_zero_iff_local p N a V _).mpr hinV.andE₂
  have htot := sumInd_intro h1
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_lt N one _ _ h1) hfB_U₀
    (mul_lt N a one V _ h1) hVc_span
  have htot_eq : Γ ⊢[PRAAx] add p N one (add p N one f₀ (mul p N dB one MB (upperPart p dB a one c)))
      (mul p N a one V (lowerPart p dB a one c)) ≐ vv :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_assoc N one f₀ _ _ h1).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N one (.eqRefl f₀) hsplit).eqTrans
        hsum_eq)
  exact .impI (htot.wk.impE ((congrInst2 (sumInd (sumInd F₀ (interInd F₁ G₀)) spanInd) htot_eq.wk (.eqRefl _)).eqTrans .hyp0))

private theorem cell_sum_covers_helper {F₀ F₁ G₀ G₁ : PTm 2}
    {p N dB MB d₁₁ a V M zF₀ zF₁ zG₀ zG₁ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (h1 : Γ ⊢[PRAAx] le one p)
    (hF₀ : Γ ⊢[PRAAx] isSubspace F₀ p N zF₀)
    (hI₁₀ : Γ ⊢[PRAAx] isSubspace (interInd F₁ G₀) p N (pairT zF₁ zG₀))
    (hMB : Γ ⊢[PRAAx] lt MB (size p N dB))
    (hcolsB : Γ ⊢[PRAAx] colsInSubspace (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) p N dB MB
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)))
    (ha : Γ ⊢[PRAAx] d₁₁ ≐ dB + a)
    (hV : Γ ⊢[PRAAx] lt V (size p N a))
    (hfV : Γ ⊢[PRAAx] frameTest p N a V ≐ one)
    (hMeq : Γ ⊢[PRAAx] M ≐ horizontal p N dB MB V)
    (hfM : Γ ⊢[PRAAx] frameTest p N d₁₁ M ≐ one)
    (hspM : Γ ⊢[PRAAx] spansSubspace (interInd F₁ G₁) p N d₁₁ M (pairT zF₁ zG₁)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (sumInd F₀ (interInd F₁ G₁)) (var 0)
        (Syn.shift (sumData p N zF₀ (pairT zF₁ zG₁))) ≐ zero) ⟶
      neg (inst2 (sumInd (sumInd F₀ (interInd F₁ G₀)) spanInd) (var 0)
        (sumData (Syn.shift p) (Syn.shift N)
          (Syn.shift (sumData p N zF₀ (pairT zF₁ zG₀)))
          (spanData (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V))) ≐ zero)) := by
  have hU₀ := sumInd_isSubspace h1 hF₀ hI₁₀
  have hsubB_U₀ : Γ ⊢[PRAAx] subOf (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) (sumInd F₀ (interInd F₁ G₀)) p N
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)) (sumData p N zF₀ (pairT zF₁ zG₀)) := by
    unfold subOf
    ipra_enter [hw, hmem] with [h1] using [subst_size, subst_inst2, subst_sumData, subst_pairT]
    have e := sumInd_elim h1 hw hmem
    have p1 := (interInd_ne_zero_iff F₀ G₁ _ (Syn.shift zF₀) (Syn.shift zG₁)).mp e.andE₂.andE₂.andE₂.andE₁
    have hs := sumInd_intro h1 e.andE₁ p1.andE₁ e.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂
    exact .impI (hs.wk.impE ((congrInst2 (sumInd F₀ (interInd F₁ G₀)) e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))
  ipra_enter [hv, hU₁] with [hp, h1, hU₀, hI₁₀, hsubB_U₀, hMB, hcolsB, ha, hV, hfV, hMeq, hfM, hspM]
    using [subst_size, subst_inst2, subst_sumData, subst_spanData, subst_pairT]
  have e := sumInd_elim h1 hv hU₁
  exact cell_sum_combine hp h1 hU₀ hI₁₀ hsubB_U₀ hMB hcolsB ha hV hfV hMeq hfM hspM
    e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂

/-- Modular-law two-flag cell complement: for nested subspaces `F₀ ⊆ F₁` and `G₀ ⊆ G₁`,
extending `B = (F₀ ∩ G₁) + (F₁ ∩ G₀)` inside `I₁₁ = F₁ ∩ G₁` yields a split cell frame `V`
of width `a` such that:
1. every column of `V` lies in `F₁ ∩ G₁`,
2. `a + dim(F₀ ∩ G₁) + dim(F₁ ∩ G₀) = dim(F₁ ∩ G₁) + dim(F₀ ∩ G₀)`,
3. `(F₀ + (F₁ ∩ G₀)) ∩ im(V) = {0}`, and
4. `(F₀ + (F₁ ∩ G₀)) + im(V) = F₀ + (F₁ ∩ G₁)`. -/
theorem cellComplement_spec {F₀ F₁ G₀ G₁ : PTm 2} {p N zF₀ zF₁ zG₀ zG₁ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hF₀ : Γ ⊢[PRAAx] isSubspace F₀ p N zF₀)
    (hF₁ : Γ ⊢[PRAAx] isSubspace F₁ p N zF₁)
    (hG₀ : Γ ⊢[PRAAx] isSubspace G₀ p N zG₀)
    (hG₁ : Γ ⊢[PRAAx] isSubspace G₁ p N zG₁)
    (hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁) :
    let I₀₁ := interInd F₀ G₁
    let I₁₀ := interInd F₁ G₀
    let I₁₁ := interInd F₁ G₁
    let z₀₁ := pairT zF₀ zG₁
    let z₁₀ := pairT zF₁ zG₀
    let z₁₁ := pairT zF₁ zG₁
    let B := sumInd I₀₁ I₁₀
    let zB := sumData p N z₀₁ z₁₀
    let U₀ := sumInd F₀ I₁₀
    let zU₀ := sumData p N zF₀ z₁₀
    let U₁ := sumInd F₀ I₁₁
    let zU₁ := sumData p N zF₀ z₁₁
    let dB := subspaceDim B p N zB
    let MB := subspaceBasis B p N zB
    let d₁₁ := extDim I₁₁ p N dB MB z₁₁
    let V := extComplement I₁₁ p N dB MB z₁₁
    let a := monus d₁₁ dB
    Γ ⊢[PRAAx] lt V (size p N a) ⋏
      (frameTest p N a V ≐ one) ⋏
      colsInSubspace I₁₁ p N a V z₁₁ ⋏
      (a + subspaceDim I₀₁ p N z₀₁ + subspaceDim I₁₀ p N z₁₀ ≐
        subspaceDim I₁₁ p N z₁₁ + subspaceDim (interInd F₀ G₀) p N (pairT zF₀ zG₀)) ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        neg (inst2 U₀ (var 0) (Syn.shift zU₀) ≐ zero) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V) (var 0) ⟶
        var 0 ≐ zero) ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        neg (inst2 U₁ (var 0) (Syn.shift zU₁) ≐ zero) ⟶
        neg (inst2 (sumInd U₀ spanInd) (var 0)
          (sumData (Syn.shift p) (Syn.shift N) (Syn.shift zU₀)
            (spanData (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift V))) ≐ zero)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let I₀₀ := interInd F₀ G₀
  let I₀₁ := interInd F₀ G₁
  let I₁₀ := interInd F₁ G₀
  let I₁₁ := interInd F₁ G₁
  let z₀₀ := pairT zF₀ zG₀
  let z₀₁ := pairT zF₀ zG₁
  let z₁₀ := pairT zF₁ zG₀
  let z₁₁ := pairT zF₁ zG₁
  let B := sumInd I₀₁ I₁₀
  let zB := sumData p N z₀₁ z₁₀
  have hI₀₁ := interInd_isSubspace hF₀ hG₁
  have hI₁₀ := interInd_isSubspace hF₁ hG₀
  have hI₁₁ := interInd_isSubspace hF₁ hG₁
  have hB := sumInd_isSubspace h1 hI₀₁ hI₁₀
  have bB := subspaceBasis_spec hp hB
  have hsubB : Γ ⊢[PRAAx] subOf B I₁₁ p N zB z₁₁ :=
    subOf_sum_nested_pub h1 hI₁₁ hsubF hsubG
  have hB_cols : Γ ⊢[PRAAx] colsInSubspace I₁₁ p N (subspaceDim B p N zB) (subspaceBasis B p N zB) z₁₁ :=
    colsInSubspace_of_subOf h1 hsubB bB.andE₂.andE₂.andE₂.andE₁
  have rE := relativeComplement_spec hp hI₁₁ bB.andE₂.andE₁ bB.andE₂.andE₂.andE₁ hB_cols
  have h_le0 := rE.andE₁
  have h_C := rE.andE₂.andE₂.andE₁
  have h_Meq := rE.andE₂.andE₂.andE₂.andE₁
  have h_fM := rE.andE₂.andE₂.andE₂.andE₂.andE₁
  have h_fC := rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have h_colsC := rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have h_spM := rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have h_disj := rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hcell := twoFlag_cell_dim_eq hp hF₀ hF₁ hG₀ hG₁ hsubF hsubG
  have hd_eq : Γ ⊢[PRAAx] extDim I₁₁ p N (subspaceDim B p N zB) (subspaceBasis B p N zB) z₁₁ ≐
      subspaceDim I₁₁ p N z₁₁ := by
    have b11 := subspaceBasis_spec hp hI₁₁
    have hM_lt := lt_congr h_Meq.eqSymm (.eqRefl _)
      (horizontal_lt (eq_add_of_le h_le0) bB.andE₂.andE₁ h_C)
    exact frame_dim_eq_of_spansSubspace hp.andE₁ hM_lt h_fM h_spM
      b11.andE₂.andE₁ b11.andE₂.andE₂.andE₁ b11.andE₂.andE₂.andE₂.andE₂
  have hdim_id := (congrAdd (congrAdd (congrMonus hd_eq (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans hcell.andE₂
  refine .andI h_C (.andI h_fC (.andI h_colsC (.andI hdim_id (.andI ?_ ?_))))
  · exact cell_disjoint_helper hp hI₁₁ hsubF hsubG bB.andE₂.andE₂.andE₂.andE₂ h_C h_fC h_colsC h_disj
  · exact cell_sum_covers_helper hp h1 hF₀ hI₁₀ bB.andE₂.andE₁
      bB.andE₂.andE₂.andE₂.andE₁ (eq_add_of_le h_le0) h_C h_fC h_Meq h_fM h_spM

-- ============================================================================
-- Section 4: Bruhat joint-stabilizer block-triangularity
-- ============================================================================

private theorem coord_vanish_ex_step {mask : PTm 2} {p N P L zM v r u : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hr : Γ ⊢[PRAAx] lt r N)
    (hmr : Γ ⊢[PRAAx] inst2 mask r zM ≐ zero)
    (h0 : Γ ⊢[PRAAx] lt u (size p N one) ⋏
      (mul p N N one P u ≐ v) ⋏
      Fm.all (lt (var 0) (Syn.shift N) ⟶
        inst2 mask (var 0) (Syn.shift zM) ≐ zero ⟶
        entry (Syn.shift p) (Syn.shift N) (Syn.shift u) (var 0) zero ≐ zero)) :
    Γ ⊢[PRAAx] entry p N (mul p N N one L v) r zero ≐ zero := by
  have hqr := Prf.allE r h0.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hqr
  have hu0 := (hqr.impE hr).impE hmr
  exact coord_vanish_outside_cols hp hb u h0.andE₁ h0.andE₂.andE₁ r hu0

/-- If `P` is a full `N × N` basis with inverse `L` (`basisChange p N P L`) whose columns
satisfying `mask(c, z) ≠ 0` span a subspace `W`, then for every vector `v ∈ W`,
the `L`-coordinate `entry p N (L * v) r zero` vanishes at every `r < N` with `mask(r, z) = 0`. -/
theorem coord_vanish_of_mem_masked_span {W mask : PTm 2} {p N P L zW zM v r : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hWv : Γ ⊢[PRAAx] neg (inst2 W v zW ≐ zero))
    (hcover : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 W (var 0) (Syn.shift zW) ≐ zero) ⟶
      Fm.ex (lt (var 0) (Syn.shift (Syn.shift (size p N one))) ⋏
        (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) one
          (Syn.shift (Syn.shift P)) (var 0) ≐ var 1) ⋏
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift N))) ⟶
          inst2 mask (var 0) (Syn.shift (Syn.shift (Syn.shift zM))) ≐ zero ⟶
          entry (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
            (var 1) (var 0) zero ≐ zero))))
    (hr : Γ ⊢[PRAAx] lt r N)
    (hmr : Γ ⊢[PRAAx] inst2 mask r zM ≐ zero) :
    Γ ⊢[PRAAx] entry p N (mul p N N one L v) r zero ≐ zero := by
  have ha := Prf.allE v hcover
  simp only [Fm.subst_imp, Fm.subst_ex, Fm.subst_and, Fm.subst_all, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_inst2, subst_mul, subst_entry, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.up_zero, up_one_local,
    Syn.subst_up_shift, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at ha
  have hex := (ha.impE hv).impE hWv
  simp only [subst_size, subst_one_local, Syn.shift] at hex
  refine Prf.exE hex ?_
  have hp' := Prf.shift hp
  have hb' := Prf.shift hb
  have hr' := Prf.shift hr
  have hmr' := Prf.shift hmr
  simp only [Fm.shift, Fm.subst_eq, subst_le, subst_lt, subst_basisChange, subst_inst2,
    subst_two_local, ConciseIPRA.PTm.subst_zero] at hp' hb' hr' hmr'
  simp only [Fm.shift, Fm.subst_eq, subst_entry, subst_mul, subst_one_local,
    ConciseIPRA.PTm.subst_zero]
  exact coord_vanish_ex_step (u := var 0) hp'.wk hb'.wk hr'.wk hmr'.wk Prf.hyp0

/-- Bruhat joint-stabilizer entry vanishing: if `A` preserves both flags `F` (length `r`) and
`G` (length `s`), and `P ∈ GL_N(𝔽_p)` with inverse `L` is a common-splitting basis in which
column `c` lies in `F_{i'+1} ∩ G_{j'+1}` and the columns with `a ≤ i' ∧ b ≤ j'` span
`F_{i'+1} ∩ G_{j'+1}`, then entry `(row, c)` of `L * A * P` vanishes for every row belonging
to any cell `(i, j)` with `i' < i` OR `j' < j`. -/
theorem twoFlag_joint_stabilizer_entry_zero {F G mask : PTm 2}
    {p N r s A P L zF zG zM i' j' row c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hF_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hG_pres : Γ ⊢[PRAAx] preservesFlag G p N s A zG)
    (hb : Γ ⊢[PRAAx] basisChange p N P L)
    (hi' : Γ ⊢[PRAAx] lt i' r) (hj' : Γ ⊢[PRAAx] lt j' s)
    (hc : Γ ⊢[PRAAx] lt c N)
    (hcol_F : Γ ⊢[PRAAx] neg (inst2 F (colVec p N P c) (pairT (succ i') zF) ≐ zero))
    (hcol_G : Γ ⊢[PRAAx] neg (inst2 G (colVec p N P c) (pairT (succ j') zG) ≐ zero))
    (hcover : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      neg (inst2 (interInd F G) (var 0)
        (Syn.shift (pairT (pairT (succ i') zF) (pairT (succ j') zG))) ≐ zero) ⟶
      Fm.ex (lt (var 0) (Syn.shift (Syn.shift (size p N one))) ⋏
        (mul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)) one
          (Syn.shift (Syn.shift P)) (var 0) ≐ var 1) ⋏
        Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift N))) ⟶
          inst2 mask (var 0) (Syn.shift (Syn.shift (Syn.shift zM))) ≐ zero ⟶
          entry (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
            (var 1) (var 0) zero ≐ zero))))
    (hrow : Γ ⊢[PRAAx] lt row N)
    (hmask_row : Γ ⊢[PRAAx] inst2 mask row zM ≐ zero) :
    Γ ⊢[PRAAx] entry p N (conjugate p N L P A) row c ≐ zero := by
  have h1 := le_trans Common.one_le_two hp
  have hAF := preservesSubspace_at (preservesFlag_at hF_pres hi') (colVec_lt p N P c h1) hcol_F
  have hAG := preservesSubspace_at (preservesFlag_at hG_pres hj') (colVec_lt p N P c h1) hcol_G
  have hAIG := (interInd_ne_zero_iff F G _ (pairT (succ i') zF) (pairT (succ j') zG)).mpr (.andI hAF hAG)
  have hvan := coord_vanish_of_mem_masked_span hp hb
    (mul_lt N N one A (colVec p N P c) h1) hAIG hcover hrow hmask_row
  exact (entry_conjugate_eq h1 hrow hc).eqTrans hvan

#print axioms entry_colVec_eq
#print axioms colVec_mul_eq
#print axioms entry_unit_col
#print axioms col_eq_zero_iff
#print axioms mul_horizontal_zero_right
#print axioms col_horizontal_eq_left
#print axioms inv_mul_basis_col
#print axioms coord_eq_of_mul_basis
#print axioms entry_conjugate_eq
#print axioms preservesSubspace_at
#print axioms preservesSubspace_of_cols
#print axioms preservesSubspace_unit
#print axioms preservesSubspace_mul
#print axioms preservesSubspace_inter
#print axioms preservesSubspace_sum
#print axioms coord_lower_zero_iff
#print axioms preservesSubspace_iff_conjugate_lower_zero
#print axioms conjugate_eq_triangular_of_preserves
#print axioms isFlag_subspace
#print axioms isFlag_step
#print axioms isFlag_zero
#print axioms isFlag_top
#print axioms isFlag_le
#print axioms isFlag_dim_zero
#print axioms isFlag_dim_top
#print axioms preservesFlag_at
#print axioms flagBasis_spec
#print axioms flag_stabilizer_entry_zero
#print axioms flag_stabilizer_iff
#print axioms coord_vanish_outside_cols
#print axioms cellComplement_spec
#print axioms coord_vanish_of_mem_masked_span
#print axioms twoFlag_joint_stabilizer_entry_zero

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
