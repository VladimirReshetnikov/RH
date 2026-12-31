import IPRADerivations.Algebra.FiniteFields.FiniteFieldSubspaceSplitting
import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagBruhat
import IPRADerivations.Combinatorics.FiniteFieldMatrixRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugationPermutation
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Foundations.GridStep
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.PairedData

/-! # Finite-field general linear group, 2×2 block-upper-triangular matrices, and cardinality

General `Algebra/FiniteFields/` module (zero direct or transitive `GRH/` imports; zero `sorryAx`;
standard Lean axioms only) bridging concrete `PackedRectangle` matrices over `𝔽_p` with
`FiniteFieldMatrixRank.qFalling` and `ParabolicFlags.glOrder`:

1. **Section 1 — `isGL` and conjugation invariance** (6 theorems):
   - `isGL_of_left_inv`, `isGL_iff_basisChange`, `isGL_unit`, `isGL_mul`, `isGL_inv`,
     `isGL_conjugate_iff`.
2. **Section 2 — Concrete frame count `qFalling` and `|GL_N(𝔽_p)| = glOrder p N`** (4 theorems):
   - `frameCount_zero`, `frameCount_succ`, `frameCount_eq_qFalling`, `glCount_eq_glOrder`.
3. **Section 3 — 2×2 block-upper-triangular algebra, extraction, and invertibility** (6 theorems):
   - `triangular_mul_triangular`, `triangular_unit`, `triangular_blocks`, `triangular_injective`,
     `blockUpper2_iff_triangular`, `triangular_isGL_iff`.
4. **Section 4 — 2×2 block-upper-triangular `GL` cardinality and unipotent coset action** (5 theorems):
   - `blockUpper2_gl_card`, `unipotent_right_mul`, `unipotent_left_mul`,
     `unipotent_left_coset_permutes`, `unipotent_right_coset_permutes`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size size_eq entry subst_entry unit subst_unit add subst_add sub subst_sub
   mul subst_mul mul_at dot horizontal subst_horizontal vertical subst_vertical
   upperPart subst_upperPart lowerPart subst_lowerPart subst_args
   triangular subst_triangular conjugate subst_conjugate
   basisChange subst_basisChange basisChange_reverse basisChange_unit
   frameTest subst_frameTest frameInverse subst_frameInverse frameResidual subst_frameResidual
   frameTest_of frameInverse_spec frameTest_cases
   horizontal_lt horizontal_frame horizontal_frame_parts horizontal_parts horizontal_eq
   horizontal_left horizontal_right horizontal_eta
   vertical_lt upperPart_lt lowerPart_lt upper_vertical lower_vertical vertical_parts
   vertical_components vertical_mul_right vertical_add vertical_eq vertical_of_rows
   vertical_top vertical_bottom top_index bottom_index upperPart_at lowerPart_at
   triangular_mul triangular_frame reverse_inverse factor_at
   add_lt sub_lt mul_lt unit_lt zero_lt add_eq mul_eq add_sub_left
   unit_mul mul_unit mul_assoc add_mul mul_add
   zero_mul_matrix add_comm add_assoc add_cancel
   residual_kills residual_factor agree sameColumn)
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
  (steinitz_extend frameTest_zero frame_of_trivial_kernel
   spansSubspace spanInd spanData subst_spanData spanInd_isSubspace subspace_card_eq_pw)
open private spanInd_at spanInd_ne_zero_iff unit_one_ne_zero
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldSubspaceSplitting
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (col_eq_zero_iff)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (glOrder)
open LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank
  (qFalling qFalling_zero qFalling_succ qFalling_self_eq_glOrder)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_fst pair_snd pair_eta fst_lt)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_neg pneg_lt)
open LeanProofs.IPRA.BlockSum (flatB flat_at flatten)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, congruence, and arithmetic helpers -/

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem sg_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Signum.sg a ≐ Signum.sg b :=
  congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)

private theorem eqb_cases_local (a b : PTm n) :
    Γ ⊢[PRAAx] (eqb a b ≐ zero) ⋎ (eqb a b ≐ one) :=
  Common.eqb_zero_or_one a b

private theorem size_eq_pw_mul (p m k : PTm n) :
    Γ ⊢[PRAAx] size p m k ≐ pw p (m * k) :=
  (size_eq p m k).eqTrans (congrAp2 powF (mul_comm k m) (.eqRefl p))

private theorem size_one_eq_pw (p m : PTm n) :
    Γ ⊢[PRAAx] size p m one ≐ pw p m := by
  unfold size
  exact pw_one (pw p m)

private theorem size_pos_succ (p m k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] size p m k ≐ succ (pred (size p m k)) :=
  Common.pos_of_one_le (pw_one_le (pw_one_le h1 m) k)

private theorem size_cols_add (p m l d : PTm n) :
    Γ ⊢[PRAAx] size p m (l + d) ≐ size p m l * size p m d := by
  unfold size
  exact pw_add (pw p m) l d

private theorem size_cols_succ (p m k : PTm n) :
    Γ ⊢[PRAAx] size p m (succ k) ≐ size p m k * pw p m := by
  unfold size
  exact pw_succ (pw p m) k

private theorem size_rows_add (p m t d : PTm n) :
    Γ ⊢[PRAAx] size p (m + t) d ≐ size p m d * size p t d := by
  refine (size_eq_pw_mul p (m + t) d).eqTrans ?_
  have hexp : Γ ⊢[PRAAx] (m + t) * d ≐ m * d + t * d := by ipra_ring
  exact (congrAp2 powF hexp (.eqRefl p)).eqTrans
    ((pw_add p (m * d) (t * d)).eqTrans
      (congrMul (size_eq_pw_mul p m d).eqSymm (size_eq_pw_mul p t d).eqSymm))

private theorem size_congr_cols {p m k₁ k₂ : PTm n} (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p m k₁ ≐ size p m k₂ := by
  ipra_rw [hk] using [subst_size]

private theorem size_congr_rows {p m₁ m₂ k : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] size p m₁ k ≐ size p m₂ k := by
  ipra_rw [hm] using [subst_size]

private theorem minus_congr_mat {p d A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] minus p d A₁ ≐ minus p d A₂ := by
  ipra_rw [h] using [subst_minus]

private theorem upperPart_congr_mat {p m t d A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] upperPart p m t d A₁ ≐ upperPart p m t d A₂ := by
  ipra_rw [h] using [subst_upperPart]

private theorem lowerPart_congr_mat {p m t d A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] lowerPart p m t d A₁ ≐ lowerPart p m t d A₂ := by
  ipra_rw [h] using [subst_lowerPart]

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_row {p N M r₁ r₂ c : PTm n} (h : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] entry p N M r₁ c ≐ entry p N M r₂ c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_col {p N M r c₁ c₂ : PTm n} (h : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p N M r c₁ ≐ entry p N M r c₂ := by
  ipra_rw [h] using [subst_entry]

private theorem frameTest_congr_mat {p m k M₁ M₂ : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p m k M₁ ≐ frameTest p m k M₂ := by
  ipra_rw [h] using [subst_frameTest]

private theorem minus_lt_size_local {p m k A : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (minus p (k * m) A) (size p m k) :=
  lt_congr (.eqRefl _) (size_eq p m k).eqSymm (pneg_lt p (k * m) h1 A)

private theorem add_minus_cancel_local {p m k A : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m k A (minus p (k * m) A) ≐ zero :=
  padd_neg p (k * m) h1 A

private theorem add_zero_left_local {p m k A : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] add p m k zero A ≐ A :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m k zero A h1).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hA)

private theorem add_minus_right_cancel {p m k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] add p m k (add p m k A (minus p (k * m) B)) B ≐ A := by
  have h1' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_assoc m k A (minus p (k * m) B) B h1
  have h2' := add_eq p m k (.eqRefl A)
    ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m k (minus p (k * m) B) B h1).eqTrans (add_minus_cancel_local h1))
  exact h1'.eqTrans (h2'.eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hA))

private theorem add_minus_add_cancel {p m k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] add p m k (add p m k A B) (minus p (k * m) B) ≐ A := by
  have h1' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_assoc m k A B (minus p (k * m) B) h1
  have h2' := add_eq p m k (.eqRefl A) (add_minus_cancel_local (p := p) (m := m) (k := k) (A := B) h1)
  exact h1'.eqTrans (h2'.eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hA))

private theorem mul_minus_left_local {p m l k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k (minus p (l * m) A) B ≐ minus p (k * m) (mul p m l k A B) := by
  have hz : Γ ⊢[PRAAx] add p m l (minus p (l * m) A) A ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m l (minus p (l * m) A) A h1).eqTrans (add_minus_cancel_local h1)
  have hsum : Γ ⊢[PRAAx] add p m k (mul p m l k (minus p (l * m) A) B) (mul p m l k A B) ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_mul m l k (minus p (l * m) A) A B h1).eqSymm.eqTrans
      ((mul_eq p m l k hz (.eqRefl B)).eqTrans (zero_mul_matrix m l k B h1))
  have hcancel := add_eq p m k hsum (.eqRefl (minus p (k * m) (mul p m l k A B)))
  exact (add_minus_add_cancel h1 (mul_lt m l k _ B h1)).eqSymm.eqTrans
    (hcancel.eqTrans (add_zero_left_local h1 (minus_lt_size_local h1)))

private theorem mul_minus_right_local {p m l k A B : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k A (minus p (k * l) B) ≐ minus p (k * m) (mul p m l k A B) := by
  have hz : Γ ⊢[PRAAx] add p l k (minus p (k * l) B) B ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm l k (minus p (k * l) B) B h1).eqTrans (add_minus_cancel_local h1)
  have hsum : Γ ⊢[PRAAx] add p m k (mul p m l k A (minus p (k * l) B)) (mul p m l k A B) ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add m l k A (minus p (k * l) B) B h1).eqSymm.eqTrans
      ((mul_eq p m l k (.eqRefl A) hz).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero m l k A h1))
  have hcancel := add_eq p m k hsum (.eqRefl (minus p (k * m) (mul p m l k A B)))
  exact (add_minus_add_cancel h1 (mul_lt m l k A _ h1)).eqSymm.eqTrans
    (hcancel.eqTrans (add_zero_left_local h1 (minus_lt_size_local h1)))

private theorem entry_zero_mat_local {p N r c : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entry p N zero r c ≐ zero := by
  have hpos : Γ ⊢[PRAAx] pw p (c * N + r) ≐ succ (pred (pw p (c * N + r))) :=
    Common.pos_of_one_le (pw_one_le h1 (c * N + r))
  have h0_eq : Γ ⊢[PRAAx] (zero : PTm n) ≐ zero * pw p (c * N + r) + zero :=
    ((congrAdd (zero_mul _) (.eqRefl zero)).eqTrans (zero_add zero)).eqSymm
  have h0_lt : Γ ⊢[PRAAx] lt zero (pw p (c * N + r)) := pw_one_le h1 (c * N + r)
  have hq0 : Γ ⊢[PRAAx] quo zero (pw p (c * N + r)) ≐ zero :=
    (congrAp2 quoF h0_eq (.eqRefl _)).eqTrans (pair_fst hpos h0_lt)
  unfold entry
  exact (congrAp2 remF hq0 (.eqRefl p)).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_zero_left h1)

private theorem vertical_zero_local {N : PTm n} (p m t d : PTm n) (h1 : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] vertical p m t d zero zero ≐ zero := by
  have h0_lt := zero_lt N d h1
  have hvp := vertical_parts h1 hn h0_lt
  have hup0 : Γ ⊢[PRAAx] upperPart p m t d zero ≐ zero := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (upperPart_lt m t d zero h1) (zero_lt m d h1) ?_
    unfold agree sameColumn
    ipra_enter [hj, hi] with [h1, hn, h0_lt] using [subst_entry, subst_upperPart, subst_size, subst_lt]
    exact (upperPart_at h1 hn h0_lt hi hj).eqTrans
      ((entry_zero_mat_local h1).eqTrans (entry_zero_mat_local h1).eqSymm)
  have hlo0 : Γ ⊢[PRAAx] lowerPart p m t d zero ≐ zero := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (lowerPart_lt m t d zero h1) (zero_lt t d h1) ?_
    unfold agree sameColumn
    ipra_enter [hj, hi] with [h1, hn, h0_lt] using [subst_entry, subst_lowerPart, subst_size, subst_lt]
    exact (lowerPart_at h1 hn h0_lt hi hj).eqTrans
      ((entry_zero_mat_local h1).eqTrans (entry_zero_mat_local h1).eqSymm)
  exact (vertical_eq p m t d hup0.eqSymm hlo0.eqSymm).eqTrans hvp

private theorem lowerPart_zero_local {p N m t d : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] lowerPart p m t d zero ≐ zero :=
  (lowerPart_congr_mat (vertical_zero_local p m t d h1 hn).eqSymm).eqTrans
    (lower_vertical m zero h1 (zero_lt t d h1))

private theorem dot_horizontal_right_left {p N l m _t A L R i j : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] dot p N l A (horizontal p l m L R) i j ≐ dot p N l A L i j := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  have _ := hi
  ipra_enter [ha] with [h1, hj] using [subst_args, subst_horizontal]
  let p' := Syn.shift p; let N' := Syn.shift N; let l' := Syn.shift l
  let m' := Syn.shift m; let A' := Syn.shift A; let L' := Syn.shift L; let R' := Syn.shift R
  let i' := Syn.shift i; let j' := Syn.shift j; let a : PTm (n + 1) := var 0
  exact (factor_at p' N' l' A' (horizontal p' l' m' L' R') i' j' a).eqTrans
    ((congrMul (.eqRefl (entry p' N' A' i' a)) (horizontal_left L' R' h1 ha hj)).eqTrans
      (factor_at p' N' l' A' L' i' j' a).eqSymm)

private theorem dot_horizontal_right_right {p N l m _t A L R i j : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hL : Γ ⊢[PRAAx] lt L (size p l m)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dot p N l A (horizontal p l m L R) i (m + j) ≐ dot p N l A R i j := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  have _ := hi
  ipra_enter [ha] with [h1, hL] using [subst_args, subst_horizontal]
  let p' := Syn.shift p; let N' := Syn.shift N; let l' := Syn.shift l
  let m' := Syn.shift m; let A' := Syn.shift A; let L' := Syn.shift L; let R' := Syn.shift R
  let i' := Syn.shift i; let j' := Syn.shift j; let a : PTm (n + 1) := var 0
  exact (factor_at p' N' l' A' (horizontal p' l' m' L' R') i' (m' + j') a).eqTrans
    ((congrMul (.eqRefl (entry p' N' A' i' a)) (horizontal_right R' j' h1 hL ha)).eqTrans
      (factor_at p' N' l' A' R' i' j' a).eqSymm)

private theorem mul_horizontal_right_at {p N l m t A L R i j : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] l ≐ m + t)
    (hL : Γ ⊢[PRAAx] lt L (size p l m))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] entry p N (mul p N l l A (horizontal p l m L R)) i j ≐
      entry p N (horizontal p N m (mul p N l m A L) (mul p N l t A R)) i j := by
  refine .orE (lt_or_le j m) ?_ ?_
  · let Δ := lt j m :: Γ
    have h1' : Δ ⊢[PRAAx] le one p := h1.wk
    have hi' : Δ ⊢[PRAAx] lt i N := hi.wk
    have hj' : Δ ⊢[PRAAx] lt j l := hj.wk
    have hlt : Δ ⊢[PRAAx] lt j m := Prf.hyp0
    have hlhs := mul_at l A (horizontal p l m L R) h1' hi' hj'
    have hdot := dot_horizontal_right_left (p := p) (N := N) (l := l) (m := m) (_t := t)
      (A := A) (L := L) (R := R) h1' hi' hlt
    have hrhs_m := mul_at l A L h1' hi' hlt
    have hrhs_h := horizontal_left (mul p N l m A L) (mul p N l t A R) h1' hi' hlt
    exact hlhs.eqTrans ((congrAp2 remF hdot (.eqRefl p)).eqTrans (hrhs_m.eqSymm.eqTrans hrhs_h.eqSymm))
  · let Δ := le m j :: Γ
    have h1' : Δ ⊢[PRAAx] le one p := h1.wk
    have hn' : Δ ⊢[PRAAx] l ≐ m + t := hn.wk
    have hL' : Δ ⊢[PRAAx] lt L (size p l m) := hL.wk
    have hi' : Δ ⊢[PRAAx] lt i N := hi.wk
    have hj' : Δ ⊢[PRAAx] lt j l := hj.wk
    have hj_eq : Δ ⊢[PRAAx] j ≐ m + monus j m := eq_add_of_le Prf.hyp0
    have hj_t := Order.lt_of_add_lt_add_left (lt_congr hj_eq hn' hj')
    have hdot_r := dot_horizontal_right_right (p := p) (N := N) (l := l) (m := m) (_t := t)
      (A := A) (L := L) (R := R) (i := i) (j := monus j m) h1' hL' hi'
    have hlhs2 := (entry_congr_col hj_eq).eqTrans
      (mul_at l A (horizontal p l m L R) h1' hi' (lt_congr hj_eq (.eqRefl l) hj'))
    have hrhs_m := mul_at l A R h1' hi' hj_t
    have hrhs_h := (entry_congr_col hj_eq).eqTrans
      (horizontal_right (mul p N l t A R) (monus j m) h1' (mul_lt N l m A L h1') hi')
    exact hlhs2.eqTrans ((congrAp2 remF hdot_r (.eqRefl p)).eqTrans (hrhs_m.eqSymm.eqTrans hrhs_h.eqSymm))

private theorem mul_horizontal_right {p N l m t A L R : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] l ≐ m + t)
    (hL : Γ ⊢[PRAAx] lt L (size p l m)) :
    Γ ⊢[PRAAx] mul p N l l A (horizontal p l m L R) ≐
      horizontal p N m (mul p N l m A L) (mul p N l t A R) := by
  refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
    (mul_lt N l l A _ h1)
    (horizontal_lt hn (mul_lt N l m A L h1) (mul_lt N l t A R h1)) ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [h1, hn, hL] using [subst_entry, subst_mul, subst_horizontal]
  exact mul_horizontal_right_at h1 hn hL hi hj

/-! ## Section 1 — `isGL` and conjugation invariance -/

/-- Square matrix `A < p^(N·N)` is invertible in `GL_N(𝔽_p)`. -/
def isGL (p N A : PTm n) : Fm PTm n :=
  lt A (size p N N) ⋏ frameTest p N N A ≐ one

ipra_subst isGL [subst_lt, subst_size, subst_frameTest, subst_one_local]

/-- Any square matrix with a left inverse in `M_N(𝔽_p)` belongs to `GL_N(𝔽_p)`. -/
theorem isGL_of_left_inv {p N A L : PTm n}
    (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hL : Γ ⊢[PRAAx] lt L (size p N N))
    (hLA : Γ ⊢[PRAAx] mul p N N N L A ≐ unit p N) :
    Γ ⊢[PRAAx] isGL p N A :=
  .andI hA (frameTest_of hL hLA)

/-- `isGL p N A` is equivalent to `basisChange p N A (frameInverse p N N A)`. -/
theorem isGL_iff_basisChange {p N A : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) :
    (Γ ⊢[PRAAx] isGL p N A) ↔ (Γ ⊢[PRAAx] basisChange p N A (frameInverse p N N A)) := by
  have _ := hp
  constructor
  · intro h
    have hf := frameInverse_spec h.andE₂
    exact .andI h.andE₁ (.andI hf.andE₁ hf.andE₂)
  · intro h
    exact .andI h.andE₁ (frameTest_of h.andE₂.andE₁ h.andE₂.andE₂)

/-- The identity matrix belongs to `GL_N(𝔽_p)`. -/
theorem isGL_unit (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] isGL p N (unit p N) := by
  have hb := basisChange_unit N hp
  exact isGL_of_left_inv hb.andE₁ hb.andE₂.andE₁ hb.andE₂.andE₂

/-- `GL_N(𝔽_p)` is closed under matrix multiplication. -/
theorem isGL_mul {p N A B : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] isGL p N A) (hB : Γ ⊢[PRAAx] isGL p N B) :
    Γ ⊢[PRAAx] isGL p N (mul p N N N A B) := by
  have h1 := le_trans Common.one_le_two hp
  have fA := frameInverse_spec hA.andE₂
  have fB := frameInverse_spec hB.andE₂
  let LA := frameInverse p N N A
  let LB := frameInverse p N N B
  have h1' := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N N (mul p N N N LB LA) A B h1).eqSymm
  have h2' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N N LB LA A h1
  have h3' := (mul_eq p N N N (.eqRefl LB) fA.andE₂).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp fB.andE₁)
  have hprod : Γ ⊢[PRAAx] mul p N N N (mul p N N N LB LA) (mul p N N N A B) ≐ unit p N :=
    h1'.eqTrans ((mul_eq p N N N (h2'.eqTrans h3') (.eqRefl B)).eqTrans fB.andE₂)
  exact isGL_of_left_inv (mul_lt N N N A B h1) (mul_lt N N N LB LA h1) hprod

/-- The inverse of an element of `GL_N(𝔽_p)` belongs to `GL_N(𝔽_p)`. -/
theorem isGL_inv {p N A : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] isGL p N (frameInverse p N N A) := by
  have hb := (isGL_iff_basisChange hp).mp hA
  exact isGL_of_left_inv hb.andE₂.andE₁ hb.andE₁ (basisChange_reverse hp hb)

/-- Similarity conjugation preserves membership in `GL_N(𝔽_p)`. -/
theorem isGL_conjugate_iff {p N P L A : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] basisChange p N P L) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] isGL p N (conjugate p N L P A)) ↔ (Γ ⊢[PRAAx] isGL p N A) := by
  have hP := isGL_of_left_inv hb.andE₁ hb.andE₂.andE₁ hb.andE₂.andE₂
  have hL := isGL_of_left_inv hb.andE₂.andE₁ hb.andE₁ (basisChange_reverse hp hb)
  constructor
  · intro hc
    have hback := isGL_mul hp (isGL_mul hp hP hc) hL
    have heq := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.conjugate_inverse
      hp (basisChange_reverse hp hb) hA
    exact .andI hA ((frameTest_congr_mat heq.eqSymm).eqTrans hback.andE₂)
  · intro h
    exact isGL_mul hp (isGL_mul hp hL h) hP

/-! ## Section 2 — Concrete frame count `qFalling` and `|GL_N(𝔽_p)| = glOrder p N` -/

private def frameIndBody : PTm 2 :=
  let a := var 1
  let p := fstT a
  let N := fstT (sndT a)
  let k := sndT (sndT a)
  frameTest p N k (var 0)

private def frameIndData (p N k : PTm n) : PTm n := pairT p (pairT N k)

ipra_subst frameIndData

private theorem frameIndBody_at (p N k M : PTm n) :
    Γ ⊢[PRAAx] inst2 frameIndBody M (frameIndData p N k) ≐ frameTest p N k M := by
  ipra_eval [frameIndBody, frameIndData, subst_frameTest]

/-- Number of `N × k` split frames (full column rank matrices) over `𝔽_p`. -/
def frameCount (p N k : PTm n) : PTm n :=
  ap2 (sumF frameIndBody) (size p N k) (frameIndData p N k)

ipra_subst frameCount [subst_ap2, subst_size, subst_frameIndData]

/-- For `k = 0`, the unique empty matrix `0` is a frame, so `frameCount p N 0 = 1`. -/
theorem frameCount_zero (p N : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frameCount p N zero ≐ one := by
  unfold frameCount
  have hsz : Γ ⊢[PRAAx] size p N zero ≐ one := pw_zero (pw p N)
  have hs := (congrAp2 (sumF frameIndBody) hsz (.eqRefl _)).eqTrans
    ((sum_succ frameIndBody zero (frameIndData p N zero)).eqTrans
      ((congrAdd (sum_zero frameIndBody _) (frameIndBody_at p N zero zero)).eqTrans
        (zero_add _)))
  exact hs.eqTrans (frameTest_zero p N h1)

private def extVecBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let k := fstT (sndT a)
  let M := sndT (sndT a)
  frameTest p N (succ k) (horizontal p N k M (var 0))

private def extVecData (p N k M : PTm n) : PTm n := pairT (pairT p N) (pairT k M)

ipra_subst extVecData

private theorem extVecBody_at (p N k M V : PTm n) :
    Γ ⊢[PRAAx] inst2 extVecBody V (extVecData p N k M) ≐
      frameTest p N (succ k) (horizontal p N k M V) := by
  ipra_eval [extVecBody, extVecData, subst_frameTest, subst_horizontal]

private def extPairBody : PTm 3 :=
  let a := var 2
  let p := fstT a
  let N := fstT (sndT a)
  let k := sndT (sndT a)
  frameTest p N (succ k) (horizontal p N k (var 1) (var 0))

private theorem extPairBody_at (p N k M V : PTm n) :
    Γ ⊢[PRAAx] inst3 extPairBody V M (frameIndData p N k) ≐
      frameTest p N (succ k) (horizontal p N k M V) := by
  change Γ ⊢[PRAAx] Syn.subst ![V, M, frameIndData p N k] extPairBody ≐ _
  simp only [extPairBody, frameIndData, subst_frameTest, subst_horizontal,
    subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hfst : Γ ⊢[PRAAx] fstT (pairT p (pairT N k)) ≐ p := fst_pair _ _
  have hsnd : Γ ⊢[PRAAx] sndT (pairT p (pairT N k)) ≐ pairT N k := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT N k))) ≐ N := (fst_congr hsnd).eqTrans (fst_pair _ _)
  have hk : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT N k))) ≐ k := (snd_congr hsnd).eqTrans (snd_pair _ _)
  ipra_rw [hfst, hN, hk] using [subst_frameTest, subst_horizontal]

private theorem horizontal_frame_iff_not_in_span {p N k M V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hf : Γ ⊢[PRAAx] frameTest p N k M ≐ one)
    (hv : Γ ⊢[PRAAx] lt V (size p N one)) :
    (Γ ⊢[PRAAx] frameTest p N (succ k) (horizontal p N k M V) ≐ one) ↔
    (Γ ⊢[PRAAx] neg (mul p N N one (frameResidual p N k M) V ≐ zero)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsk : Γ ⊢[PRAAx] succ k ≐ k + one := succ_eq_add_one k
  constructor
  · intro hext
    refine .impI ?_
    let Δ := (mul p N N one (frameResidual p N k M) V ≐ zero) :: Γ
    have hparts := horizontal_frame_parts (Γ := Δ) hp.andE₁.wk hsk.wk hm.wk hv.wk hext.wk
    let R := lowerPart p k one N (frameInverse p N (succ k) (horizontal p N k M V))
    have hfac := residual_factor (Γ := Δ) hp.andE₁.wk hv.wk Prf.hyp0
    have hRM : _ ⊢[PRAAx] mul p one N k R M ≐ zero := hparts.andE₂.andE₁
    have hRV : _ ⊢[PRAAx] mul p one N one R V ≐ unit p one := hparts.andE₂.andE₂
    have h0 : _ ⊢[PRAAx] unit p one ≐ zero :=
      hRV.eqSymm.eqTrans
        ((mul_eq p one N one (.eqRefl R) hfac.eqSymm).eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc one N k one R M _ h1.wk).eqSymm.eqTrans
            ((mul_eq p one k one hRM (.eqRefl _)).eqTrans (zero_mul_matrix one k one _ h1.wk))))
    exact (unit_one_ne_zero hp.andE₁.wk).impE h0
  · intro hout
    exact steinitz_extend hp hm hf hv hout

private theorem sum_ext_of_frame {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hf : Γ ⊢[PRAAx] frameTest p N k M ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF extVecBody) (size p N one) (extVecData p N k M) ≐
      monus (pw p N) (pw p k) := by
  have hspan : Γ ⊢[PRAAx] spansSubspace spanInd p N k M (spanData p N k M) := by
    unfold spansSubspace
    ipra_enter [hv] using [subst_size, subst_inst2, subst_spanData]
    exact .andI
      (.impI (.andI hv.wk ((spanInd_ne_zero_iff _ _ _ _ _).mp Prf.hyp0)))
      (.impI ((spanInd_ne_zero_iff _ _ _ _ _).mpr Prf.hyp0.andE₂))
  have hcard : Γ ⊢[PRAAx] rank spanInd (size p N one) (spanData p N k M) ≐ pw p k :=
    subspace_card_eq_pw hp.andE₁ hm hf hspan
  have hadd_eq : Γ ⊢[PRAAx]
      ap2 (sumF extVecBody) (size p N one) (extVecData p N k M) +
      rank spanInd (size p N one) (spanData p N k M) ≐
      size p N one := by
    have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        inst2 (one : PTm 2) (var 0) (Syn.shift zero) ≐
        inst2 extVecBody (var 0) (Syn.shift (extVecData p N k M)) +
        inst2 (sgB spanInd) (var 0) (Syn.shift (spanData p N k M))) := by
      ipra_enter [hv] with [hp, hm, hf]
        using [subst_size, subst_extVecData, subst_spanData, subst_inst2, subst_frameTest]
      let p' := Syn.shift p; let N' := Syn.shift N; let k' := Syn.shift k; let M' := Syn.shift M
      let V : PTm (n + 1) := var 0
      let Δ := lt V (size p' N' one) :: List.map Fm.shift Γ
      have hsp_cases : Δ ⊢[PRAAx]
          eqb (mul p' N' N' one (frameResidual p' N' k' M') V) zero ≐ zero ⋎
          eqb (mul p' N' N' one (frameResidual p' N' k' M') V) zero ≐ one :=
        eqb_cases_local (mul p' N' N' one (frameResidual p' N' k' M') V) zero
      have hat_e : Δ ⊢[PRAAx] inst2 extVecBody V (extVecData p' N' k' M') ≐
          frameTest p' N' (succ k') (horizontal p' N' k' M' V) :=
        extVecBody_at p' N' k' M' V
      have hat_s := inst2_sgB spanInd V (spanData p' N' k' M')
      have h1_rhs : Δ ⊢[PRAAx] inst2 (one : PTm 2) V zero ≐ one := by
        simp [inst2]; exact .eqRefl _
      refine h1_rhs.eqTrans (.orE hsp_cases ?_ ?_)
      · let Δ1 := (eqb (mul p' N' N' one (frameResidual p' N' k' M') V) zero ≐ zero) :: Δ
        have hout : Δ1 ⊢[PRAAx] neg (mul p' N' N' one (frameResidual p' N' k' M') V ≐ zero) :=
          .impI (one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))
        have he1 := (horizontal_frame_iff_not_in_span hp.wk hm.wk hf.wk hv.wk).mpr hout
        have h0 : Δ1 ⊢[PRAAx] inst2 spanInd V (spanData p' N' k' M') ≐ zero :=
          (spanInd_at (Γ := Δ1) p' N' k' M' V).eqTrans Prf.hyp0
        have hs0 := (sg_congr h0).eqTrans Signum.sg_zero
        exact (add_zero one).eqSymm.eqTrans (congrAdd (hat_e.wk.eqTrans he1) (by rw [inst2_sgB]; exact hs0)).eqSymm
      · let Δ2 := (eqb (mul p' N' N' one (frameResidual p' N' k' M') V) zero ≐ one) :: Δ
        have h0 : Δ2 ⊢[PRAAx] mul p' N' N' one (frameResidual p' N' k' M') V ≐ zero :=
          Common.eq_of_eqb Prf.hyp0
        have he0 : Δ2 ⊢[PRAAx] frameTest p' N' (succ k') (horizontal p' N' k' M' V) ≐ zero := by
          refine .orE (frameTest_cases p' N' (succ k') (horizontal p' N' k' M' V)) Prf.hyp0 ?_
          let Δ3 := (frameTest p' N' (succ k') (horizontal p' N' k' M' V) ≐ one) :: Δ2
          have hnot := (horizontal_frame_iff_not_in_span (Γ := Δ3) hp.wk.wk hm.wk.wk hf.wk.wk hv.wk.wk).mp Prf.hyp0
          exact .botE _ (hnot.impE h0.wk)
        have h1' : Δ2 ⊢[PRAAx] inst2 spanInd V (spanData p' N' k' M') ≐ one :=
          (spanInd_at (Γ := Δ2) p' N' k' M' V).eqTrans (eqb_of_eq h0)
        have hs1 := (sg_congr h1').eqTrans (Signum.sg_succ zero)
        exact (zero_add one).eqSymm.eqTrans (congrAdd (hat_e.wk.eqTrans he0) (by rw [inst2_sgB]; exact hs1)).eqSymm
    exact (LeanProofs.IPRA.PairedSum.sum_add_of hpt).eqSymm.eqTrans (sum_one_body (size p N one) zero)
  exact (Common.monus_of_eq
    ((size_one_eq_pw p N).eqSymm.eqTrans
      (hadd_eq.eqSymm.eqTrans ((add_comm _ _).eqTrans (congrAdd hcard (.eqRefl _)))))).eqSymm

private theorem sum_ext_of_nonframe {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (h0 : Γ ⊢[PRAAx] frameTest p N k M ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF extVecBody) (size p N one) (extVecData p N k M) ≐ zero := by
  refine sum_zero_of_bounded extVecBody (extVecData p N k M) (size p N one) ?_
  ipra_enter [hV] with [hp, hm, h0] using [subst_size, subst_extVecData, subst_frameTest]
  refine (extVecBody_at _ _ _ _ _).eqTrans ?_
  refine .orE (frameTest_cases _ _ _ _) Prf.hyp0 ?_
  have hparts := horizontal_frame_parts hp.andE₁.wk (succ_eq_add_one _) hm.wk hV.wk Prf.hyp0
  exact .botE _ (one_ne_zero _ (hparts.andE₁.eqSymm.eqTrans h0.wk))

/-- Frame-extension counting recurrence: `frameCount p N (k+1) = frameCount p N k · (p^N ∸ p^k)`. -/
theorem frameCount_succ {p N k : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] frameCount p N (succ k) ≐ frameCount p N k * monus (pw p N) (pw p k) := by
  have _ := hk
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hsz := size_cols_succ (Γ := Γ) p N k
  have hpos := size_pos_succ p N k h1
  have hsz_comm : Γ ⊢[PRAAx] size p N (succ k) ≐ pw p N * size p N k :=
    hsz.eqTrans (mul_comm (size p N k) (pw p N))
  have hstep1 : Γ ⊢[PRAAx] frameCount p N (succ k) ≐
      ap2 (sumF (flatB extPairBody)) (pw p N * size p N k) (pairT (size p N k) (frameIndData p N k)) := by
    unfold frameCount
    refine (congrAp2 (sumF frameIndBody) hsz_comm (.eqRefl _)).eqTrans ?_
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hx] with [h1, hpos] using [subst_frameIndData, subst_size, subst_pw_local]
    let p' := Syn.shift p; let N' := Syn.shift N; let k' := Syn.shift k; let x : PTm (n + 1) := var 0
    let Δ := lt x (pw p' N' * size p' N' k') :: List.map Fm.shift Γ
    have hdm := div_mod_at (x := x) hpos
    have _ := hdm.andE₂
    have _ := fst_lt hpos hx
    have heq_x : Δ ⊢[PRAAx] horizontal p' N' k' (rem x (size p' N' k')) (quo x (size p' N' k')) ≐ x :=
      (add_comm _ _).eqTrans (pair_eta hpos x).eqSymm
    have hfl := (flat_at (Γ := Δ) extPairBody x (size p' N' k') (frameIndData p' N' k')).eqTrans
      (extPairBody_at (Γ := Δ) p' N' k' (rem x (size p' N' k')) (quo x (size p' N' k')))
    exact (frameIndBody_at p' N' (succ k') x).eqTrans
      ((frameTest_congr_mat heq_x.eqSymm).eqTrans hfl.eqSymm)
  have hstep2 := flatten extPairBody (m := pw p N) (x := frameIndData p N k) hpos
  -- Swap sum order so outer index is `M < size p N k` and inner index is `V < pw p N`.
  have hfub := LeanProofs.IPRA.fubini (Γ := Γ) extPairBody (pw p N) (size p N k) (frameIndData p N k)
  refine hstep1.eqTrans (hstep2.eqTrans (hfub.eqTrans ?_))
  refine (sum_scale_bounded (pB extPairBody) frameIndBody (size p N k) (monus (pw p N) (pw p k))
    (frameIndData p N k) (pairT (pw p N) (frameIndData p N k)) ?_).eqTrans (mul_comm _ _)
  ipra_enter [hM] with [hp, h1] using [subst_size, subst_frameIndData, subst_pw_local, PTm.subst_monus]
  let p' := Syn.shift p; let N' := Syn.shift N; let k' := Syn.shift k; let M : PTm (n + 1) := var 0
  let Δ := lt M (size p' N' k') :: List.map Fm.shift Γ
  have hpB := LeanProofs.IPRA.pB_at (Γ := Δ) extPairBody M (pw p' N') (frameIndData p' N' k')
  have hcol_eq : Δ ⊢[PRAAx]
      ap2 (sumF (colB extPairBody)) (pw p' N') (pairT M (frameIndData p' N' k')) ≐
      ap2 (sumF extVecBody) (size p' N' one) (extVecData p' N' k' M) := by
    refine (congrAp2 (sumF (colB extPairBody)) (size_one_eq_pw p' N').eqSymm (.eqRefl _)).eqTrans ?_
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hV] using [subst_size, subst_extVecData, subst_frameIndData]
    let p'' := Syn.shift p'; let N'' := Syn.shift N'; let k'' := Syn.shift k'
    let M' : PTm (n + 2) := var 1; let V : PTm (n + 2) := var 0
    change _ ⊢[PRAAx] inst2 (colB extPairBody) V (pairT M' (frameIndData p'' N'' k'')) ≐ _
    rw [LeanProofs.IPRA.inst2_colB]
    let Δ2 := lt V (size p'' N'' one) :: List.map Fm.shift Δ
    have hswap : Δ2 ⊢[PRAAx] inst3 extPairBody V (fstT (pairT M' (frameIndData p'' N'' k''))) (sndT (pairT M' (frameIndData p'' N'' k''))) ≐
        inst3 extPairBody V M' (frameIndData p'' N'' k'') := by
      have hf := fst_pair (Γ := Δ2) M' (frameIndData p'' N'' k'')
      have hs := snd_pair (Γ := Δ2) M' (frameIndData p'' N'' k'')
      simp only [inst3, extPairBody, subst_frameTest, subst_horizontal,
        subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ipra_rw [hf, hs] using [subst_frameTest, subst_horizontal, subst_fstT, subst_sndT]
    exact hswap.eqTrans ((extPairBody_at p'' N'' k'' M' V).eqTrans (extVecBody_at p'' N'' k'' M' V).eqSymm)
  have hinner : Δ ⊢[PRAAx]
      ap2 (sumF extVecBody) (size p' N' one) (extVecData p' N' k' M) ≐
      monus (pw p' N') (pw p' k') * frameTest p' N' k' M := by
    refine .orE (frameTest_cases p' N' k' M) ?_ ?_
    · let Δ0 := (frameTest p' N' k' M ≐ zero) :: Δ
      have h0 : Δ0 ⊢[PRAAx] monus (pw p' N') (pw p' k') * frameTest p' N' k' M ≐ zero :=
        (congrMul (.eqRefl (monus (pw p' N') (pw p' k'))) Prf.hyp0).eqTrans (mul_zero (monus (pw p' N') (pw p' k')))
      exact (sum_ext_of_nonframe hp.wk hM.wk Prf.hyp0).eqTrans h0.eqSymm
    · let Δ1 := (frameTest p' N' k' M ≐ one) :: Δ
      have h1m : Δ1 ⊢[PRAAx] monus (pw p' N') (pw p' k') * frameTest p' N' k' M ≐ monus (pw p' N') (pw p' k') :=
        (congrMul (.eqRefl (monus (pw p' N') (pw p' k'))) Prf.hyp0).eqTrans (Common.mul_one_right (monus (pw p' N') (pw p' k')))
      exact (sum_ext_of_frame hp.wk hM.wk Prf.hyp0).eqTrans h1m.eqSymm
  exact hpB.eqTrans (hcol_eq.eqTrans (hinner.eqTrans (congrMul (.eqRefl _) (frameIndBody_at _ _ _ (var 0)).eqSymm)))

/-- Concrete count of `N × k` split frames over `𝔽_p` equals `qFalling p N k`. -/
theorem frameCount_eq_qFalling {p N k : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] frameCount p N k ≐ qFalling p N k := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  ipra_induct_upto k using [subst_frameCount, Combinatorics.FiniteFieldMatrixRank.subst_qFalling]
  · exact (frameCount_zero p N h1).eqTrans (qFalling_zero p N).eqSymm
  · ipra_step [ih, hj] with [hp, hk]
      using [AnalyticNumberTheory.Fermat.subst_prime, subst_frameCount,
        Combinatorics.FiniteFieldMatrixRank.subst_qFalling]
    have hlt := lt_of_lt_of_le hj hk
    exact (frameCount_succ hp hlt).eqTrans
      ((congrMul ih (.eqRefl _)).eqTrans (qFalling_succ _ _ _).eqSymm)

/-- Concrete cardinality of `GL_N(𝔽_p)` equals `glOrder p N`. -/
theorem glCount_eq_glOrder (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] frameCount p N N ≐ glOrder p N :=
  (frameCount_eq_qFalling hp (le_refl N)).eqTrans (qFalling_self_eq_glOrder hp.andE₁ N)

/-! ## Section 3 — 2×2 block-upper-triangular algebra, extraction, and invertibility -/

def topLeftBlock (p N m t A : PTm n) : PTm n := upperPart p m t m (rem A (size p N m))
def botLeftBlock (p N m t A : PTm n) : PTm n := lowerPart p m t m (rem A (size p N m))
def topRightBlock (p N m t A : PTm n) : PTm n := upperPart p m t t (quo A (size p N m))
def botRightBlock (p N m t A : PTm n) : PTm n := lowerPart p m t t (quo A (size p N m))

ipra_subst topLeftBlock [subst_upperPart, subst_rem_local, subst_size]
ipra_subst botLeftBlock [subst_lowerPart, subst_rem_local, subst_size]
ipra_subst topRightBlock [subst_upperPart, subst_quo_local, subst_size]
ipra_subst botRightBlock [subst_lowerPart, subst_quo_local, subst_size]

private theorem topLeftBlock_congr {p N m t A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] topLeftBlock p N m t A₁ ≐ topLeftBlock p N m t A₂ := by
  ipra_rw [h] using [subst_topLeftBlock]

private theorem botLeftBlock_congr {p N m t A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] botLeftBlock p N m t A₁ ≐ botLeftBlock p N m t A₂ := by
  ipra_rw [h] using [subst_botLeftBlock]

private theorem topRightBlock_congr {p N m t A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] topRightBlock p N m t A₁ ≐ topRightBlock p N m t A₂ := by
  ipra_rw [h] using [subst_topRightBlock]

private theorem botRightBlock_congr {p N m t A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] botRightBlock p N m t A₁ ≐ botRightBlock p N m t A₂ := by
  ipra_rw [h] using [subst_botRightBlock]

/-- Predicate that entries `(r, c)` of `A` with `m ≤ r < N` and `c < m` all vanish. -/
def isBlockUpper2 (p N m t A : PTm n) : Fm PTm n :=
  let _ := t
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift m) (var 0) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift A))
        (var 1) (var 0) ≐ zero))

/-- Product of two 2×2 block-upper-triangular matrices. -/
theorem triangular_mul_triangular {p N m t D₁ X₁ T₁ D₂ X₂ T₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N m t D₁ X₁ T₁) (triangular p N m t D₂ X₂ T₂) ≐
      triangular p N m t (mul p m m m D₁ D₂)
        (add p m t (mul p m m t D₁ X₂) (mul p m t t X₁ T₂))
        (mul p t t t T₁ T₂) := by
  have hcol1 := triangular_mul m D₁ X₁ T₁ D₂ zero h1 hn
  have hcol2 := triangular_mul t D₁ X₁ T₁ X₂ T₂ h1 hn
  have hcol1_simp : Γ ⊢[PRAAx]
      mul p N N m (triangular p N m t D₁ X₁ T₁) (vertical p m t m D₂ zero) ≐
      vertical p m t m (mul p m m m D₁ D₂) zero := by
    refine hcol1.eqTrans (vertical_eq p m t m ?_
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero t t m T₁ h1))
    unfold LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.left
    exact (add_eq p m m (.eqRefl _)
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero m t m X₁ h1)).eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 (mul_lt m m m D₁ D₂ h1))
  have hdist := mul_horizontal_right (N := N) h1 hn (vertical_lt m D₂ zero h1 hn) (A := triangular p N m t D₁ X₁ T₁) (R := vertical p m t t X₂ T₂)
  exact hdist.eqTrans (horizontal_eq p N m hcol1_simp hcol2)

/-- The block-upper-triangular matrix with `unit` diagonals and zero corner equals `unit`. -/
theorem triangular_unit {p N m t : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] triangular p N m t (unit p m) zero (unit p t) ≐ unit p N := by
  have h1 := le_trans Common.one_le_two hp
  have hcols := horizontal_eta hp hn (unit_lt N h1)
  have hleft : Γ ⊢[PRAAx]
      mul p N N m (unit p N) (vertical p m t m (unit p m) zero) ≐ vertical p m t m (unit p m) zero :=
    unit_mul hp (vertical_lt m (unit p m) zero h1 hn)
  have hright : Γ ⊢[PRAAx]
      mul p N N t (unit p N) (vertical p m t t zero (unit p t)) ≐ vertical p m t t zero (unit p t) :=
    unit_mul hp (vertical_lt t zero (unit p t) h1 hn)
  exact (horizontal_eq p N m hleft hright).eqSymm.eqTrans hcols

/-- Extracting the four blocks of `triangular p N m t D X T` recovers `D, 0, X, T`. -/
theorem triangular_blocks {p N m t D X T : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m))
    (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) :
    let A := triangular p N m t D X T
    Γ ⊢[PRAAx]
      (topLeftBlock p N m t A ≐ D) ⋏
      (botLeftBlock p N m t A ≐ zero) ⋏
      (topRightBlock p N m t A ≐ X) ⋏
      (botRightBlock p N m t A ≐ T) := by
  have hL := vertical_lt m D zero h1 hn
  have hpos := size_pos_succ p N m h1
  have hrem : Γ ⊢[PRAAx] rem (triangular p N m t D X T) (size p N m) ≐ vertical p m t m D zero :=
    (congrAp2 remF (add_comm (vertical p m t m D zero) (vertical p m t t X T * size p N m)) (.eqRefl _)).eqTrans
      (pair_snd hpos hL)
  have hquo : Γ ⊢[PRAAx] quo (triangular p N m t D X T) (size p N m) ≐ vertical p m t t X T :=
    (congrAp2 quoF (add_comm (vertical p m t m D zero) (vertical p m t t X T * size p N m)) (.eqRefl _)).eqTrans
      (pair_fst hpos hL)
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (upperPart_congr_mat hrem).eqTrans (upper_vertical t zero h1 hD)
  · exact (lowerPart_congr_mat hrem).eqTrans (lower_vertical m D h1 (zero_lt t m h1))
  · exact (upperPart_congr_mat hquo).eqTrans (upper_vertical t T h1 hX)
  · exact (lowerPart_congr_mat hquo).eqTrans (lower_vertical m X h1 hT)

/-- `triangular p N m t` is injective on triples `(D, X, T)`. -/
theorem triangular_injective {p N m t D₁ X₁ T₁ D₂ X₂ T₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hD₁ : Γ ⊢[PRAAx] lt D₁ (size p m m)) (hX₁ : Γ ⊢[PRAAx] lt X₁ (size p m t)) (hT₁ : Γ ⊢[PRAAx] lt T₁ (size p t t))
    (hD₂ : Γ ⊢[PRAAx] lt D₂ (size p m m)) (hX₂ : Γ ⊢[PRAAx] lt X₂ (size p m t)) (hT₂ : Γ ⊢[PRAAx] lt T₂ (size p t t))
    (heq : Γ ⊢[PRAAx] triangular p N m t D₁ X₁ T₁ ≐ triangular p N m t D₂ X₂ T₂) :
    Γ ⊢[PRAAx] (D₁ ≐ D₂) ⋏ (X₁ ≐ X₂) ⋏ (T₁ ≐ T₂) := by
  have b1 := triangular_blocks h1 hn hD₁ hX₁ hT₁
  have b2 := triangular_blocks h1 hn hD₂ hX₂ hT₂
  refine .andI (b1.andE₁.eqSymm.eqTrans ((topLeftBlock_congr heq).eqTrans b2.andE₁))
    (.andI (b1.andE₂.andE₂.andE₁.eqSymm.eqTrans ((topRightBlock_congr heq).eqTrans b2.andE₂.andE₂.andE₁))
      (b1.andE₂.andE₂.andE₂.eqSymm.eqTrans ((botRightBlock_congr heq).eqTrans b2.andE₂.andE₂.andE₂)))

/-- Characterization of 2×2 block-upper-triangular matrices by vanishing of `botLeftBlock`,
together with exact `triangular` reconstruction. -/
theorem blockUpper2_iff_triangular {p N m t A : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    ((Γ ⊢[PRAAx] isBlockUpper2 p N m t A) ↔ (Γ ⊢[PRAAx] botLeftBlock p N m t A ≐ zero)) ∧
    ((Γ ⊢[PRAAx] botLeftBlock p N m t A ≐ zero) →
      (Γ ⊢[PRAAx] A ≐ triangular p N m t (topLeftBlock p N m t A)
        (topRightBlock p N m t A) (botRightBlock p N m t A))) := by
  have hparts := horizontal_parts h1 hn hA
  let L := rem A (size p N m)
  let R := quo A (size p N m)
  have hL_vp := vertical_parts h1 hn hparts.andE₁
  have hR_vp := vertical_parts h1 hn hparts.andE₂.andE₁
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hbu
    unfold isBlockUpper2 at hbu
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (lowerPart_lt m t m L h1) (zero_lt t m h1) ?_
    unfold agree sameColumn
    ipra_enter [hc, hi] with [h1, hn, hbu, hparts]
      using [subst_entry, subst_botLeftBlock, subst_size, subst_rem_local, subst_quo_local,
        subst_lowerPart, subst_lt, subst_le, subst_horizontal]
    let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
    let m'' := Syn.shift (Syn.shift m); let t'' := Syn.shift (Syn.shift t)
    let A'' := Syn.shift (Syn.shift A); let c : PTm (n + 2) := var 1; let i : PTm (n + 2) := var 0
    let L'' := rem A'' (size p'' N'' m''); let R'' := quo A'' (size p'' N'' m'')
    have hr_lt := bottom_index hn hi
    have h1e := lowerPart_at h1 hn hparts.andE₁ hi hc
    have h2e := horizontal_left L'' R'' h1 hr_lt hc
    have h3e := entry_congr_mat (p := p'') (N := N'') (r := m'' + i) (c := c) hparts.andE₂.andE₂
    have hrow_q := Prf.allE (m'' + i) hbu
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_le, subst_entry,
      subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at hrow_q
    have hcol_q := Prf.allE c ((hrow_q.impE hr_lt).impE (le_add_right m'' i))
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst, Fin.cases_zero] at hcol_q
    let Δ := lt i t'' :: lt c m'' :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hcol_q' : Δ ⊢[PRAAx] entry p'' N'' A'' (m'' + i) c ≐ zero := by
      have htmp := hcol_q.impE hc
      have h1idx : Syn.subst (Syn.inst c)
          (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases (m'' + i) var i_1)) 1) =
          m'' + i := by
        change Syn.subst (Syn.inst c) (Syn.subst (fun i => var i.succ) (m'' + i)) = m'' + i
        exact subst_inst_shift_raw c (m'' + i)
      rwa [h1idx] at htmp
    exact h1e.eqTrans (h2e.eqSymm.eqTrans (h3e.eqTrans (hcol_q'.eqTrans (entry_zero_mat_local (N := t'') (r := i) (c := c) h1).eqSymm)))
  · intro hbl
    unfold isBlockUpper2
    ipra_enter [hr, hmr, hc] with [h1, hn, hbl, hparts, hL_vp]
      using [subst_lt, subst_le, subst_entry, subst_rem_local, subst_quo_local, subst_size,
        subst_horizontal, subst_vertical, subst_upperPart, subst_lowerPart, subst_botLeftBlock]
    let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
    let m'' := Syn.shift (Syn.shift m); let t'' := Syn.shift (Syn.shift t)
    let A'' := Syn.shift (Syn.shift A); let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let L'' := rem A'' (size p'' N'' m''); let R'' := quo A'' (size p'' N'' m'')
    let i := monus r m''
    have hr_eq := eq_add_of_le hmr
    have hi : _ ⊢[PRAAx] lt i t'' :=
      Order.lt_of_add_lt_add_left (lt_congr hr_eq hn hr)
    have hA_e := entry_congr_mat (p := p'') (N := N'') (r := r) (c := c) hparts.andE₂.andE₂.eqSymm
    have hL_e := horizontal_left L'' R'' h1 hr hc
    have hvp_e := entry_congr_mat (p := p'') (N := N'') (r := r) (c := c) hL_vp.eqSymm
    have hbot := (entry_congr_row hr_eq).eqTrans
      (vertical_bottom (upperPart p'' m'' t'' m'' L'') (lowerPart p'' m'' t'' m'' L'') h1 hn hi hc)
    exact hA_e.eqTrans (hL_e.eqTrans (hvp_e.eqTrans
      (hbot.eqTrans ((entry_congr_mat hbl).eqTrans (entry_zero_mat_local h1)))))
  · intro hbl
    have hL_eq : Γ ⊢[PRAAx] L ≐ vertical p m t m (topLeftBlock p N m t A) zero :=
      hL_vp.eqSymm.eqTrans (vertical_eq p m t m (.eqRefl _) hbl)
    exact hparts.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p N m hL_eq hR_vp.eqSymm)

/-- A 2×2 block-upper-triangular matrix is invertible iff both diagonal blocks are invertible. -/
theorem triangular_isGL_iff {p N m t D X T : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m))
    (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) :
    (Γ ⊢[PRAAx] isGL p N (triangular p N m t D X T)) ↔
    (Γ ⊢[PRAAx] isGL p m D ⋏ isGL p t T) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  constructor
  · intro hgl
    have hDm : Γ ⊢[PRAAx] isGL p m D := .andI hD (triangular_frame hp.andE₁ hn hgl.andE₂)
    have hD_inv := frameInverse_spec hDm.andE₂
    have hA_inv := frameInverse_spec hgl.andE₂
    have hDR_base := reverse_inverse hp.andE₁ hD hD_inv.andE₂
    have hA_inv2 := hA_inv.andE₂
    have hT_frame : Γ ⊢[PRAAx] frameTest p t t T ≐ one := by
      refine frame_of_trivial_kernel hp hT ?_
      ipra_enter [hv, hTv] with [hp, h1, hn, hDR_base, hA_inv2]
        using [subst_size, subst_mul, subst_frameInverse, subst_triangular, subst_unit]
      let p' := Syn.shift p; let N' := Syn.shift N; let m' := Syn.shift m; let t' := Syn.shift t
      let D' := Syn.shift D; let X' := Syn.shift X; let T' := Syn.shift T; let v : PTm (n + 1) := var 0
      let u := minus p' (one * m')
        (mul p' m' m' one (frameInverse p' m' m' D') (mul p' m' t' one X' v))
      let w := vertical p' m' t' one u v
      let A' := triangular p' N' m' t' D' X' T'
      let LA := frameInverse p' N' N' A'
      let Δ := (mul p' t' t' one T' v ≐ zero) :: lt v (size p' t' one) :: List.map Fm.shift Γ
      have hmul_w : Δ ⊢[PRAAx] mul p' N' N' one A' w ≐ zero := by
        refine (triangular_mul one D' X' T' u v h1 hn).eqTrans ?_
        have htop : Δ ⊢[PRAAx]
            LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.left p' m' t' one X' (mul p' m' m' one D' u) v ≐ zero := by
          unfold LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.left
          have hass := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m' m' m' one D' (frameInverse p' m' m' D') (mul p' m' t' one X' v) h1).eqSymm.eqTrans
            ((mul_eq p' m' m' one hDR_base (.eqRefl (mul p' m' t' one X' v))).eqTrans (unit_mul hp.andE₁ (mul_lt m' t' one X' v h1)))
          have hDu := (mul_minus_right_local h1).eqTrans (minus_congr_mat hass)
          exact (add_eq p' m' one hDu (.eqRefl _)).eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m' one _ _ h1).eqTrans (add_minus_cancel_local h1))
        exact (vertical_eq p' m' t' one htop hTv).eqTrans (vertical_zero_local p' m' t' one h1 hn)
      have hw0 : Δ ⊢[PRAAx] w ≐ zero := by
        have hw_lt := vertical_lt one u v h1 hn
        exact (unit_mul hp.andE₁ hw_lt).eqSymm.eqTrans
          ((mul_eq p' N' N' one hA_inv2.eqSymm (.eqRefl w)).eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N' N' N' one LA A' w h1).eqTrans
              ((mul_eq p' N' N' one (.eqRefl LA) hmul_w).eqTrans
                (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' N' one LA h1))))
      exact (lower_vertical m' u h1 hv).eqSymm.eqTrans
        ((lowerPart_congr_mat hw0).eqTrans (lowerPart_zero_local h1 hn))
    exact .andI hDm (.andI hT hT_frame)
  · intro hpair
    have hD_inv := frameInverse_spec hpair.andE₁.andE₂
    have hT_inv := frameInverse_spec hpair.andE₂.andE₂
    let LD := frameInverse p m m D
    let LT := frameInverse p t t T
    let LX := minus p (t * m) (mul p m m t LD (mul p m t t X LT))
    let inv := triangular p N m t LD LX LT
    have hmul := triangular_mul_triangular h1 hn (D₁ := LD) (X₁ := LX) (T₁ := LT) (D₂ := D) (X₂ := X) (T₂ := T)
    have htop_left := hD_inv.andE₂
    have hbot_right := hT_inv.andE₂
    have htop_right : Γ ⊢[PRAAx] add p m t (mul p m m t LD X) (mul p m t t LX T) ≐ zero := by
      have ha1 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m m t t LD (mul p m t t X LT) T h1
      have ha2 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m t t t X LT T h1
      have hmid := (mul_eq p m t t (.eqRefl X) hT_inv.andE₂).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp.andE₁ hX)
      have hall := ha1.eqTrans (mul_eq p m m t (.eqRefl LD) (ha2.eqTrans hmid))
      have hterm := (mul_minus_left_local h1).eqTrans (minus_congr_mat hall)
      exact (add_eq p m t (.eqRefl (mul p m m t LD X)) hterm).eqTrans (add_minus_cancel_local h1)
    have hprod : Γ ⊢[PRAAx] mul p N N N inv (triangular p N m t D X T) ≐ unit p N :=
      hmul.eqTrans ((horizontal_eq p N m
        (vertical_eq p m t m htop_left (.eqRefl zero))
        (vertical_eq p m t t htop_right hbot_right)).eqTrans (triangular_unit hp.andE₁ hn))
    have hA_lt : Γ ⊢[PRAAx] lt (triangular p N m t D X T) (size p N N) := by
      unfold triangular
      exact horizontal_lt hn (vertical_lt m D zero h1 hn) (vertical_lt t X T h1 hn)
    have hinv_lt : Γ ⊢[PRAAx] lt inv (size p N N) := by
      unfold inv triangular
      exact horizontal_lt hn (vertical_lt m LD zero h1 hn) (vertical_lt t LX LT h1 hn)
    exact isGL_of_left_inv hA_lt hinv_lt hprod

/-! ## Section 4 — 2×2 block-upper-triangular `GL` cardinality and unipotent action -/

private def blockUpperGLInd : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  frameTest p N N (var 0) * eqb (botLeftBlock p N m t (var 0)) zero

private def blockUpperData (p N m t : PTm n) : PTm n := pairT (pairT p N) (pairT m t)

ipra_subst blockUpperData

private theorem blockUpperGLInd_at (p N m t A : PTm n) :
    Γ ⊢[PRAAx] inst2 blockUpperGLInd A (blockUpperData p N m t) ≐
      frameTest p N N A * eqb (botLeftBlock p N m t A) zero := by
  ipra_eval [blockUpperGLInd, blockUpperData, subst_frameTest, subst_eqb, subst_botLeftBlock]

private def triTripleGLInd : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  let smm := size p m m
  let smt := size p m t
  let D := rem (var 0) smm
  let q := quo (var 0) smm
  let T := quo q smt
  frameTest p m m D * (one * frameTest p t t T)

private def triTailGLInd : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  let smt := size p m t
  let T := quo (var 0) smt
  one * frameTest p t t T

private theorem triTripleGLInd_at (p N m t c : PTm n) :
    Γ ⊢[PRAAx] inst2 triTripleGLInd c (blockUpperData p N m t) ≐
      frameTest p m m (rem c (size p m m)) *
      (one * frameTest p t t (quo (quo c (size p m m)) (size p m t))) := by
  ipra_eval [triTripleGLInd, blockUpperData, subst_frameTest, subst_size, subst_rem_local, subst_quo_local]

private theorem triTailGLInd_at (p N m t q : PTm n) :
    Γ ⊢[PRAAx] inst2 triTailGLInd q (blockUpperData p N m t) ≐
      one * frameTest p t t (quo q (size p m t)) := by
  ipra_eval [triTailGLInd, blockUpperData, subst_frameTest, subst_size, subst_quo_local]

private def triEncBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  topLeftBlock p N m t (var 0) +
    size p m m * (topRightBlock p N m t (var 0) + size p m t * botRightBlock p N m t (var 0))

private def triDecBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  let smm := size p m m
  let smt := size p m t
  let D := rem (var 0) smm
  let q := quo (var 0) smm
  let X := rem q smt
  let T := quo q smt
  triangular p N m t D X T

private theorem triEncBody_at (p N m t A : PTm n) :
    Γ ⊢[PRAAx] inst2 triEncBody A (blockUpperData p N m t) ≐
      topLeftBlock p N m t A +
        size p m m * (topRightBlock p N m t A + size p m t * botRightBlock p N m t A) := by
  ipra_eval [triEncBody, blockUpperData, subst_topLeftBlock, subst_topRightBlock,
    subst_botRightBlock, subst_size]

private theorem triDecBody_at (p N m t c : PTm n) :
    Γ ⊢[PRAAx] inst2 triDecBody c (blockUpperData p N m t) ≐
      triangular p N m t (rem c (size p m m))
        (rem (quo c (size p m m)) (size p m t))
        (quo (quo c (size p m m)) (size p m t)) := by
  ipra_eval [triDecBody, blockUpperData, subst_triangular, subst_size, subst_rem_local, subst_quo_local]

/-- Exact cardinality of the 2×2 block-upper-triangular subgroup of `GL_N(𝔽_p)` (`N = m + t`):
`glOrder p m * glOrder p t * p^(m * t)`. -/
theorem blockUpper2_gl_card {p N m t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] rank blockUpperGLInd (size p N N) (blockUpperData p N m t) ≐
      glOrder p m * glOrder p t * pw p (m * t) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let smm := size p m m
  let smt := size p m t
  let stt := size p t t
  have hreidx : Γ ⊢[PRAAx]
      rank blockUpperGLInd (size p N N) (blockUpperData p N m t) ≐
      rank triTripleGLInd (smm * (smt * stt)) (blockUpperData p N m t) := by
    dsimp only [smm, smt, stt]
    refine rank_eq_via (F := triEncBody) (G := triDecBody)
      (u := blockUpperData p N m t) (v := blockUpperData p N m t) ?_ ?_
    · unfold retractsVia
      ipra_enter [hA, hne] with [hp, h1, hn]
        using [subst_size, subst_blockUpperData, subst_inst2]
      let p' := Syn.shift p; let N' := Syn.shift N; let m' := Syn.shift m; let t' := Syn.shift t
      let smm' := size p' m' m'; let smt' := size p' m' t'; let stt' := size p' t' t'
      let A : PTm (n + 1) := var 0
      let D := topLeftBlock p' N' m' t' A
      let B := botLeftBlock p' N' m' t' A
      let X := topRightBlock p' N' m' t' A
      let T := botRightBlock p' N' m' t' A
      let Δ := neg (inst2 blockUpperGLInd A (blockUpperData p' N' m' t') ≐ zero) ::
        lt A (size p' N' N') :: List.map Fm.shift Γ
      have hat := blockUpperGLInd_at (Γ := Δ) p' N' m' t' A
      have hboth : Δ ⊢[PRAAx] frameTest p' N' N' A ≐ one ⋏ eqb B zero ≐ one := by
        refine .orE (frameTest_cases p' N' N' A) ?_ ?_
        · exact .botE _ (hne.wk.impE (hat.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl (eqb B zero))).eqTrans (zero_mul (eqb B zero)))))
        · refine .orE (eqb_cases_local B zero) ?_ (.andI Prf.hyp1 Prf.hyp0)
          exact .botE _ (hne.wk.wk.impE (hat.wk.wk.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (mul_zero one))))
      have hB0 := Common.eq_of_eqb hboth.andE₂
      have hA_tri := (blockUpper2_iff_triangular h1 hn hA).2 hB0
      have hD_lt := upperPart_lt m' t' m' (rem A (size p' N' m')) h1
      have hX_lt := upperPart_lt m' t' t' (quo A (size p' N' m')) h1
      have hT_lt := lowerPart_lt m' t' t' (quo A (size p' N' m')) h1
      have hDT_gl := (triangular_isGL_iff hp hn hD_lt hX_lt hT_lt).mp
        (.andI (lt_congr hA_tri (.eqRefl _) hA) ((frameTest_congr_mat hA_tri).eqSymm.eqTrans hboth.andE₁))
      have henc := triEncBody_at (Γ := Δ) p' N' m' t' A
      let q := X + smt' * T
      let c := D + smm' * q
      have hq_lt : Δ ⊢[PRAAx] lt q (smt' * stt') := by
        have hstep : Δ ⊢[PRAAx] lt (X + smt' * T) (smt' + smt' * T) :=
          le_congr (succ_add X (smt' * T)) (.eqRefl _) (add_le_add_right (smt' * T) hX_lt)
        have hbound : Δ ⊢[PRAAx] le (smt' * succ T) (smt' * stt') := mul_le_mul_left smt' hT_lt
        exact lt_of_lt_of_le (lt_congr (.eqRefl _) ((add_comm smt' (smt' * T)).eqTrans (mul_succ smt' T).eqSymm) hstep) hbound
      have hc_lt : Δ ⊢[PRAAx] lt c (smm' * (smt' * stt')) := by
        have hstep : Δ ⊢[PRAAx] lt (D + smm' * q) (smm' + smm' * q) :=
          le_congr (succ_add D (smm' * q)) (.eqRefl _) (add_le_add_right (smm' * q) hD_lt)
        have hbound : Δ ⊢[PRAAx] le (smm' * succ q) (smm' * (smt' * stt')) := mul_le_mul_left smm' hq_lt
        exact lt_of_lt_of_le (lt_congr (.eqRefl _) ((add_comm smm' (smm' * q)).eqTrans (mul_succ smm' q).eqSymm) hstep) hbound
      have hp_smm := size_pos_succ p' m' m' h1
      have hp_smt := size_pos_succ p' m' t' h1
      have hc_eq : Δ ⊢[PRAAx] c ≐ q * smm' + D :=
        (add_comm D (smm' * q)).eqTrans (congrAdd (mul_comm smm' q) (.eqRefl D))
      have hq_eq : Δ ⊢[PRAAx] q ≐ T * smt' + X :=
        (add_comm X (smt' * T)).eqTrans (congrAdd (mul_comm smt' T) (.eqRefl X))
      have hrem_c : Δ ⊢[PRAAx] rem c smm' ≐ D :=
        (congrAp2 remF hc_eq (.eqRefl _)).eqTrans (pair_snd hp_smm hD_lt)
      have hquo_c : Δ ⊢[PRAAx] quo c smm' ≐ q :=
        (congrAp2 quoF hc_eq (.eqRefl _)).eqTrans (pair_fst hp_smm hD_lt)
      have hrem_q : Δ ⊢[PRAAx] rem (quo c smm') smt' ≐ X :=
        (congrAp2 remF hquo_c (.eqRefl _)).eqTrans
          ((congrAp2 remF hq_eq (.eqRefl _)).eqTrans (pair_snd hp_smt hX_lt))
      have hquo_q : Δ ⊢[PRAAx] quo (quo c smm') smt' ≐ T :=
        (congrAp2 quoF hquo_c (.eqRefl _)).eqTrans
          ((congrAp2 quoF hq_eq (.eqRefl _)).eqTrans (pair_fst hp_smt hX_lt))
      have hL_ne : Δ ⊢[PRAAx] neg (inst2 triTripleGLInd c (blockUpperData p' N' m' t') ≐ zero) := by
        have hval := (triTripleGLInd_at p' N' m' t' c).eqTrans
          ((congrMul (frameTest_congr_mat hrem_c |>.eqTrans hDT_gl.andE₁.andE₂)
            ((one_mul _).eqTrans ((frameTest_congr_mat hquo_q).eqTrans hDT_gl.andE₂.andE₂))).eqTrans (Common.mul_one_right one))
        exact .impI (one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
      have hdec := (congrInst2 triDecBody henc (.eqRefl _)).eqTrans
        ((triDecBody_at p' N' m' t' c).eqTrans
          ((horizontal_eq p' N' m'
            (vertical_eq p' m' t' m' hrem_c (.eqRefl zero))
            (vertical_eq p' m' t' t' hrem_q hquo_q)).eqTrans hA_tri.eqSymm))
      exact .andI (lt_congr henc.eqSymm (.eqRefl _) hc_lt)
        (.andI (.impI (hL_ne.wk.impE ((congrInst2 triTripleGLInd henc.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))) hdec)
    · unfold retractsVia
      ipra_enter [hc, hne] with [hp, h1, hn]
        using [subst_size, subst_blockUpperData, subst_inst2]
      let p' := Syn.shift p; let N' := Syn.shift N; let m' := Syn.shift m; let t' := Syn.shift t
      let smm' := size p' m' m'; let smt' := size p' m' t'; let stt' := size p' t' t'
      let c : PTm (n + 1) := var 0
      let D := rem c smm'
      let q := quo c smm'
      let X := rem q smt'
      let T := quo q smt'
      have hp_smm := size_pos_succ p' m' m' h1
      have hp_smt := size_pos_succ p' m' t' h1
      have hD_lt : _ ⊢[PRAAx] lt D smm' := (div_mod_at (x := c) hp_smm).andE₂
      have hq_lt : _ ⊢[PRAAx] lt q (smt' * stt') := fst_lt hp_smm (lt_congr (.eqRefl c) (mul_comm smm' (smt' * stt')) hc)
      have hX_lt : _ ⊢[PRAAx] lt X smt' := (div_mod_at (x := q) hp_smt).andE₂
      have hT_lt : _ ⊢[PRAAx] lt T stt' := fst_lt hp_smt (lt_congr (.eqRefl q) (mul_comm smt' stt') hq_lt)
      let Δ := neg (inst2 triTripleGLInd c (blockUpperData p' N' m' t') ≐ zero) ::
        lt c (smm' * (smt' * stt')) :: List.map Fm.shift Γ
      have hat := triTripleGLInd_at (Γ := Δ) p' N' m' t' c
      have hDT : Δ ⊢[PRAAx] frameTest p' m' m' D ≐ one ⋏ frameTest p' t' t' T ≐ one := by
        refine .orE (frameTest_cases p' m' m' D) ?_ ?_
        · exact .botE _ (hne.wk.impE (hat.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))))
        · refine .orE (frameTest_cases p' t' t' T) ?_ (.andI Prf.hyp1 Prf.hyp0)
          exact .botE _ (hne.wk.wk.impE (hat.wk.wk.eqTrans
            ((congrMul Prf.hyp1 ((one_mul _).eqTrans Prf.hyp0)).eqTrans (mul_zero one))))
      have hA_gl := (triangular_isGL_iff hp hn hD_lt hX_lt hT_lt).mpr
        (.andI (.andI hD_lt hDT.andE₁) (.andI hT_lt hDT.andE₂))
      have hdec := triDecBody_at (Γ := Δ) p' N' m' t' c
      let A := triangular p' N' m' t' D X T
      have hblks := triangular_blocks h1 hn hD_lt hX_lt hT_lt
      have hK_ne : Δ ⊢[PRAAx] neg (inst2 blockUpperGLInd A (blockUpperData p' N' m' t') ≐ zero) := by
        have hval := (blockUpperGLInd_at (Γ := Δ) p' N' m' t' A).eqTrans
          ((congrMul hA_gl.andE₂ (eqb_of_eq hblks.andE₂.andE₁)).eqTrans (Common.mul_one_right one))
        exact .impI (one_ne_zero _ (hval.wk.eqSymm.eqTrans Prf.hyp0))
      have henc := (congrInst2 triEncBody hdec (.eqRefl _)).eqTrans
        ((triEncBody_at (Γ := Δ) p' N' m' t' A).eqTrans
          ((congrAdd hblks.andE₁
            (congrMul (.eqRefl smm') (congrAdd hblks.andE₂.andE₂.andE₁ (congrMul (.eqRefl smt') hblks.andE₂.andE₂.andE₂)))).eqTrans
            ((congrAdd (.eqRefl D) (congrMul (.eqRefl smm') ((add_comm X (smt' * T)).eqTrans ((congrAdd (mul_comm smt' T) (.eqRefl X)).eqTrans (pair_eta hp_smt q).eqSymm)))).eqTrans
              ((add_comm D (smm' * q)).eqTrans ((congrAdd (mul_comm smm' q) (.eqRefl D)).eqTrans (pair_eta hp_smm c).eqSymm)))))
      exact .andI (lt_congr hdec.eqSymm (.eqRefl _) hA_gl.andE₁)
        (.andI (.impI (hK_ne.wk.impE ((congrInst2 blockUpperGLInd hdec.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))) henc)
  have hfact : Γ ⊢[PRAAx]
      rank triTripleGLInd (smm * (smt * stt)) (blockUpperData p N m t) ≐
      frameCount p m m * (smt * frameCount p t t) := by
    dsimp only [smm, smt, stt]
    have hmul1 : Γ ⊢[PRAAx] size p m m * (size p m t * size p t t) ≐ (size p m t * size p t t) * size p m m := mul_comm _ _
    have h1_step := LeanProofs.IPRA.Foundations.Grid.step (F := sgB triTripleGLInd) (G := frameIndBody) (H := triTailGLInd)
      (N := size p m t * size p t t) (m := size p m m) (x := frameIndData p m m) (y := blockUpperData p N m t) (z := blockUpperData p N m t)
      (pw_one_le (pw_one_le h1 m) m) ?_
    · have hmul2 : Γ ⊢[PRAAx] size p m t * size p t t ≐ size p t t * size p m t := mul_comm _ _
      have h2_step := LeanProofs.IPRA.Foundations.Grid.step (F := triTailGLInd) (G := (one : PTm 2)) (H := frameIndBody)
        (N := size p t t) (m := size p m t) (x := zero) (y := frameIndData p t t) (z := blockUpperData p N m t)
        (pw_one_le (pw_one_le h1 m) t) ?_
      · exact (congrAp2 (sumF (sgB triTripleGLInd)) hmul1 (.eqRefl _)).eqTrans
          (h1_step.eqTrans (congrMul (.eqRefl _)
            ((congrAp2 (sumF triTailGLInd) hmul2 (.eqRefl _)).eqTrans
              (h2_step.eqTrans (congrMul (sum_one_body (size p m t) zero) (.eqRefl _))))))
      · ipra_enter [_hq] using [subst_blockUpperData, subst_frameIndData, subst_size, subst_quo_local, subst_inst2]
        let p' := Syn.shift p; let N' := Syn.shift N; let m' := Syn.shift m; let t' := Syn.shift t
        let q : PTm (n + 1) := var 0
        refine (triTailGLInd_at p' N' m' t' q).eqTrans (congrMul ?_ (frameIndBody_at p' t' t' (quo q (size p' m' t'))).eqSymm)
        simp [inst2]; exact .eqRefl _
    · ipra_enter [_hc] using [subst_blockUpperData, subst_frameIndData, subst_size, subst_rem_local, subst_quo_local, subst_inst2]
      let p' := Syn.shift p; let N' := Syn.shift N; let m' := Syn.shift m; let t' := Syn.shift t
      let c : PTm (n + 1) := var 0
      let smm' := size p' m' m'; let smt' := size p' m' t'
      let Δ := lt c ((smt' * size p' t' t') * smm') :: List.map Fm.shift Γ
      have hat1 : Δ ⊢[PRAAx] inst2 (sgB triTripleGLInd) c (blockUpperData p' N' m' t') ≐
          Signum.sg (inst2 triTripleGLInd c (blockUpperData p' N' m' t')) := by
        rw [inst2_sgB]; exact .eqRefl _
      have hat := hat1.eqTrans (sg_congr (triTripleGLInd_at (Γ := Δ) p' N' m' t' c))
      have hval : Δ ⊢[PRAAx] Signum.sg (frameTest p' m' m' (rem c smm') *
          (one * frameTest p' t' t' (quo (quo c smm') smt'))) ≐
          frameTest p' m' m' (rem c smm') * (one * frameTest p' t' t' (quo (quo c smm') smt')) := by
        let ft1 := frameTest p' m' m' (rem c smm')
        let ft2 := frameTest p' t' t' (quo (quo c smm') smt')
        refine .orE (frameTest_cases p' m' m' (rem c smm')) ?_ ?_
        · let Δ0 := (ft1 ≐ zero) :: Δ
          have h0 : Δ0 ⊢[PRAAx] ft1 * (one * ft2) ≐ zero :=
            (congrMul Prf.hyp0 (.eqRefl (one * ft2))).eqTrans (zero_mul (one * ft2))
          exact (sg_congr h0).eqTrans (Signum.sg_zero.eqTrans h0.eqSymm)
        · let Δ1 := (ft1 ≐ one) :: Δ
          refine .orE (frameTest_cases p' t' t' (quo (quo c smm') smt')) ?_ ?_
          · let Δ10 := (ft2 ≐ zero) :: Δ1
            have h0 : Δ10 ⊢[PRAAx] ft1 * (one * ft2) ≐ zero :=
              (congrMul Prf.hyp1 ((one_mul ft2).eqTrans Prf.hyp0)).eqTrans (mul_zero one)
            exact (sg_congr h0).eqTrans (Signum.sg_zero.eqTrans h0.eqSymm)
          · let Δ11 := (ft2 ≐ one) :: Δ1
            have h1v : Δ11 ⊢[PRAAx] ft1 * (one * ft2) ≐ one :=
              (congrMul Prf.hyp1 ((one_mul ft2).eqTrans Prf.hyp0)).eqTrans (Common.mul_one_right one)
            exact (sg_congr h1v).eqTrans ((Signum.sg_succ zero).eqTrans h1v.eqSymm)
      exact hat.eqTrans (hval.eqTrans (congrMul (frameIndBody_at p' m' m' _).eqSymm (triTailGLInd_at p' N' m' t' _).eqSymm))
  have hm_gl := glCount_eq_glOrder p m hp
  have ht_gl := glCount_eq_glOrder p t hp
  exact hreidx.eqTrans (hfact.eqTrans
    ((congrMul hm_gl (congrMul (size_eq_pw_mul p m t) ht_gl)).eqTrans (by ipra_ring)))

/-- Right multiplication by a block unitriangular matrix shifts `X ↦ D Y + X`. -/
theorem unipotent_right_mul {p N m t D X T Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m)) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N m t D X T) (triangular p N m t (unit p m) Y (unit p t)) ≐
      triangular p N m t D (add p m t (mul p m m t D Y) X) T := by
  have h1 := le_trans Common.one_le_two hp
  have hmul := triangular_mul_triangular h1 hn (D₁ := D) (X₁ := X) (T₁ := T)
    (D₂ := unit p m) (X₂ := Y) (T₂ := unit p t)
  exact hmul.eqTrans (horizontal_eq p N m
    (vertical_eq p m t m (mul_unit hp hD) (.eqRefl zero))
    (vertical_eq p m t t (add_eq p m t (.eqRefl _) (mul_unit hp hX)) (mul_unit hp hT)))

/-- Left multiplication by a block unitriangular matrix shifts `X ↦ Y T + X`. -/
theorem unipotent_left_mul {p N m t D X T Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m)) (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N m t (unit p m) Y (unit p t)) (triangular p N m t D X T) ≐
      triangular p N m t D (add p m t (mul p m t t Y T) X) T := by
  have h1 := le_trans Common.one_le_two hp
  have hmul := triangular_mul_triangular h1 hn (D₁ := unit p m) (X₁ := Y) (T₁ := unit p t)
    (D₂ := D) (X₂ := X) (T₂ := T)
  exact hmul.eqTrans (horizontal_eq p N m
    (vertical_eq p m t m (unit_mul hp hD) (.eqRefl zero))
    (vertical_eq p m t t ((add_eq p m t (unit_mul hp hX) (.eqRefl _)).eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m t _ _ h1))
      (unit_mul hp hT)))

private def leftAffineBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let t := sndT (sndT (fstT a))
  let D := fstT (sndT a)
  let X := sndT (sndT a)
  add p m t (mul p m m t D (var 0)) X

private def leftAffineInvBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let t := sndT (sndT (fstT a))
  let D := fstT (sndT a)
  let X := sndT (sndT a)
  mul p m m t (frameInverse p m m D) (add p m t (var 0) (minus p (t * m) X))

private def rightAffineBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let t := sndT (sndT (fstT a))
  let T := fstT (sndT a)
  let X := sndT (sndT a)
  add p m t (mul p m t t (var 0) T) X

private def rightAffineInvBody : PTm 2 :=
  let a := var 1
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let t := sndT (sndT (fstT a))
  let T := fstT (sndT a)
  let X := sndT (sndT a)
  mul p m t t (add p m t (var 0) (minus p (t * m) X)) (frameInverse p t t T)

private def affineData (p m t M X : PTm n) : PTm n :=
  pairT (pairT p (pairT m t)) (pairT M X)

ipra_subst affineData

private theorem leftAffineBody_at (p m t D X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 leftAffineBody Y (affineData p m t D X) ≐
      add p m t (mul p m m t D Y) X := by
  ipra_eval [leftAffineBody, affineData, subst_add, subst_mul]

private theorem leftAffineInvBody_at (p m t D X Z : PTm n) :
    Γ ⊢[PRAAx] inst2 leftAffineInvBody Z (affineData p m t D X) ≐
      mul p m m t (frameInverse p m m D) (add p m t Z (minus p (t * m) X)) := by
  ipra_eval [leftAffineInvBody, affineData, subst_add, subst_mul, subst_frameInverse, subst_minus]

private theorem rightAffineBody_at (p m t T X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 rightAffineBody Y (affineData p m t T X) ≐
      add p m t (mul p m t t Y T) X := by
  ipra_eval [rightAffineBody, affineData, subst_add, subst_mul]

private theorem rightAffineInvBody_at (p m t T X Z : PTm n) :
    Γ ⊢[PRAAx] inst2 rightAffineInvBody Z (affineData p m t T X) ≐
      mul p m t t (add p m t Z (minus p (t * m) X)) (frameInverse p t t T) := by
  ipra_eval [rightAffineInvBody, affineData, subst_add, subst_mul, subst_frameInverse, subst_minus]

/-- Left affine coset map `Y ↦ D Y + X` permutes `M_{m × t}(𝔽_p)` when `D ∈ GL_m(𝔽_p)`. -/
theorem unipotent_left_coset_permutes {p m t D X : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] isGL p m D)
    (hX : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] permutes leftAffineBody leftAffineInvBody (size p m t) (affineData p m t D X) := by
  have _ := hX
  have h1 := le_trans Common.one_le_two hp
  have hb := (isGL_iff_basisChange hp).mp hD
  have hLD := hb.andE₂.andE₂
  have hDL := basisChange_reverse hp hb
  apply of_embeddings (M := size p m t)
  · unfold embeds
    ipra_enter [hY] with [hp, h1, hLD]
      using [subst_size, subst_affineData, subst_inst2, subst_mul, subst_frameInverse, subst_unit]
    let p' := Syn.shift p; let m' := Syn.shift m; let t' := Syn.shift t
    let D' := Syn.shift D; let X' := Syn.shift X; let Y : PTm (n + 1) := var 0
    have hlt_sum := add_lt m' t' (mul p' m' m' t' D' Y) X' h1
    have hf := leftAffineBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' D' X' Y
    have hg := leftAffineInvBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' D' X' (add p' m' t' (mul p' m' m' t' D' Y) X')
    refine .andI (lt_congr hf.eqSymm (.eqRefl _) hlt_sum) ?_
    refine (congrInst2 leftAffineInvBody hf (.eqRefl _)).eqTrans (hg.eqTrans ?_)
    exact (mul_eq p' m' m' t' (.eqRefl _) (add_minus_add_cancel h1 (mul_lt m' m' t' D' Y h1))).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m' m' m' t' (frameInverse p' m' m' D') D' Y h1).eqSymm.eqTrans
        ((mul_eq p' m' m' t' hLD (.eqRefl Y)).eqTrans (unit_mul hp hY)))
  · unfold embeds
    ipra_enter [hY] with [hp, h1, hDL]
      using [subst_size, subst_affineData, subst_inst2, subst_mul, subst_frameInverse, subst_unit]
    let p' := Syn.shift p; let m' := Syn.shift m; let t' := Syn.shift t
    let D' := Syn.shift D; let X' := Syn.shift X; let Y : PTm (n + 1) := var 0
    have hg := leftAffineInvBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' D' X' Y
    have hf := leftAffineBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' D' X'
      (mul p' m' m' t' (frameInverse p' m' m' D') (add p' m' t' Y (minus p' (t' * m') X')))
    refine .andI (lt_congr hg.eqSymm (.eqRefl _) (mul_lt m' m' t' _ _ h1)) ?_
    refine (congrInst2 leftAffineBody hg (.eqRefl _)).eqTrans (hf.eqTrans ?_)
    exact (add_eq p' m' t'
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m' m' m' t' D' (frameInverse p' m' m' D') (add p' m' t' Y (minus p' (t' * m') X')) h1).eqSymm.eqTrans
        ((mul_eq p' m' m' t' hDL (.eqRefl _)).eqTrans (unit_mul hp (add_lt m' t' Y _ h1))))
      (.eqRefl X')).eqTrans (add_minus_right_cancel h1 hY)

/-- Right affine coset map `Y ↦ Y T + X` permutes `M_{m × t}(𝔽_p)` when `T ∈ GL_t(𝔽_p)`. -/
theorem unipotent_right_coset_permutes {p m t T X : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hT : Γ ⊢[PRAAx] isGL p t T)
    (hX : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] permutes rightAffineBody rightAffineInvBody (size p m t) (affineData p m t T X) := by
  have _ := hX
  have h1 := le_trans Common.one_le_two hp
  have hb := (isGL_iff_basisChange hp).mp hT
  have hLT := hb.andE₂.andE₂
  have hTL := basisChange_reverse hp hb
  apply of_embeddings (M := size p m t)
  · unfold embeds
    ipra_enter [hY] with [hp, h1, hTL]
      using [subst_size, subst_affineData, subst_inst2, subst_mul, subst_frameInverse, subst_unit]
    let p' := Syn.shift p; let m' := Syn.shift m; let t' := Syn.shift t
    let T' := Syn.shift T; let X' := Syn.shift X; let Y : PTm (n + 1) := var 0
    have hlt_sum := add_lt m' t' (mul p' m' t' t' Y T') X' h1
    have hf := rightAffineBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' T' X' Y
    have hg := rightAffineInvBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' T' X' (add p' m' t' (mul p' m' t' t' Y T') X')
    refine .andI (lt_congr hf.eqSymm (.eqRefl _) hlt_sum) ?_
    refine (congrInst2 rightAffineInvBody hf (.eqRefl _)).eqTrans (hg.eqTrans ?_)
    exact (mul_eq p' m' t' t' (add_minus_add_cancel h1 (mul_lt m' t' t' Y T' h1)) (.eqRefl _)).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m' t' t' t' Y T' (frameInverse p' t' t' T') h1).eqTrans
        ((mul_eq p' m' t' t' (.eqRefl Y) hTL).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp hY)))
  · unfold embeds
    ipra_enter [hY] with [hp, h1, hLT]
      using [subst_size, subst_affineData, subst_inst2, subst_mul, subst_frameInverse, subst_unit]
    let p' := Syn.shift p; let m' := Syn.shift m; let t' := Syn.shift t
    let T' := Syn.shift T; let X' := Syn.shift X; let Y : PTm (n + 1) := var 0
    have hg := rightAffineInvBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' T' X' Y
    have hf := rightAffineBody_at (Γ := lt Y (size p' m' t') :: List.map Fm.shift Γ) p' m' t' T' X'
      (mul p' m' t' t' (add p' m' t' Y (minus p' (t' * m') X')) (frameInverse p' t' t' T'))
    refine .andI (lt_congr hg.eqSymm (.eqRefl _) (mul_lt m' t' t' _ _ h1)) ?_
    refine (congrInst2 rightAffineBody hg (.eqRefl _)).eqTrans (hf.eqTrans ?_)
    exact (add_eq p' m' t'
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc m' t' t' t' (add p' m' t' Y (minus p' (t' * m') X')) (frameInverse p' t' t' T') T' h1).eqTrans
        ((mul_eq p' m' t' t' (.eqRefl _) hLT).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_unit hp (add_lt m' t' Y _ h1))))
      (.eqRefl X')).eqTrans (add_minus_right_cancel h1 hY)

#print axioms isGL_of_left_inv
#print axioms isGL_iff_basisChange
#print axioms isGL_unit
#print axioms isGL_mul
#print axioms isGL_inv
#print axioms isGL_conjugate_iff
#print axioms frameCount_zero
#print axioms frameCount_succ
#print axioms frameCount_eq_qFalling
#print axioms glCount_eq_glOrder
#print axioms triangular_mul_triangular
#print axioms triangular_unit
#print axioms triangular_blocks
#print axioms triangular_injective
#print axioms blockUpper2_iff_triangular
#print axioms triangular_isGL_iff
#print axioms blockUpper2_gl_card
#print axioms unipotent_right_mul
#print axioms unipotent_left_mul
#print axioms unipotent_left_coset_permutes
#print axioms unipotent_right_coset_permutes

end LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
