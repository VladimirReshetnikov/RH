import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.BinderTactics

/-!
# Domain Automation for Finite Gaussian-Rational and Rational Sums

Zero-fan-out leaf tactic module anchored at
`Analysis/LinearAlgebra/Matrices/GaussianRationalMatrixFiniteSums`,
`Analysis/RationalArithmetic/Distances/MetricTactics`, and `Core/BinderTactics`.

All Gaussian-rational sum and arithmetic operators (`sum`, `row`, `column`, `rowFirst`,
`columnFirst`, `deltaSum`, `qzero`, `qadd`, `qsub`, `qmul`, `qnegative`, `natScale`, `bounded`,
`distanceBounded`, `termsEqual`, `zeroTerms`, `RationalFiniteSum.sum`, `RationalArgmin.rationalLE`)
are treated as opaque constructors — never expanded with default `whnf` or default `isDefEq`.

Provides seven user-facing tactic families:

* `ipra_qsum_congr ([hi])? (with [c₁, …])? (using [d₁, …])?` (alias `ipra_qsum_zero`):
  compiles linear combinations of Gaussian-rational sums (`sum`, `row`, `column`, `rowFirst`,
  `columnFirst`, `deltaSum`, `qmul`, `natScale`, `qadd`, `qsub`, `qnegative`, `qzero`, plus
  `using [d]` wrappers) on both sides, reconciles bounds via `sum_index_congr`, reduces to a
  single bounded pointwise subgoal via `sum_congr_bounded`, peels all structural readback layers
  (`row_entry`, `column_entry`, `row_sum_at`, `column_sum_at`, `multiply_body_at`, `pair_add_at`,
  `offset_at`, `inst2_shiftBody`, `negative_body_at`, `inst2_recodeBody`, `delta_body_at`, etc.)
  via direct kernel lemma composition (without `simp`), and enters the shifted context with
  automatic `ipra_enter`-style hypothesis carrying (excluding `@[simp] row_body_at` /
  `column_body_at` / `row_sum_body_at` / `column_sum_body_at`). Also handles direct
  `termsEqual`, `zeroTerms`, `RationalFiniteSum.sum_ext`, and `RationalFiniteSum.sum_monotone`.
* `ipra_qsum_fubini (←)? (at h)? (using [d₁, …])?`:
  rewrites `rowFirst a N M x ↔ columnFirst a N M x` in the goal or `at h` (including inside
  `qmul`/`qadd`/`qsub`/`qnegative`/`natScale`/`bounded`/`distanceBounded` and `using [d]` wrappers).
* `ipra_qsum_split (with h | A B)? (at h)? (using [d₁, …])?`:
  splits Gaussian sums at additive bounds `A + B`, block products `succ j * R` / `R * succ j`,
  proven decompositions `h : N ≐ A + B`, inequalities `h : le A N`, or explicit `A B`.
* `ipra_qsum_shift (with [h₁, …])? (at h)? (using [d₁, …])?`:
  peels the `i = 0` term from `sum f (succ M) x` (or `N ≐ succ M` via `with [...]`), applies
  readback to the `zero` term, and collapses `qadd qzero _` automatically when `with [...]`
  supplies a vanishing proof for the `zero` term.
* `ipra_qsum_cut (from hAN)? ([hi (, hle)?])? (with [c₁, …])? (using [d₁, …])?`:
  drops vanishing tails (`sum f X x ≐ sum f A x`, in either `lt`/`le` two-premise or offset
  one-premise form) and vanishing heads (`sum f (A + B) x ≐ sum (offB f) B (pairT A x)`).
* `ipra_qsum_dist (A D)? ([hi])? (with [c₁, …])? (using [d₁, …])?` (alias `ipra_qsum_bound`):
  reduces `distanceBounded LHS RHS R D` and `bounded LHS R D` over compiled Gaussian sums to
  a clean pointwise distance/magnitude subgoal with automatic denominator positivity and radius
  reconciliation.
* `ipra_qsum_unfold (at h)? (using [d₁, …])?`:
  single-pass unfolding of Gaussian and scalar rational sum redexes (`sum_zero`, `sum_succ`,
  `row_zero`/`row_succ`, `column_zero`/`column_succ`, `row_first_*`, `column_first_*`,
  `sum_multiply`, `sum_add`, `pair_sum_add`, `sum_negative`, `sum_recode`,
  `RationalFiniteSum.sum_zero`/`sum_succ`) with canonical-zero cleanup.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.QSumTactics

open LeanProofs.IPRA
open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred num)

open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (qzero qadd qmul canonical qadd_canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (qnegative qsub bounded distanceBounded qnegative_canonical qsub_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qsub_congr qzero_add qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner
  (qadd_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalCoefficientScaling (qmul_add)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale
  (natScale naturalPoint natScale_as_product natScale_congr natScale_canonical)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum
  (sum sum_canonical sum_zero sum_succ sum_congr_bounded sum_index_congr termsEqual
    sum_shift_first addBody inst2_addBody sum_add multiplyBody multiply_body_at sum_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini
  (rowBody columnBody row_entry column_entry row column row_zero column_zero row_succ column_succ
    rowSumBody columnSumBody row_sum_at column_sum_at rowFirst columnFirst
    zero_body_sum row_first_zero_rows column_first_zero_columns
    row_first_zero_columns column_first_zero_rows row_first_succ column_first_succ fubini)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (recodeBody inst2_recodeBody sum_recode mappedBody inst2_mappedBody)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (offset_at)
open LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows
  (leftBody rightBody pairAddBody inst2_leftBody inst2_rightBody pair_add_at pair_sum_add
    negative_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (sum_split zeroTerms sum_zero_of_terms deltaBody deltaSum delta_body_at
    minusOne negative_as_minusOne negativeBody negative_body_at sum_negative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (bounded_radius_mono)
open LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono)

/-! ## Section 1: Pure Kernel Helper Lemmas -/

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Meta-cast and shift adapters (intentionally non-`@[simp]`) -/

theorem qsum_eq_refl (a : PTm n) : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
theorem qsum_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
theorem qsum_eq_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h₁.eqTrans h₂

theorem qsum_cast_eq_lhs {a a' b : PTm n} (h : a = a') (p : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] a' ≐ b := h ▸ p

theorem qsum_cast_eq_rhs {a b b' : PTm n} (h : b = b') (p : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] a ≐ b' := h ▸ p

theorem qsum_cast_inst2_datum {f : PTm 2} {i x x' y : PTm n} (hx : x = x')
    (p : Γ ⊢[PRAAx] inst2 f i x ≐ y) : Γ ⊢[PRAAx] inst2 f i x' ≐ y := hx ▸ p

theorem qsum_cast_prf {φ ψ : Fm PTm n} (h : φ = ψ) (p : Γ ⊢[PRAAx] φ) : Γ ⊢[PRAAx] ψ := h ▸ p

theorem qsum_shift_pairT (a b : PTm n) :
    Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) := by
  simp [Syn.shift, subst_pairT]

theorem qsum_shift_zero : Syn.shift (zero : PTm n) = zero := by
  simp [Syn.shift]

theorem qsum_shift_naturalPoint (k : PTm n) :
    Syn.shift (naturalPoint k) = naturalPoint (Syn.shift k) := by
  simp [Syn.shift, GaussianRationalNaturalScale.subst_naturalPoint]

theorem qsum_inst2_qzero (i x : PTm n) : inst2 (qzero : PTm 2) i x = qzero := by
  simp [inst2]

/-! ### Canonicality and Gaussian-rational sum arithmetic helpers -/

theorem qsum_negative_add (a b : PTm n) :
    Γ ⊢[PRAAx] qnegative (qadd a b) ≐ qadd (qnegative a) (qnegative b) :=
  (negative_as_minusOne (qadd a b)).eqTrans
    ((qmul_add minusOne a b).eqTrans
      (qadd_congr (negative_as_minusOne a).eqSymm (negative_as_minusOne b).eqSymm))

theorem qsum_qsub_qadd_shuffle (u1 v1 u2 v2 : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd u1 v1) (qadd u2 v2) ≐ qadd (qsub u1 u2) (qsub v1 v2) :=
  (qadd_congr (.eqRefl _) (qsum_negative_add u2 v2)).eqTrans
    (GaussianRationalFiniteSum.add_shuffle u1 v1 (qnegative u2) (qnegative v2))

theorem qsum_qadd_zero_left {a : PTm n} (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd qzero a ≐ a := qzero_add a ha

theorem qsum_qadd_zero_right {a : PTm n} (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd a qzero ≐ a := qadd_zero_right a ha

/-! ### Compositional `QSumNode` compilation and readback lemmas -/

theorem qsum_compile_zero (N : PTm n) :
    Γ ⊢[PRAAx] (qzero : PTm n) ≐ sum (qzero : PTm 2) N zero :=
  (zero_body_sum N zero).eqSymm

theorem qsum_read_zero (idx x : PTm n) :
    Γ ⊢[PRAAx] inst2 (qzero : PTm 2) idx x ≐ qzero := by
  rw [qsum_inst2_qzero]
  exact .eqRefl _

theorem qsum_compile_mul_left (c : PTm n) (f : PTm 2) (N x : PTm n) {e : PTm n}
    (he : Γ ⊢[PRAAx] e ≐ sum f N x) :
    Γ ⊢[PRAAx] qmul c e ≐ sum (multiplyBody f) N (pairT c x) :=
  (qmul_congr (.eqRefl c) he).eqTrans (sum_multiply f c N x).eqSymm

theorem qsum_read_mul_left (f : PTm 2) (c idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (multiplyBody f) idx (pairT c x) ≐ qmul c T :=
  (multiply_body_at f c idx x).eqTrans (qmul_congr (.eqRefl c) hT)

theorem qsum_compile_mul_right (f : PTm 2) (N x c : PTm n) {e : PTm n}
    (he : Γ ⊢[PRAAx] e ≐ sum f N x) :
    Γ ⊢[PRAAx] qmul e c ≐ sum (multiplyBody f) N (pairT c x) :=
  (qmul_commutative e c).eqTrans (qsum_compile_mul_left c f N x he)

theorem qsum_read_mul_right (f : PTm 2) (c idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (multiplyBody f) idx (pairT c x) ≐ qmul T c :=
  (qsum_read_mul_left f c idx x hT).eqTrans (qmul_commutative c T)

theorem qsum_compile_natScale (k : PTm n) (f : PTm 2) (N x : PTm n) {e : PTm n}
    (he : Γ ⊢[PRAAx] e ≐ sum f N x) :
    Γ ⊢[PRAAx] natScale k e ≐ sum (multiplyBody f) N (pairT (naturalPoint k) x) :=
  (natScale_as_product k e).eqTrans (qsum_compile_mul_left (naturalPoint k) f N x he)

theorem qsum_read_natScale (f : PTm 2) (k idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (multiplyBody f) idx (pairT (naturalPoint k) x) ≐ natScale k T :=
  (qsum_read_mul_left f (naturalPoint k) idx x hT).eqTrans (natScale_as_product k T).eqSymm

theorem qsum_compile_neg (f : PTm 2) (N x : PTm n) {e : PTm n}
    (he : Γ ⊢[PRAAx] e ≐ sum f N x) :
    Γ ⊢[PRAAx] qnegative e ≐ sum (negativeBody f) N x :=
  (negative_congr he).eqTrans (sum_negative f N x).eqSymm

theorem qsum_read_neg (f : PTm 2) (idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (negativeBody f) idx x ≐ qnegative T :=
  (negative_body_at f idx x).symm ▸ negative_congr hT

theorem qsum_compile_add (f g : PTm 2) (N x y : PTm n) {e1 e2 : PTm n}
    (h1 : Γ ⊢[PRAAx] e1 ≐ sum f N x) (h2 : Γ ⊢[PRAAx] e2 ≐ sum g N y) :
    Γ ⊢[PRAAx] qadd e1 e2 ≐ sum (pairAddBody f g) N (pairT x y) :=
  (qadd_congr h1 h2).eqTrans (pair_sum_add f g N x y).eqSymm

theorem qsum_read_add (f g : PTm 2) (idx x y : PTm n) {T1 T2 : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 f idx x ≐ T1) (h2 : Γ ⊢[PRAAx] inst2 g idx y ≐ T2) :
    Γ ⊢[PRAAx] inst2 (pairAddBody f g) idx (pairT x y) ≐ qadd T1 T2 :=
  (pair_add_at f g idx x y).eqTrans (qadd_congr h1 h2)

theorem qsum_read_addSame (f g : PTm 2) (idx x : PTm n) {T1 T2 : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 f idx x ≐ T1) (h2 : Γ ⊢[PRAAx] inst2 g idx x ≐ T2) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody f g) idx x ≐ qadd T1 T2 :=
  (GaussianRationalFiniteSum.inst2_addBody f g idx x).symm ▸ qadd_congr h1 h2

theorem qsum_compile_sub (f g : PTm 2) (N x y : PTm n) {e1 e2 : PTm n}
    (h1 : Γ ⊢[PRAAx] e1 ≐ sum f N x) (h2 : Γ ⊢[PRAAx] e2 ≐ sum g N y) :
    Γ ⊢[PRAAx] qsub e1 e2 ≐ sum (pairAddBody f (negativeBody g)) N (pairT x y) :=
  qsum_compile_add f (negativeBody g) N x y h1 (qsum_compile_neg g N y h2)

theorem qsum_read_sub (f g : PTm 2) (idx x y : PTm n) {T1 T2 : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 f idx x ≐ T1) (h2 : Γ ⊢[PRAAx] inst2 g idx y ≐ T2) :
    Γ ⊢[PRAAx] inst2 (pairAddBody f (negativeBody g)) idx (pairT x y) ≐ qsub T1 T2 :=
  qsum_read_add f (negativeBody g) idx x y h1 (qsum_read_neg g idx y h2)

theorem qsum_read_off (f : PTm 2) (A idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f (A + idx) x ≐ T) :
    Γ ⊢[PRAAx] inst2 (offB f) idx (pairT A x) ≐ T :=
  (offset_at f A idx x).eqTrans hT

theorem qsum_read_shift (f : PTm 2) (idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f (succ idx) x ≐ T) :
    Γ ⊢[PRAAx] inst2 (shiftBody f) idx x ≐ T :=
  (inst2_shiftBody f idx x).symm ▸ hT

theorem qsum_read_recode (f : PTm 2) (idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (recodeBody f) idx x ≐ recode T :=
  (inst2_recodeBody f idx x).symm ▸ recode_congr hT

theorem qsum_read_leftBody (f : PTm 2) (idx x y : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (leftBody f) idx (pairT x y) ≐ T :=
  (inst2_leftBody f idx (pairT x y)).symm ▸
    (congrInst2 f (.eqRefl idx) (fst_pair x y)).eqTrans hT

theorem qsum_read_rightBody (f : PTm 2) (idx x y : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx y ≐ T) :
    Γ ⊢[PRAAx] inst2 (rightBody f) idx (pairT x y) ≐ T :=
  (inst2_rightBody f idx (pairT x y)).symm ▸
    (congrInst2 f (.eqRefl idx) (snd_pair x y)).eqTrans hT

theorem qsum_read_mapped (f p : PTm 2) (idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f (inst2 p idx x) x ≐ T) :
    Γ ⊢[PRAAx] inst2 (mappedBody f p) idx x ≐ T :=
  (inst2_mappedBody f p idx x).symm ▸ hT

theorem qsum_read_delta (f : PTm 2) (c idx x : PTm n) {T : PTm n}
    (hT : Γ ⊢[PRAAx] inst2 f idx x ≐ T) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalMatrixFiniteSums.deltaBody f) idx (pairT c x) ≐
      qmul (delta c idx) T :=
  (delta_body_at f c idx x).eqTrans (qmul_congr (.eqRefl (delta c idx)) hT)

/-! ### Splits, shifts, cuts, unfolding, and sum-metric helpers -/

theorem qsum_split_of_eq (f : PTm 2) {N A B x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ A + B) :
    Γ ⊢[PRAAx] sum f N x ≐ qadd (sum f A x) (sum (offB f) B (pairT A x)) :=
  (sum_index_congr f hN (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split f A B x)

theorem qsum_split_of_le (f : PTm 2) {N A x : PTm n} (hAN : Γ ⊢[PRAAx] le A N) :
    Γ ⊢[PRAAx] sum f N x ≐ qadd (sum f A x) (sum (offB f) (monus N A) (pairT A x)) :=
  qsum_split_of_eq f (eq_add_of_le hAN)

theorem qsum_split_succ_mul_left (f : PTm 2) (j R x : PTm n) :
    Γ ⊢[PRAAx] sum f (succ j * R) x ≐ qadd (sum f (j * R) x) (sum (offB f) R (pairT (j * R) x)) :=
  qsum_split_of_eq f (by ipra_ring)

theorem qsum_split_mul_succ_right (f : PTm 2) (R j x : PTm n) :
    Γ ⊢[PRAAx] sum f (R * succ j) x ≐ qadd (sum f (R * j) x) (sum (offB f) R (pairT (R * j) x)) :=
  qsum_split_of_eq f (by ipra_ring)

theorem qsum_shift_of_eq (f : PTm 2) {N M x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ M) :
    Γ ⊢[PRAAx] sum f N x ≐ qadd (inst2 f zero x) (sum (shiftBody f) M x) :=
  (sum_index_congr f hN (.eqRefl x)).eqTrans (sum_shift_first f M x)

theorem qsum_shift_zero_first (f : PTm 2) (M x : PTm n) (h0 : Γ ⊢[PRAAx] inst2 f zero x ≐ qzero) :
    Γ ⊢[PRAAx] sum f (succ M) x ≐ sum (shiftBody f) M x :=
  (sum_shift_first f M x).eqTrans
    ((qadd_congr h0 (.eqRefl _)).eqTrans (qzero_add _ (sum_canonical _ _ _)))

theorem qsum_shift_zero_first_of_eq (f : PTm 2) {N M x : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ succ M) (h0 : Γ ⊢[PRAAx] inst2 f zero x ≐ qzero) :
    Γ ⊢[PRAAx] sum f N x ≐ sum (shiftBody f) M x :=
  (sum_index_congr f hN (.eqRefl x)).eqTrans (qsum_shift_zero_first f M x h0)

theorem qsum_cut_tail_offset (f : PTm 2) {A N x : PTm n} (hAN : Γ ⊢[PRAAx] le A N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N A)) ⟶
      inst2 f (Syn.shift A + var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] sum f N x ≐ sum f A x := by
  refine (qsum_split_of_le f hAN).eqTrans
    ((qadd_congr (.eqRefl _) ?_).eqTrans (qadd_zero_right _ (sum_canonical f A x)))
  refine sum_zero_of_terms (offB f) (monus N A) (pairT A x) (.allI (.impI ?_))
  rw [qsum_shift_pairT]
  exact (offset_at f (Syn.shift A) (var 0) (Syn.shift x)).eqTrans
    (Prf.impE hz.allOpen.wk Prf.hyp0)

theorem qsum_cut_tail_lt (f : PTm 2) {A N x : PTm n} (hAN : Γ ⊢[PRAAx] le A N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift A) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] sum f N x ≐ sum f A x := by
  refine qsum_cut_tail_offset f hAN (.allI (.impI ?_))
  have hAN' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift A) (Syn.shift N) := Order.shift_le hAN
  have hlt : lt (var 0) (Syn.shift (monus N A)) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (Syn.shift A + var 0) (Syn.shift N) := by
    have hi : lt (var 0) (Syn.shift (monus N A)) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (var 0) (monus (Syn.shift N) (Syn.shift A)) := by
      simpa only [Syn.shift, PTm.subst_monus] using (Prf.hyp0 :
        lt (var 0) (Syn.shift (monus N A)) :: Γ.map Fm.shift ⊢[PRAAx]
          lt (var 0) (Syn.shift (monus N A)))
    exact le_congr (add_succ (Syn.shift A) (var 0)) (eq_add_of_le hAN'.wk).eqSymm
      (add_le_add_left (Syn.shift A) hi)
  have hle : lt (var 0) (Syn.shift (monus N A)) :: Γ.map Fm.shift ⊢[PRAAx]
      le (Syn.shift A) (Syn.shift A + var 0) := le_add_right _ _
  have hInst : Γ.map Fm.shift ⊢[PRAAx]
      lt (Syn.shift A + var 0) (Syn.shift N) ⟶
        le (Syn.shift A) (Syn.shift A + var 0) ⟶
          inst2 f (Syn.shift A + var 0) (Syn.shift x) ≐ qzero := by
    have hs := hz.shift.allE (Syn.shift A + var 0)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le,
      subst_inst2, GaussianRationalHorner.subst_qzero, Syn.subst_var, Syn.up_zero,
      Foundations.BoundedFormulas.subst_up_shift', Syn.inst_zero, Syn.subst_inst_shift] at hs
    simpa only [Syn.shift] using hs
  exact Prf.impE (Prf.impE hInst.wk hlt) hle

theorem qsum_cut_head (f : PTm 2) (A B x : PTm n) (hz : Γ ⊢[PRAAx] zeroTerms f A x) :
    Γ ⊢[PRAAx] sum f (A + B) x ≐ sum (offB f) B (pairT A x) :=
  (GaussianRationalMatrixFiniteSums.sum_split f A B x).eqTrans
    ((qadd_congr (sum_zero_of_terms f A x hz) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))

theorem qsum_cut_head_of_eq (f : PTm 2) {N A B x : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ A + B) (hz : Γ ⊢[PRAAx] zeroTerms f A x) :
    Γ ⊢[PRAAx] sum f N x ≐ sum (offB f) B (pairT A x) :=
  (sum_index_congr f hN (.eqRefl x)).eqTrans (qsum_cut_head f A B x hz)

theorem qsum_zero_mul_left (f : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] sum f (zero * R) x ≐ qzero :=
  (sum_index_congr f (zero_mul R) (.eqRefl x)).eqTrans (GaussianRationalFiniteSum.sum_zero f x)

theorem qsum_zero_mul_right (f : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] sum f (R * zero) x ≐ qzero :=
  (sum_index_congr f (mul_zero R) (.eqRefl x)).eqTrans (GaussianRationalFiniteSum.sum_zero f x)

theorem qsum_distance_add_same {u1 v1 u2 v2 A1 A2 D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D)
    (h1 : Γ ⊢[PRAAx] distanceBounded u1 u2 A1 D)
    (h2 : Γ ⊢[PRAAx] distanceBounded v1 v2 A2 D) :
    Γ ⊢[PRAAx] distanceBounded (qadd u1 v1) (qadd u2 v2) (A1 + A2) D :=
  bound_congr (qsum_qsub_qadd_shuffle u1 v1 u2 v2).eqSymm (.eqRefl _) (.eqRefl _)
    (MetricTactics.bounded_sum_same hD h1 h2)

theorem qsum_distance_bounded (f g : PTm 2) (N x y A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      distanceBounded (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (N * A) D := by
  let inv : Fm PTm (n + 1) :=
    distanceBounded (sum f (var 0) (Syn.shift x)) (sum g (var 0) (Syn.shift y))
      (var 0 * Syn.shift A) (Syn.shift D)
  have hQF : inv.QF := by
    simp [inv, distanceBounded, bounded, RationalArgmin.rationalLE, le_QF]
  suffices hN : Γ ⊢[PRAAx] inv.subst (Syn.inst N) by
    simpa only [inv, GaussianRationalMetric.subst_distanceBounded,
      GaussianRationalFiniteSum.subst_sum, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hN
  refine qfIndUpTo N hQF ?_ ?_
  · simp only [inv, GaussianRationalMetric.subst_distanceBounded,
      GaussianRationalFiniteSum.subst_sum, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact distance_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm
      (GaussianRationalFiniteSum.sum_zero g y).eqSymm
      (zero_mul A).eqSymm (.eqRefl D) (MetricTactics.distance_refl hD)
  · simp only [inv, GaussianRationalMetric.subst_distanceBounded,
      GaussianRationalFiniteSum.subst_sum, PTm.subst_mul,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have hD' : lt (var 0) (Syn.shift N) :: inv :: Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) :=
      (Order.shift_one_le hD).wk.wk
    have hTerm : lt (var 0) (Syn.shift N) :: inv :: Γ.map Fm.shift ⊢[PRAAx]
        distanceBounded (inst2 f (var 0) (Syn.shift x))
          (inst2 g (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift D) :=
      Prf.impE h.allOpen.wk.wk Prf.hyp0
    exact distance_congr (GaussianRationalFiniteSum.sum_succ f (var 0) (Syn.shift x)).eqSymm
      (GaussianRationalFiniteSum.sum_succ g (var 0) (Syn.shift y)).eqSymm
      (succ_mul (var 0) (Syn.shift A)).eqSymm
      (.eqRefl (Syn.shift D)) (qsum_distance_add_same hD' Prf.hyp1 hTerm)

theorem qsum_bounded (f : PTm 2) (N x A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (N * A) D := by
  refine MetricTactics.bounded_of_distance_zero hD
    (distance_congr (.eqRefl _) (zero_body_sum N zero) (.eqRefl _) (.eqRefl _) ?_)
  refine qsum_distance_bounded f (qzero : PTm 2) N x zero A D hD (.allI (.impI ?_))
  have hD' : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) :=
    (Order.shift_one_le hD).wk
  have hB : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift D) :=
    Prf.impE h.allOpen.wk Prf.hyp0
  have hd := MetricTactics.distance_zero_of_bounded hD' hB
  exact distance_congr (.eqRefl _) (qsum_read_zero (var 0) (Syn.shift zero)).eqSymm
    (.eqRefl _) (.eqRefl _) hd

/-! ### Adapters for MetaM proof assembly -/

private theorem qsum_distance_congr_lr {z z' w w' A D : PTm n}
    (hz : Γ ⊢[PRAAx] z ≐ z') (hw : Γ ⊢[PRAAx] w ≐ w')
    (h : Γ ⊢[PRAAx] distanceBounded z w A D) : Γ ⊢[PRAAx] distanceBounded z' w' A D :=
  distance_congr hz hw (.eqRefl A) (.eqRefl D) h

private theorem qsum_bound_congr_l {z z' A D : PTm n}
    (hz : Γ ⊢[PRAAx] z ≐ z') (h : Γ ⊢[PRAAx] bounded z A D) : Γ ⊢[PRAAx] bounded z' A D :=
  bound_congr hz (.eqRefl A) (.eqRefl D) h

private theorem qsum_all_imp_congr_eq {P : Fm PTm (n + 1)} {a a' b b' : PTm (n + 1)}
    (ha : P :: Γ.map Fm.shift ⊢[PRAAx] a ≐ a')
    (hb : P :: Γ.map Fm.shift ⊢[PRAAx] b ≐ b')
    (h : P :: Γ.map Fm.shift ⊢[PRAAx] a' ≐ b') :
    Γ ⊢[PRAAx] Fm.all (P ⟶ a ≐ b) :=
  .allI (.impI (ha.eqTrans (h.eqTrans hb.eqSymm)))

private theorem qsum_all_imp_congr_zero {P : Fm PTm (n + 1)} {a a' : PTm (n + 1)}
    (ha : P :: Γ.map Fm.shift ⊢[PRAAx] a ≐ a')
    (h : P :: Γ.map Fm.shift ⊢[PRAAx] a' ≐ qzero) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ a ≐ qzero) :=
  .allI (.impI (ha.eqTrans h))

private theorem qsum_all_imp2_congr_zero {P Q : Fm PTm (n + 1)} {a a' : PTm (n + 1)}
    (ha : Q :: P :: Γ.map Fm.shift ⊢[PRAAx] a ≐ a')
    (h : Q :: P :: Γ.map Fm.shift ⊢[PRAAx] a' ≐ qzero) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ Q ⟶ a ≐ qzero) :=
  .allI (.impI (.impI (ha.eqTrans h)))

private theorem qsum_all_imp_congr_dist {P : Fm PTm (n + 1)} {a a' b b' A D : PTm (n + 1)}
    (ha : P :: Γ.map Fm.shift ⊢[PRAAx] a ≐ a')
    (hb : P :: Γ.map Fm.shift ⊢[PRAAx] b ≐ b')
    (h : P :: Γ.map Fm.shift ⊢[PRAAx] distanceBounded a' b' A D) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ distanceBounded a b A D) :=
  .allI (.impI (distance_congr ha.eqSymm hb.eqSymm (.eqRefl A) (.eqRefl D) h))

private theorem qsum_all_imp_congr_bound {P : Fm PTm (n + 1)} {a a' A D : PTm (n + 1)}
    (ha : P :: Γ.map Fm.shift ⊢[PRAAx] a ≐ a')
    (h : P :: Γ.map Fm.shift ⊢[PRAAx] bounded a' A D) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ bounded a A D) :=
  .allI (.impI (bound_congr ha.eqSymm (.eqRefl A) (.eqRefl D) h))

end KernelHelpers

/-! ## Section 2: MetaM Infrastructure (Opaque-Safe) -/

open Lean Elab Tactic Meta

/-! ### Safe Pattern Recognizers and Head Peeling -/

private def exprHasAnyNum (e : Expr) : Bool :=
  Option.isSome <| Expr.find? (fun sub => sub.isAppOfArity ``LeanProofs.IPRA.PTm.num 2) e

private def isDefEqSafe (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a ← if a.hasExprMVar then instantiateMVars a else pure a
  let b ← if b.hasExprMVar then instantiateMVars b else pure b
  if a == b then return true
  if exprHasAnyNum a || exprHasAnyNum b ||
     RewriteTactics.exprHasUnsafeNum a || RewriteTactics.exprHasUnsafeNum b then
    withTransparency .reducible (withNewMCtxDepth (isDefEq a b))
  else
    withNewMCtxDepth (isDefEq a b)

private partial def natLitOf? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitOf? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLitOf? e.getAppArgs[1]!
    else none

private def isOpaqueQSumHead (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaSum => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.termsEqual => true
  | some ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.zeroTerms => true
  | some ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum => true
  | some ``LeanProofs.IPRA.Analysis.RationalArgmin.rationalLE => true
  | some ``LeanProofs.IPRA.PTm.num => true
  | some ``LeanProofs.ConciseIPRA.PTm.zero => true
  | some ``LeanProofs.ConciseIPRA.PTm.succ => true
  | some ``LeanProofs.IPRA.pairT => true
  | some ``LeanProofs.IPRA.fstT => true
  | some ``LeanProofs.IPRA.sndT => true
  | some ``HAdd.hAdd => true
  | some ``HMul.hMul => true
  | _ => false

private partial def peelLetE : Expr → Expr
  | .letE _ _ val body _ => peelLetE (body.instantiate1 val)
  | e => e

/-- Peel ONLY head `let` fvars, explicit `userDefs`, and reducible `abbrev` wrappers without ever
expanding opaque QSum heads or `PTm.num`. -/
private partial def peelHead (userDefs : NameSet) (e : Expr) (fuel : Nat := 12) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := peelLetE e
  if fuel == 0 then return e
  if e.isFVar then
    if let some val ← e.fvarId!.getValue? then
      return ← peelHead userDefs val (fuel - 1)
    return e
  if let some c := e.getAppFn.constName? then
    if userDefs.contains c then
      if let some u ← withTransparency .default (Meta.unfoldDefinition? e) then
        if u != e then
          return ← peelHead userDefs u (fuel - 1)
    if isOpaqueQSumHead e then
      return e
  let eW ← withTransparency .reducible (whnfCore e)
  if eW != e then
    return ← peelHead userDefs eW (fuel - 1)
  return e

private def resolveBareDefIdent? (stx : TSyntax ``Lean.Parser.Tactic.simpLemma) :
    MetaM (Option Name) := do
  match stx with
  | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
    if t.raw.isIdent then
      try
        let nm ← Lean.resolveGlobalConstNoOverloadCore t.raw.getId
        let env ← getEnv
        if let some (.defnInfo _) := env.find? nm then
          if !(← Meta.isInstance nm) then
            return some nm
        return none
      catch _ =>
        return none
    else
      return none
  | _ => return none

/-- Partition `using [...]` arguments into global non-instance `def` names (used for head peeling)
and remaining simp lemmas (theorems, local `let` fvars, `←`/`-` directives). -/
private def splitUserArgs (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    MetaM (NameSet × Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let mut defs : NameSet := {}
  let mut simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for s in userLs do
    if let some d ← resolveBareDefIdent? s then
      defs := defs.insert d
    else
      simpLs := simpLs.push s
  return (defs, simpLs)

private def matchPTmBin? (opH opCls opRaw : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity opH 6 then
    let a := e.getAppArgs
    some (a[4]!, a[5]!)
  else if e.isAppOfArity opCls 4 then
    let a := e.getAppArgs
    some (a[2]!, a[3]!)
  else if e.isAppOfArity opRaw 3 then
    let a := e.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchPTmAdd? := matchPTmBin? ``HAdd.hAdd ``Add.add `LeanProofs.IPRA.PTm.add
private def matchPTmMul? := matchPTmBin? ``HMul.hMul ``Mul.mul `LeanProofs.IPRA.PTm.mul

private def matchPTmSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then some e.getAppArgs[1]! else none

private partial def isZeroPTm? (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then return true
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? e.getAppArgs[1]! == some 0
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← withTransparency .reducible (whnfCore e)
    if ew != e then return ← isZeroPTm? ew
  return false

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    some (φ.getAppArgs[2]!, φ.getAppArgs[3]!)
  else
    none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    some (φ.getAppArgs[1]!, φ.getAppArgs[2]!)
  else
    none

private def matchDistanceBounded? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded 5 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!, a[3]!, a[4]!)
  else
    none

private def matchBounded? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded 4 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!, a[3]!)
  else
    none

private def matchPairT? (userDefs : NameSet) (e : Expr) :
    MetaM (Option (Expr × Expr × Bool)) := do
  let p ← peelHead userDefs e
  if p.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let a := p.getAppArgs
    return some (a[1]!, a[2]!, p != e)
  return none

private def parsePrfType? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← withTransparency .reducible (whnf ty))
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
    if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
      return some (n, Γ, ← instantiateMVars φ)
    return none
  | _, _ => return none

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "QSumTactics: expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars φ)
    | _, _ =>
      throwError "QSumTactics: expected a `Γ ⊢[PRAAx] φ` goal, got `{ty}`"

private def mkPrfType (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
      some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some φ]

private def mkFmEq (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some a, some b]

private def mkLe (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.le #[some n, some a, some b]

private def mkOnePTm (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.one #[some n]

private def mkZeroPTm (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some n]

private def mkQZeroPTm (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero #[some n]

private def mkShiftPTm (n t : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Syn.shift
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n, some t]

private def mkShiftΓ (n Γ : Expr) : MetaM Expr := do
  let fn ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.shift
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n]
  mkAppM ``List.map #[fn, Γ]

private def mkPairT (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.pairT #[some n, some a, some b]

private def mkInst2 (n body i x : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.inst2 #[some n, some body, some i, some x]

private def mkInst3 (n mat i j x : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.inst3 #[some n, some mat, some i, some j, some x]

private def mkSum (n f N x : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum #[some n, some f, some N, some x]

private def mkQAdd (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd #[some n, some a, some b]

private def mkQSub (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub #[some n, some a, some b]

private def mkQMul (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul #[some n, some a, some b]

private def mkQNeg (n a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative #[some n, some a]

private def mkNatScale (n k a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale #[some n, some k, some a]

private def mkNaturalPoint (n k : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.naturalPoint #[some n, some k]

private def mkRecode (n a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant.recode #[some n, some a]

private def mkEqReflPrf (n Γ a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_eq_refl #[some n, some Γ, some a]

private def mkEqSymmPrf (pf : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_eq_symm #[pf]

private def mkEqTransPrf (p1 p2 : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_eq_trans #[p1, p2]

/-- Build a proof of `Γ ⊢[PRAAx] a' ≐ b` from `p : Γ ⊢[PRAAx] a ≐ b` when `a` and `a'` are defeq. -/
private def castEqLhsIfNeeded (a a' p : Expr) : MetaM Expr := do
  if a == a' then return p
  let hEq ← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a a')
  mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_eq_lhs #[hEq, p]

/-- Build a proof of `Γ ⊢[PRAAx] a ≐ b'` from `p : Γ ⊢[PRAAx] a ≐ b` when `b` and `b'` are defeq. -/
private def castEqRhsIfNeeded (b b' p : Expr) : MetaM Expr := do
  if b == b' then return p
  let hEq ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b b')
  mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_eq_rhs #[hEq, p]

/-! ### `QSumNode` Representation, Compiler, and Zero-Simp Readback Builder -/

/-- Structural AST representing a Gaussian-rational sum body + datum pair, used both to
compile linear combinations of sums into a single `sum body N datum` and to emit direct
zero-`simp` kernel readback proofs `inst2 body idx datum ≐ readExpr`. -/
private inductive QSumNode where
  | zero (origDatum : Expr)
  | raw (body : Expr) (datum : Expr)
  | row (mat : Expr) (r : Expr) (x : Expr) (origDatum : Option Expr)
  | col (mat : Expr) (c : Expr) (x : Expr) (origDatum : Option Expr)
  | rowFirst (mat : Expr) (M : Expr) (x : Expr) (origDatum : Option Expr)
  | colFirst (mat : Expr) (N : Expr) (x : Expr) (origDatum : Option Expr)
  | off (inner : QSumNode) (offset : Expr) (origDatum : Option Expr)
  | shift (inner : QSumNode)
  | mulLeft (c : Expr) (inner : QSumNode) (origDatum : Option Expr)
  | mulRight (inner : QSumNode) (c : Expr) (origDatum : Option Expr)
  | natScale (k : Expr) (inner : QSumNode) (origDatum : Option Expr)
  | neg (inner : QSumNode)
  | add (lhs rhs : QSumNode) (origDatum : Option Expr)
  | addSame (lhs rhs : QSumNode)
  | sub (lhs rhs : QSumNode) (origDatum : Option Expr)
  | recode (inner : QSumNode)
  | leftBody (inner : QSumNode) (y : Expr) (origDatum : Option Expr)
  | rightBody (x : Expr) (inner : QSumNode) (origDatum : Option Expr)
  | mapped (inner : QSumNode) (p : Expr)
  | delta (inner : QSumNode) (c : Expr) (origDatum : Option Expr)

private def QSumNode.bodyExpr : QSumNode → MetaM Expr
  | .zero _ => mkQZeroPTm (mkNatLit 2)
  | .raw body _ => pure body
  | .row mat _ _ _ => mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody #[mat]
  | .col mat _ _ _ => mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody #[mat]
  | .rowFirst mat _ _ _ => mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowSumBody #[mat]
  | .colFirst mat _ _ _ => mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnSumBody #[mat]
  | .off inner _ _ => do mkAppM ``LeanProofs.IPRA.offB #[← inner.bodyExpr]
  | .shift inner => do mkAppM ``LeanProofs.IPRA.shiftBody #[← inner.bodyExpr]
  | .mulLeft _ inner _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[← inner.bodyExpr]
  | .mulRight inner _ _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[← inner.bodyExpr]
  | .natScale _ inner _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[← inner.bodyExpr]
  | .neg inner => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody #[← inner.bodyExpr]
  | .add l r _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody
      #[← l.bodyExpr, ← r.bodyExpr]
  | .addSame l r => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.addBody
      #[← l.bodyExpr, ← r.bodyExpr]
  | .sub l r _ => do
    let rn ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody
      #[← r.bodyExpr]
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody #[← l.bodyExpr, rn]
  | .recode inner => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.recodeBody #[← inner.bodyExpr]
  | .leftBody inner _ _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.leftBody #[← inner.bodyExpr]
  | .rightBody _ inner _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.rightBody #[← inner.bodyExpr]
  | .mapped inner p => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.mappedBody
      #[← inner.bodyExpr, p]
  | .delta inner _ _ => do
    mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaBody #[← inner.bodyExpr]

/-- Decompose an already-constructed `(body, datum)` pair into a `QSumNode`. -/
private partial def fromBody (userDefs : NameSet) (body x : Expr) : MetaM QSumNode := do
  let b ← peelHead userDefs body
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    return .zero x
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody 1 then
    if let some (r, d, peeled) ← matchPairT? userDefs x then
      return .row b.getAppArgs[0]! r d (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody 1 then
    if let some (c, d, peeled) ← matchPairT? userDefs x then
      return .col b.getAppArgs[0]! c d (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowSumBody 1 then
    if let some (M, d, peeled) ← matchPairT? userDefs x then
      return .rowFirst b.getAppArgs[0]! M d (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnSumBody 1 then
    if let some (N, d, peeled) ← matchPairT? userDefs x then
      return .colFirst b.getAppArgs[0]! N d (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.offB 1 then
    if let some (offset, d, peeled) ← matchPairT? userDefs x then
      let inner ← fromBody userDefs b.getAppArgs[0]! d
      return .off inner offset (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.shiftBody 1 then
    let inner ← fromBody userDefs b.getAppArgs[0]! x
    return .shift inner
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody 1 then
    if let some (c, d, peeled) ← matchPairT? userDefs x then
      let inner ← fromBody userDefs b.getAppArgs[0]! d
      return .mulLeft c inner (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody 1 then
    let inner ← fromBody userDefs b.getAppArgs[0]! x
    return .neg inner
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody 2 then
    if let some (d1, d2, peeled) ← matchPairT? userDefs x then
      let ba := b.getAppArgs
      let l ← fromBody userDefs ba[0]! d1
      let r ← fromBody userDefs ba[1]! d2
      return .add l r (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.addBody 2 then
    let ba := b.getAppArgs
    let l ← fromBody userDefs ba[0]! x
    let r ← fromBody userDefs ba[1]! x
    return .addSame l r
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.recodeBody 1 then
    let inner ← fromBody userDefs b.getAppArgs[0]! x
    return .recode inner
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.leftBody 1 then
    if let some (d1, d2, peeled) ← matchPairT? userDefs x then
      let inner ← fromBody userDefs b.getAppArgs[0]! d1
      return .leftBody inner d2 (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.rightBody 1 then
    if let some (d1, d2, peeled) ← matchPairT? userDefs x then
      let inner ← fromBody userDefs b.getAppArgs[0]! d2
      return .rightBody d1 inner (if peeled then some x else none)
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.mappedBody 2 then
    let ba := b.getAppArgs
    let inner ← fromBody userDefs ba[0]! x
    return .mapped inner ba[1]!
  if b.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaBody 1 then
    if let some (c, d, peeled) ← matchPairT? userDefs x then
      let inner ← fromBody userDefs b.getAppArgs[0]! d
      return .delta inner c (if peeled then some x else none)
  return .raw body x

/-- Build `(readExpr, pf)` where `pf : Δ ⊢[PRAAx] inst2 body idx actualDatum ≐ readExpr`,
purely via direct Section 1 kernel lemma composition (ZERO `simp` calls).
When `shiftAtoms = true`, every `PTm n` atom stored inside `node` is wrapped in `Syn.shift`
(for shifted arity `n + 1` inside a binder); when `shiftAtoms = false`, atoms are used directly
at arity `n`. -/
private partial def buildReadbackCore (nOrig nCur Δ : Expr) (shiftAtoms : Bool)
    (node : QSumNode) (idx : Expr) (actualDatum? : Option Expr) : MetaM (Expr × Expr) := do
  let tr (t : Expr) : MetaM Expr :=
    if shiftAtoms then mkShiftPTm nOrig t else pure t
  let wrapCast (body : Expr) (expectedDatum : Expr) (readExpr pf : Expr) :
      MetaM (Expr × Expr) := do
    match actualDatum? with
    | none => return (readExpr, pf)
    | some act =>
      if act == expectedDatum then
        return (readExpr, pf)
      -- Cast datum equality `expectedDatum = act` (handling `Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b)`).
      let rec mkDatumEq (exp actE : Expr) : MetaM Expr := do
        if exp == actE then return ← mkEqRefl exp
        -- Handle `actE = Syn.shift (pairT a b)` vs `exp = pairT (Syn.shift a) (Syn.shift b)`
        if shiftAtoms && actE.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 then
          let inner := actE.getAppArgs[3]!
          if inner.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.naturalPoint 2 &&
             exp.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.naturalPoint 2 then
            let k0 := inner.getAppArgs[1]!
            let hNP ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_naturalPoint
              #[some nOrig, some k0]
            let hArg ← mkDatumEq exp.getAppArgs[1]! (← mkShiftPTm nOrig k0)
            let hCong ← mkCongrArg
              (mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.naturalPoint) nCur) hArg
            return ← mkEqTrans hCong (← mkEqSymm hNP)
          if inner.isAppOfArity ``LeanProofs.IPRA.pairT 3 &&
             exp.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
            let ia := inner.getAppArgs
            let ea := exp.getAppArgs
            let hShift ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_pairT
              #[some nOrig, some ia[1]!, some ia[2]!]
            let h1 ← mkDatumEq ea[1]! (← mkShiftPTm nOrig ia[1]!)
            let h2 ← mkDatumEq ea[2]! (← mkShiftPTm nOrig ia[2]!)
            let hPair ← mkCongr (← mkCongrArg (mkApp (mkConst ``LeanProofs.IPRA.pairT) nCur) h1) h2
            return ← mkEqTrans hPair (← mkEqSymm hShift)
        -- If `actE = Syn.shift orig` where `orig` is defeq to `pairT a b`, cast via `rfl` to `Syn.shift (pairT a b)` first.
        if shiftAtoms && actE.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 &&
           exp.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
          let ea := exp.getAppArgs
          if ea[1]!.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 &&
             ea[2]!.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 then
            let a0 := ea[1]!.getAppArgs[3]!
            let b0 := ea[2]!.getAppArgs[3]!
            let p0 ← mkPairT nOrig a0 b0
            let hShift ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_pairT
              #[some nOrig, some a0, some b0]
            let shP0 ← mkShiftPTm nOrig p0
            let hDef ← mkExpectedTypeHint (← mkEqRefl shP0) (← mkEq shP0 actE)
            return ← mkEqTrans (← mkEqSymm hShift) hDef
        mkExpectedTypeHint (← mkEqRefl exp) (← mkEq exp actE)
      let hDat ← mkDatumEq expectedDatum act
      let pf' ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_inst2_datum
        #[some nCur, some Δ, some body, some idx, some expectedDatum, some act, some readExpr,
          some hDat, some pf]
      return (readExpr, pf')

  match node with
  | .zero origDatum =>
    let d ← tr origDatum
    let act := actualDatum?.getD d
    let readExpr ← mkQZeroPTm nCur
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_zero
      #[some nCur, some Δ, some idx, some act]
    return (readExpr, pf)

  | .raw body datum =>
    let d ← tr datum
    let act := actualDatum?.getD d
    let readExpr ← mkInst2 nCur body idx act
    let pf ← mkEqReflPrf nCur Δ readExpr
    return (readExpr, pf)

  | .row mat r x _ =>
    let r' ← tr r
    let x' ← tr x
    let p ← mkPairT nCur r' x'
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody #[mat]
    let readExpr ← mkInst3 nCur mat r' idx x'
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_entry
      #[some nCur, some Δ, some mat, some r', some idx, some x']
    wrapCast body p readExpr pf

  | .col mat c x _ =>
    let c' ← tr c
    let x' ← tr x
    let p ← mkPairT nCur c' x'
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody #[mat]
    let readExpr ← mkInst3 nCur mat idx c' x'
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_entry
      #[some nCur, some Δ, some mat, some idx, some c', some x']
    wrapCast body p readExpr pf

  | .rowFirst mat M x _ =>
    let M' ← tr M
    let x' ← tr x
    let p ← mkPairT nCur M' x'
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowSumBody #[mat]
    let readExpr ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row
      #[some nCur, some mat, some idx, some M', some x']
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_sum_at
      #[some nCur, some Δ, some mat, some idx, some M', some x']
    wrapCast body p readExpr pf

  | .colFirst mat N x _ =>
    let N' ← tr N
    let x' ← tr x
    let p ← mkPairT nCur N' x'
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnSumBody #[mat]
    let readExpr ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column
      #[some nCur, some mat, some idx, some N', some x']
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_sum_at
      #[some nCur, some Δ, some mat, some idx, some N', some x']
    wrapCast body p readExpr pf

  | .off inner offset _ =>
    let off' ← tr offset
    let shiftedIdx ← mkAppM ``HAdd.hAdd #[off', idx]
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner shiftedIdx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur off' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.offB #[innerBody]
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_off
      #[some nCur, some Δ, some innerBody, some off', some idx, some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p innerRead pf

  | .shift inner =>
    let succIdx ← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[idx]
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner succIdx actualDatum?
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_shift
      #[some nCur, some Δ, some innerBody, some idx, some innerDatum, some innerRead, some innerPf]
    return (innerRead, pf)

  | .mulLeft c inner _ =>
    let c' ← tr c
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur c' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[innerBody]
    let readExpr ← mkQMul nCur c' innerRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_mul_left
      #[some nCur, some Δ, some innerBody, some c', some idx, some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p readExpr pf

  | .mulRight inner c _ =>
    let c' ← tr c
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur c' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[innerBody]
    let readExpr ← mkQMul nCur innerRead c'
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_mul_right
      #[some nCur, some Δ, some innerBody, some c', some idx, some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p readExpr pf

  | .natScale k inner _ =>
    let k' ← tr k
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let np' ← mkNaturalPoint nCur k'
    let p ← mkPairT nCur np' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[innerBody]
    let readExpr ← mkNatScale nCur k' innerRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_natScale
      #[some nCur, some Δ, some innerBody, some k', some idx, some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p readExpr pf

  | .neg inner =>
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx actualDatum?
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let readExpr ← mkQNeg nCur innerRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_neg
      #[some nCur, some Δ, some innerBody, some idx, some innerDatum, some innerRead, some innerPf]
    return (readExpr, pf)

  | .add l r _ =>
    let (lRead, lPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms l idx none
    let (rRead, rPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms r idx none
    let lBody ← l.bodyExpr
    let rBody ← r.bodyExpr
    let lDatum := (← inferType lPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let rDatum := (← inferType rPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur lDatum rDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody #[lBody, rBody]
    let readExpr ← mkQAdd nCur lRead rRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_add
      #[some nCur, some Δ, some lBody, some rBody, some idx, some lDatum, some rDatum,
        some lRead, some rRead, some lPf, some rPf]
    wrapCast body p readExpr pf

  | .addSame l r =>
    let (lRead, lPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms l idx actualDatum?
    let (rRead, rPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms r idx actualDatum?
    let lBody ← l.bodyExpr
    let rBody ← r.bodyExpr
    let datum := (← inferType lPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let readExpr ← mkQAdd nCur lRead rRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_addSame
      #[some nCur, some Δ, some lBody, some rBody, some idx, some datum,
        some lRead, some rRead, some lPf, some rPf]
    return (readExpr, pf)

  | .sub l r _ =>
    let (lRead, lPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms l idx none
    let (rRead, rPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms r idx none
    let lBody ← l.bodyExpr
    let rBody ← r.bodyExpr
    let lDatum := (← inferType lPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let rDatum := (← inferType rPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur lDatum rDatum
    let rn ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody #[rBody]
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody #[lBody, rn]
    let readExpr ← mkQSub nCur lRead rRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_sub
      #[some nCur, some Δ, some lBody, some rBody, some idx, some lDatum, some rDatum,
        some lRead, some rRead, some lPf, some rPf]
    wrapCast body p readExpr pf

  | .recode inner =>
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx actualDatum?
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let readExpr ← mkRecode nCur innerRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_recode
      #[some nCur, some Δ, some innerBody, some idx, some innerDatum, some innerRead, some innerPf]
    return (readExpr, pf)

  | .leftBody inner y _ =>
    let y' ← tr y
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur innerDatum y'
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.leftBody #[innerBody]
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_leftBody
      #[some nCur, some Δ, some innerBody, some idx, some innerDatum, some y',
        some innerRead, some innerPf]
    wrapCast body p innerRead pf

  | .rightBody x inner _ =>
    let x' ← tr x
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur x' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.rightBody #[innerBody]
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_rightBody
      #[some nCur, some Δ, some innerBody, some idx, some x', some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p innerRead pf

  | .mapped inner pTerm =>
    let innerBody ← inner.bodyExpr
    -- Compute datum first by probing inner at dummy? No, extract datum via `actualDatum?` or `raw`.
    let actDat ← match actualDatum? with
      | some d => pure d
      | none =>
        -- Build inner readback with dummy idx just to inspect datum? Better: `QSumNode.datumExpr`.
        -- For mapped, `inner` has same datum; pass `actualDatum?` directly!
        let (_, tmpPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
        pure ((← inferType tmpPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!)
    let mappedIdx ← mkInst2 nCur pTerm idx actDat
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner mappedIdx (some actDat)
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_mapped
      #[some nCur, some Δ, some innerBody, some pTerm, some idx, some actDat,
        some innerRead, some innerPf]
    return (innerRead, pf)

  | .delta inner c _ =>
    let c' ← tr c
    let (innerRead, innerPf) ← buildReadbackCore nOrig nCur Δ shiftAtoms inner idx none
    let innerBody ← inner.bodyExpr
    let innerDatum := (← inferType innerPf).getAppArgs[5]!.getAppArgs[2]!.getAppArgs[3]!
    let p ← mkPairT nCur c' innerDatum
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaBody #[innerBody]
    let dlt ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde.delta
      #[some nCur, some c', some idx]
    let readExpr ← mkQMul nCur dlt innerRead
    let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_read_delta
      #[some nCur, some Δ, some innerBody, some c', some idx, some innerDatum,
        some innerRead, some innerPf]
    wrapCast body p readExpr pf

private def buildReadback (nOrig n1 Δ : Expr) (node : QSumNode) (idx shiftedDatum : Expr) :
    MetaM (Expr × Expr) :=
  buildReadbackCore nOrig n1 Δ true node idx (some shiftedDatum)

private def buildReadbackUnshifted (n Γ : Expr) (node : QSumNode) (idx datum : Expr) :
    MetaM (Expr × Expr) :=
  buildReadbackCore n n Γ false node idx (some datum)

/-! ### Bound Equality Prover & Local Hypothesis Harvesting -/

/-- Attempt to prove `Γ ⊢[PRAAx] a ≐ b` via defeq, local hypotheses, explicit `extraPfs`, or `ipra_ring`. -/
private def proveBoundEq? (goal : MVarId) (n Γ a b : Expr) (extraPfs : Array Expr := #[]) :
    TacticM (Option Expr) := do
  if ← goal.withContext (isDefEqSafe a b) then
    return some (← goal.withContext (mkEqReflPrf n Γ a))
  -- Check `extraPfs` and local context
  let found? ← goal.withContext do
    let checkCand (pf : Expr) : MetaM (Option Expr) := do
      let ty ← inferType pf
      let some (n', Γ', φ) ← parsePrfType? ty | return none
      unless (← isDefEqSafe n' n) && (← isDefEqSafe Γ' Γ) do return none
      let some (l, r) := matchFmEq? φ | return none
      if (← isDefEqSafe l a) && (← isDefEqSafe r b) then
        return some pf
      if (← isDefEqSafe l b) && (← isDefEqSafe r a) then
        return some (← mkEqSymmPrf pf)
      return none
    for pf in extraPfs do
      if let some res ← checkCand pf then return some res
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some res ← checkCand ldecl.toExpr then return some res
    return none
  if found?.isSome then return found?
  -- Fallback: try `ipra_ring` inside a saved state
  let st ← saveState
  let origGoals ← getGoals
  try
    let eqTy ← goal.withContext (mkPrfType n Γ (← mkFmEq n a b))
    let mvar ← goal.withContext (mkFreshExprMVar eqTy)
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| ipra_ring))
    if (← getGoals).isEmpty then
      let pf ← instantiateMVars mvar
      setGoals origGoals
      return some pf
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-- Attempt to prove `Γ ⊢[PRAAx] le a b` via local context, `extraPfs`, or `ipra_le!`. -/
private def proveLe? (goal : MVarId) (n Γ a b : Expr) (extraPfs : Array Expr := #[]) :
    TacticM (Option Expr) := do
  let found? ← goal.withContext do
    let checkCand (pf : Expr) : MetaM (Option Expr) := do
      let ty ← inferType pf
      let some (n', Γ', φ) ← parsePrfType? ty | return none
      unless (← isDefEqSafe n' n) && (← isDefEqSafe Γ' Γ) do return none
      let some (l, r) := matchLe? φ | return none
      if (← isDefEqSafe l a) && (← isDefEqSafe r b) then
        return some pf
      return none
    for pf in extraPfs do
      if let some res ← checkCand pf then return some res
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some res ← checkCand ldecl.toExpr then return some res
    return none
  if found?.isSome then return found?
  let st ← saveState
  let origGoals ← getGoals
  try
    let leTy ← goal.withContext (mkPrfType n Γ (← mkLe n a b))
    let mvar ← goal.withContext (mkFreshExprMVar leTy)
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| ipra_le!))
    if (← getGoals).isEmpty then
      let pf ← instantiateMVars mvar
      setGoals origGoals
      return some pf
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-- Attempt to prove `Γ ⊢[PRAAx] le one d` via `ipra_metric_pos` (falling back to `ipra_le!`). -/
private def provePos? (goal : MVarId) (n Γ d : Expr) (extraStx : Array Term := #[]) :
    TacticM (Option Expr) := do
  let st ← saveState
  let origGoals ← getGoals
  try
    let posTy ← goal.withContext (mkPrfType n Γ (← mkLe n (← mkOnePTm n) d))
    let mvar ← goal.withContext (mkFreshExprMVar posTy)
    setGoals [mvar.mvarId!]
    if extraStx.isEmpty then
      evalTactic (← `(tactic| ipra_metric_pos))
    else
      evalTactic (← `(tactic| ipra_metric_pos with [$extraStx,*]))
    if (← getGoals).isEmpty then
      let pf ← instantiateMVars mvar
      setGoals origGoals
      return some pf
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-! ### Compositional Linear-Sum Compiler -/

private structure CompiledQSum where
  bound? : Option Expr
  body : Expr
  datum : Expr
  node : QSumNode
  /-- Given chosen bound `N`, return `pf : Γ ⊢[PRAAx] origExpr ≐ sum body N datum`. -/
  compilePf : Expr → MetaM Expr

/-- Compile an expression representing a Gaussian-rational sum (or linear combination of sums
over a common bound, or `qzero`) into a single `sum body N datum` with its exact `QSumNode`
and compilation proof. -/
private partial def compileQSum (goal : MVarId) (n Γ : Expr) (userDefs : NameSet)
    (extraPfs : Array Expr) (targetBound? : Option Expr) (e : Expr) :
    TacticM (Option CompiledQSum) := do
  let p ← goal.withContext (peelHead userDefs e)
  let wrapOrig (res : CompiledQSum) : CompiledQSum :=
    if p == e then res
    else { res with
      compilePf := fun N => do
        let pf ← res.compilePf N
        castEqLhsIfNeeded p e pf }

  -- 1. `qzero` (adopts any sibling/opposite bound `N`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    let z2 ← goal.withContext (mkQZeroPTm (mkNatLit 2))
    let z0 ← goal.withContext (mkZeroPTm n)
    return some (wrapOrig {
      bound? := none
      body := z2
      datum := z0
      node := .zero z0
      compilePf := fun N =>
        mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_zero #[some n, some Γ, some N]
    })

  -- 2. `sum f N x`
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum 4 then
    let a := p.getAppArgs
    let (f, N, x) := (a[1]!, a[2]!, a[3]!)
    let node ← goal.withContext (fromBody userDefs f x)
    return some (wrapOrig {
      bound? := some N
      body := f
      datum := x
      node := node
      compilePf := fun Ntgt => do
        if ← isDefEqSafe N Ntgt then
          let pf ← mkEqReflPrf n Γ p
          castEqRhsIfNeeded p (← mkSum n f Ntgt x) pf
        else
          throwError "QSumTactics: internal bound mismatch in `sum`"
    })

  -- 3. `row mat r N x` (`:= sum (rowBody mat) N (pairT r x)`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row 5 then
    let a := p.getAppArgs
    let (mat, r, N, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let body ← goal.withContext (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody #[mat])
    let dat ← goal.withContext (mkPairT n r x)
    return some (wrapOrig {
      bound? := some N
      body := body
      datum := dat
      node := .row mat r x none
      compilePf := fun Ntgt => do
        let s ← mkSum n body Ntgt dat
        castEqRhsIfNeeded p s (← mkEqReflPrf n Γ p)
    })

  -- 4. `column mat c N x` (`:= sum (columnBody mat) N (pairT c x)`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column 5 then
    let a := p.getAppArgs
    let (mat, c, N, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let body ← goal.withContext (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody #[mat])
    let dat ← goal.withContext (mkPairT n c x)
    return some (wrapOrig {
      bound? := some N
      body := body
      datum := dat
      node := .col mat c x none
      compilePf := fun Ntgt => do
        let s ← mkSum n body Ntgt dat
        castEqRhsIfNeeded p s (← mkEqReflPrf n Γ p)
    })

  -- 5. `rowFirst mat N M x` (`:= sum (rowSumBody mat) N (pairT M x)`) — outer bound is `N` (`a[2]`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst 5 then
    let a := p.getAppArgs
    let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let body ← goal.withContext (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowSumBody #[mat])
    let dat ← goal.withContext (mkPairT n M x)
    return some (wrapOrig {
      bound? := some N
      body := body
      datum := dat
      node := .rowFirst mat M x none
      compilePf := fun Ntgt => do
        let s ← mkSum n body Ntgt dat
        castEqRhsIfNeeded p s (← mkEqReflPrf n Γ p)
    })

  -- 6. `columnFirst mat N M x` (`:= sum (columnSumBody mat) M (pairT N x)`) — outer bound is `M` (`a[3]`)!
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst 5 then
    let a := p.getAppArgs
    let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let body ← goal.withContext (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnSumBody #[mat])
    let dat ← goal.withContext (mkPairT n N x)
    return some (wrapOrig {
      bound? := some M
      body := body
      datum := dat
      node := .colFirst mat N x none
      compilePf := fun Mtgt => do
        let s ← mkSum n body Mtgt dat
        castEqRhsIfNeeded p s (← mkEqReflPrf n Γ p)
    })

  -- 7. `deltaSum f N c x` (`:= sum (deltaBody f) N (pairT c x)`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaSum 5 then
    let a := p.getAppArgs
    let (f, N, c, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let body ← goal.withContext
      (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaBody #[f])
    let dat ← goal.withContext (mkPairT n c x)
    let inner ← goal.withContext (fromBody userDefs f x)
    return some (wrapOrig {
      bound? := some N
      body := body
      datum := dat
      node := .delta inner c none
      compilePf := fun Ntgt => do
        let s ← mkSum n body Ntgt dat
        castEqRhsIfNeeded p s (← mkEqReflPrf n Γ p)
    })

  -- 8. `qnegative e1`
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    let e1 := p.getAppArgs[1]!
    if let some c1 ← compileQSum goal n Γ userDefs extraPfs targetBound? e1 then
      let body ← goal.withContext
        (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody #[c1.body])
      return some (wrapOrig {
        bound? := c1.bound?
        body := body
        datum := c1.datum
        node := .neg c1.node
        compilePf := fun Ntgt => do
          let pf1 ← c1.compilePf Ntgt
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_neg
            #[some n, some Γ, some c1.body, some Ntgt, some c1.datum, some e1, some pf1]
      })
    return none

  -- 9. `natScale k e1`
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale 3 then
    let a := p.getAppArgs
    let (k, e1) := (a[1]!, a[2]!)
    if let some c1 ← compileQSum goal n Γ userDefs extraPfs targetBound? e1 then
      let body ← goal.withContext
        (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[c1.body])
      let dat ← goal.withContext (mkPairT n (← mkNaturalPoint n k) c1.datum)
      return some (wrapOrig {
        bound? := c1.bound?
        body := body
        datum := dat
        node := .natScale k c1.node none
        compilePf := fun Ntgt => do
          let pf1 ← c1.compilePf Ntgt
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_natScale
            #[some n, some Γ, some k, some c1.body, some Ntgt, some c1.datum, some e1, some pf1]
      })
    return none

  -- 10. `qmul a b` (try right factor first, or prefer whichever matches `targetBound?`)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let cR? ← compileQSum goal n Γ userDefs extraPfs targetBound? b
    let cL? ← compileQSum goal n Γ userDefs extraPfs targetBound? a
    let pickRight : Bool ← match cR?, cL? with
      | some cR, some cL =>
        let mut res := cR.bound?.isSome || cL.bound?.isNone
        if let some tB := targetBound? then
          let rMatch ← match cR.bound? with | some bR => goal.withContext (isDefEqSafe bR tB) | none => pure false
          let lMatch ← match cL.bound? with | some bL => goal.withContext (isDefEqSafe bL tB) | none => pure false
          if lMatch && !rMatch then res := false
        pure res
      | some _, none => pure true
      | none, some _ => pure false
      | none, none => pure true
    if pickRight then
      if let some cR := cR? then
        let body ← goal.withContext
          (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[cR.body])
        let dat ← goal.withContext (mkPairT n a cR.datum)
        return some (wrapOrig {
          bound? := cR.bound?
          body := body
          datum := dat
          node := .mulLeft a cR.node none
          compilePf := fun Ntgt => do
            let pfR ← cR.compilePf Ntgt
            mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_mul_left
              #[some n, some Γ, some a, some cR.body, some Ntgt, some cR.datum, some b, some pfR]
        })
    else
      if let some cL := cL? then
        let body ← goal.withContext
          (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody #[cL.body])
        let dat ← goal.withContext (mkPairT n b cL.datum)
        return some (wrapOrig {
          bound? := cL.bound?
          body := body
          datum := dat
          node := .mulRight cL.node b none
          compilePf := fun Ntgt => do
            let pfL ← cL.compilePf Ntgt
            mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_mul_right
              #[some n, some Γ, some cL.body, some Ntgt, some cL.datum, some b, some a, some pfL]
        })
    return none

  -- 11. `qsub a b` (MUST check BEFORE `qadd`!)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let some c1 ← compileQSum goal n Γ userDefs extraPfs targetBound? a | return none
    let b1? := c1.bound?.orElse fun () => targetBound?
    let some c2 ← compileQSum goal n Γ userDefs extraPfs b1? b | return none
    let chosenB? := c1.bound?.orElse fun () => c2.bound?
    let c2Adj ← match c1.bound?, c2.bound? with
      | some n1, some n2 =>
        if ← goal.withContext (isDefEqSafe n1 n2) then pure c2
        else if let some hEq ← proveBoundEq? goal n Γ n2 n1 extraPfs then
          pure { c2 with
            bound? := some n1
            compilePf := fun Ntgt => do
              let pf2 ← c2.compilePf n2
              let pfIdx ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr
                #[some n, some Γ, some c2.body, some n2, some Ntgt, some c2.datum, some c2.datum,
                  some (← castEqRhsIfNeeded n1 Ntgt hEq), some (← mkEqReflPrf n Γ c2.datum)]
              mkEqTransPrf pf2 pfIdx }
        else return none
      | _, _ => pure c2
    let rn ← goal.withContext
      (mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody #[c2Adj.body])
    let body ← goal.withContext
      (mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody #[c1.body, rn])
    let dat ← goal.withContext (mkPairT n c1.datum c2Adj.datum)
    return some (wrapOrig {
      bound? := chosenB?
      body := body
      datum := dat
      node := .sub c1.node c2Adj.node none
      compilePf := fun Ntgt => do
        let pf1 ← c1.compilePf Ntgt
        let pf2 ← c2Adj.compilePf Ntgt
        mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_sub
          #[some n, some Γ, some c1.body, some c2Adj.body, some Ntgt,
            some c1.datum, some c2Adj.datum, some a, some b, some pf1, some pf2]
    })

  -- 12. `qadd a b`
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let some c1 ← compileQSum goal n Γ userDefs extraPfs targetBound? a | return none
    let b1? := c1.bound?.orElse fun () => targetBound?
    let some c2 ← compileQSum goal n Γ userDefs extraPfs b1? b | return none
    let chosenB? := c1.bound?.orElse fun () => c2.bound?
    let c2Adj ← match c1.bound?, c2.bound? with
      | some n1, some n2 =>
        if ← goal.withContext (isDefEqSafe n1 n2) then pure c2
        else if let some hEq ← proveBoundEq? goal n Γ n2 n1 extraPfs then
          pure { c2 with
            bound? := some n1
            compilePf := fun Ntgt => do
              let pf2 ← c2.compilePf n2
              let pfIdx ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr
                #[some n, some Γ, some c2.body, some n2, some Ntgt, some c2.datum, some c2.datum,
                  some (← castEqRhsIfNeeded n1 Ntgt hEq), some (← mkEqReflPrf n Γ c2.datum)]
              mkEqTransPrf pf2 pfIdx }
        else return none
      | _, _ => pure c2
    let body ← goal.withContext
      (mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody #[c1.body, c2Adj.body])
    let dat ← goal.withContext (mkPairT n c1.datum c2Adj.datum)
    return some (wrapOrig {
      bound? := chosenB?
      body := body
      datum := dat
      node := .add c1.node c2Adj.node none
      compilePf := fun Ntgt => do
        let pf1 ← c1.compilePf Ntgt
        let pf2 ← c2Adj.compilePf Ntgt
        mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_compile_add
          #[some n, some Γ, some c1.body, some c2Adj.body, some Ntgt,
            some c1.datum, some c2Adj.datum, some a, some b, some pf1, some pf2]
    })

  return none

/-! ### Binder Entry and Shift Simplification -/

private def elabCarrySpecs (goal : MVarId) (n Γ : Expr)
    (carryOpt : Option (Syntax.TSepArray `ipraCarry ",")) :
    TacticM (Array (Ident × Expr)) := do
  let specs : Array (Ident × Term) ← match carryOpt with
    | some cs => cs.getElems.mapM fun c => match c with
      | `(ipraCarry| $id:ident) => return (id, ← `(term| $id:ident))
      | `(ipraCarry| $id:ident := $val:term) => return (id, val)
      | _ => throwUnsupportedSyntax
    | none => pure #[]
  goal.withContext do
    specs.mapM fun (id, valStx) => do
      let valExpr ← elabTerm valStx none
      let valTy ← instantiateMVars (← withTransparency .reducible (whnf (← inferType valExpr)))
      match valTy.getAppFn.constName?, valTy.getAppArgs with
      | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', ctx', _] =>
        unless ← withNewMCtxDepth (isDefEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
          throwErrorAt id "QSumTactics: carried `{id.getId}` has theory `{ax'}`, expected `PRAAx`"
        unless ← isDefEqSafe n' n do
          throwErrorAt id "QSumTactics: carried `{id.getId}` has arity `{n'}`, expected `{n}`"
        unless ← isDefEqSafe ctx' Γ do
          throwErrorAt id "QSumTactics: carried `{id.getId}` has context `{ctx'}`, expected `{Γ}`"
      | _, _ =>
        throwErrorAt id "QSumTactics: carried `{id.getId}` is not a `Prf` derivation, got `{valTy}`"
      return (id, valExpr)

/-- Introduce ONLY explicitly named premises from the inner `numImps`-premise context
`p_{k} :: ... :: p_1 :: Γ.map Fm.shift`, plus carried outer derivations shifted once and weakened
`numImps` times, then run ONE shift-simplification pass excluding `@[simp] row_body_at` /
`column_body_at` / `row_sum_body_at` / `column_sum_body_at`. -/
private def enterAndSimplifyShift (innerGoal : MVarId) (numImps : Nat)
    (pIdents : Array Ident) (carried : Array (Ident × Expr))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM MVarId := do
  let mut seen : NameSet := {}
  for id in pIdents do
    let nm := id.getId
    if seen.contains nm then
      throwErrorAt id "QSumTactics: duplicate premise name `{nm}`"
    seen := seen.insert nm
  for (id, _) in carried do
    let nm := id.getId
    if seen.contains nm then
      throwErrorAt id "QSumTactics: duplicate carried hypothesis name `{nm}`"
    seen := seen.insert nm
  let assertItems ← innerGoal.withContext do
    let curTy ← withTransparency .reducible (whnf (← innerGoal.getType))
    let (axExpr, ctxExpr) ← match curTy.getAppFn.constName?, curTy.getAppArgs with
      | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, axExpr, _, ctxExpr, _] => pure (axExpr, ctxExpr)
      | _, _ => throwError "QSumTactics: unexpected inner goal type `{curTy}`"
    let mut cur := ctxExpr
    let mut premises : Array Expr := #[]
    let mut tails : Array Expr := #[]
    for _ in [:numImps] do
      let curW ← whnf cur
      match curW.getAppFn.constName?, curW.getAppArgs with
      | some ``List.cons, #[_, hd, tl] =>
        premises := premises.push hd
        tails := tails.push tl
        cur := tl
      | _, _ => throwError "QSumTactics: expected {numImps} premises in `{curW}`"
    let mut items : Array (Name × Expr × Expr) := #[]
    -- `premises[0]` is the innermost (top of list) premise, `premises[numImps - 1]` is the outermost!
    -- `pIdents[0]` corresponds to the outermost implication (`premises[numImps - 1]`).
    for i in [:pIdents.size] do
      if i < numImps then
        let idx := numImps - 1 - i
        let mut acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.hyp0With
          #[axExpr, tails[idx]!, premises[idx]!]
        for step in [:idx] do
          let jIdx := idx - 1 - step
          acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
        items := items.push (pIdents[i]!.getId, ← inferType acc, acc)
    for (id, valExpr) in carried do
      let mut acc ← mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[valExpr]
      for step in [:numImps] do
        let jIdx := numImps - 1 - step
        acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
      items := items.push (id.getId, ← inferType acc, acc)
    return items
  let mut curGoal := innerGoal
  for (nm, ty, pf) in assertItems do
    curGoal ← curGoal.assert nm ty pf
    let (_, next) ← curGoal.intro1P
    curGoal := next
  let origGoals ← getGoals
  setGoals [curGoal]
  let locTerms : Array (TSyntax [`term, ``Lean.Parser.Tactic.locationType]) :=
    (pIdents.take numImps ++ carried.map Prod.fst).map fun id => ⟨id.raw⟩
  -- Splice names so that simp erases these rules even in a quoted tactic (zksecurity/leap#65).
  let rowBody := Lean.mkIdent ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_body_at
  let columnBody := Lean.mkIdent ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_body_at
  let rowSumBody := Lean.mkIdent ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_sum_body_at
  let columnSumBody := Lean.mkIdent ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_sum_body_at
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if locTerms.isEmpty then
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false })
        [LeanProofs.ConciseIPRA.Fm.shift, LeanProofs.ConciseIPRA.Syn.shift,
          - $rowBody:ident, - $columnBody:ident, - $rowSumBody:ident, - $columnSumBody:ident,
          $simpLs,*]))
    else
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false })
        [LeanProofs.ConciseIPRA.Fm.shift, LeanProofs.ConciseIPRA.Syn.shift,
          - $rowBody:ident, - $columnBody:ident, - $rowSumBody:ident, - $columnSumBody:ident,
          $simpLs,*] at $[$locTerms]* ⊢))
  let outGoal ← getMainGoal
  setGoals origGoals
  return outGoal

/-! ### Safe Structural Term & Formula Rewriter (for Fubini, Split, Shift, Unfold) -/

/-- Recursively apply `stepFn` to a `PTm n` term across Gaussian-rational wrappers
(`qadd`, `qsub`, `qmul`, `qnegative`, `natScale`) without touching opaque non-sum subterms.
Returns `some (e', pf : Γ ⊢[PRAAx] e ≐ e')` if any rewrite occurred. -/
private partial def rewritePTm? (n Γ : Expr) (userDefs : NameSet)
    (stepFn : Expr → TacticM (Option (Expr × Expr))) (e : Expr) :
    TacticM (Option (Expr × Expr)) := do
  -- Try direct rewrite at current node first
  if let some res ← stepFn e then
    return some res
  let p ← peelHead userDefs e
  if p != e then
    if let some (e', pf) ← stepFn p then
      let pf' ← castEqLhsIfNeeded p e pf
      return some (e', pf')
  -- Recurse through Gaussian-rational wrappers on `p` (remembering to cast back to `e` if `p != e`)
  let wrapBack (res : Expr × Expr) : MetaM (Expr × Expr) := do
    if p == e then return res
    else return (res.1, ← castEqLhsIfNeeded p e res.2)
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let rA ← rewritePTm? n Γ userDefs stepFn a
    let rB ← rewritePTm? n Γ userDefs stepFn b
    if rA.isSome || rB.isSome then
      let (a', pfA) ← match rA with | some x => pure x | none => pure (a, ← mkEqReflPrf n Γ a)
      let (b', pfB) ← match rB with | some x => pure x | none => pure (b, ← mkEqReflPrf n Γ b)
      let rhs ← mkQSub n a' b'
      let pf ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qsub_congr #[pfA, pfB]
      return some (← wrapBack (rhs, pf))
    return none
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let rA ← rewritePTm? n Γ userDefs stepFn a
    let rB ← rewritePTm? n Γ userDefs stepFn b
    if rA.isSome || rB.isSome then
      let (a', pfA) ← match rA with | some x => pure x | none => pure (a, ← mkEqReflPrf n Γ a)
      let (b', pfB) ← match rB with | some x => pure x | none => pure (b, ← mkEqReflPrf n Γ b)
      let rhs ← mkQAdd n a' b'
      let pf ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qadd_congr #[pfA, pfB]
      return some (← wrapBack (rhs, pf))
    return none
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let args := p.getAppArgs
    let (a, b) := (args[1]!, args[2]!)
    let rA ← rewritePTm? n Γ userDefs stepFn a
    let rB ← rewritePTm? n Γ userDefs stepFn b
    if rA.isSome || rB.isSome then
      let (a', pfA) ← match rA with | some x => pure x | none => pure (a, ← mkEqReflPrf n Γ a)
      let (b', pfB) ← match rB with | some x => pure x | none => pure (b, ← mkEqReflPrf n Γ b)
      let rhs ← mkQMul n a' b'
      let pf ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qmul_congr #[pfA, pfB]
      return some (← wrapBack (rhs, pf))
    return none
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    let a := p.getAppArgs[1]!
    if let some (a', pfA) ← rewritePTm? n Γ userDefs stepFn a then
      let rhs ← mkQNeg n a'
      let pf ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.negative_congr #[pfA]
      return some (← wrapBack (rhs, pf))
    return none
  if p.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale 3 then
    let args := p.getAppArgs
    let (k, a) := (args[1]!, args[2]!)
    if let some (a', pfA) ← rewritePTm? n Γ userDefs stepFn a then
      let rhs ← mkNatScale n k a'
      let pf ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale_congr
        #[← mkEqReflPrf n Γ k, pfA]
      return some (← wrapBack (rhs, pf))
    return none
  return none

/-- Lift a term-level rewrite `stepFn` into a formula goal (`Fm.eq`, `distanceBounded`, `bounded`),
either in the main goal (`atHyp? = none`) or in a local hypothesis (`atHyp? = some hypId`).
If rewriting an equality goal makes LHS and RHS defeq, closes it automatically! -/
private def applyFormulaRewrite (goal : MVarId) (tacticName : String)
    (atHyp? : Option Ident) (userDefs : NameSet)
    (stepFn : Expr → Expr → Expr → TacticM (Option (Expr × Expr)))
    (firstOnly : Bool := false) :
    TacticM (Option MVarId) := do
  let (n, Γ, goalφ) ← parsePrfGoal goal
  match atHyp? with
  | none =>
    let φ ← goal.withContext (peelHead userDefs goalφ)
    if let some (lhs, rhs) := matchFmEq? φ then
      let rL ← goal.withContext (rewritePTm? n Γ userDefs (stepFn n Γ) lhs)
      let rR ← if firstOnly && rL.isSome then pure none
        else goal.withContext (rewritePTm? n Γ userDefs (stepFn n Γ) rhs)
      if rL.isNone && rR.isNone then
        throwError "{tacticName}: no matching Gaussian sum redex found in `{goalφ}`"
      let (lhs', pfL?) := match rL with | some (e', p) => (e', some p) | none => (lhs, none)
      let (rhs', pfR?) := match rR with | some (e', p) => (e', some p) | none => (rhs, none)
      -- Assemble `lhs ≐ rhs` from `lhs' ≐ rhs'`
      if ← goal.withContext (isDefEqSafe lhs' rhs') then
        let pf ← goal.withContext do
          let mid ← mkEqReflPrf n Γ lhs'
          let p1 ← match pfL? with | some pL => mkEqTransPrf pL mid | none => pure mid
          let p2 ← match pfR? with | some pR => mkEqTransPrf p1 (← mkEqSymmPrf pR) | none => pure p1
          if φ == goalφ then pure p2
          else
            let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
            mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, p2]
        goal.assign pf
        return none
      let newGoal ← goal.withContext do
        let newφ ← mkFmEq n lhs' rhs'
        let mvar ← mkFreshExprMVar (← mkPrfType n Γ newφ)
        let p1 ← match pfL? with | some pL => mkEqTransPrf pL mvar | none => pure mvar
        let p2 ← match pfR? with | some pR => mkEqTransPrf p1 (← mkEqSymmPrf pR) | none => pure p1
        let pf ← if φ == goalφ then pure p2
          else do
            let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
            mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, p2]
        goal.assign pf
        return mvar.mvarId!
      return some newGoal
    if let some (z, w, A, D) := matchDistanceBounded? φ then
      let rZ ← goal.withContext (rewritePTm? n Γ userDefs (stepFn n Γ) z)
      let rW ← goal.withContext (rewritePTm? n Γ userDefs (stepFn n Γ) w)
      if rZ.isNone && rW.isNone then
        throwError "{tacticName}: no matching Gaussian sum redex found in `{goalφ}`"
      let (z', pfZ) ← match rZ with | some x => pure x | none => pure (z, ← goal.withContext (mkEqReflPrf n Γ z))
      let (w', pfW) ← match rW with | some x => pure x | none => pure (w, ← goal.withContext (mkEqReflPrf n Γ w))
      let newGoal ← goal.withContext do
        let newφ ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded
          #[some n, some z', some w', some A, some D]
        let mvar ← mkFreshExprMVar (← mkPrfType n Γ newφ)
        let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_distance_congr_lr
          #[← mkEqSymmPrf pfZ, ← mkEqSymmPrf pfW, mvar]
        let pf ← if φ == goalφ then pure p
          else do
            let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
            mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, p]
        goal.assign pf
        return mvar.mvarId!
      return some newGoal
    if let some (z, A, D) := matchBounded? φ then
      let some (z', pfZ) ← goal.withContext (rewritePTm? n Γ userDefs (stepFn n Γ) z)
        | throwError "{tacticName}: no matching Gaussian sum redex found in `{goalφ}`"
      let newGoal ← goal.withContext do
        let newφ ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded
          #[some n, some z', some A, some D]
        let mvar ← mkFreshExprMVar (← mkPrfType n Γ newφ)
        let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_bound_congr_l
          #[← mkEqSymmPrf pfZ, mvar]
        let pf ← if φ == goalφ then pure p
          else do
            let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
            mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, p]
        goal.assign pf
        return mvar.mvarId!
      return some newGoal
    throwError "{tacticName}: expected an equality, `distanceBounded`, or `bounded` goal, got `{goalφ}`"

  | some hypId =>
    let (hExpr, hFVar, hN, hΓ, hφ) ← goal.withContext do
      let ldecl ← getLocalDeclFromUserName hypId.getId
      let some (hN, hΓ, hφ) ← parsePrfType? ldecl.type
        | throwErrorAt hypId "{tacticName}: `{hypId.getId}` is not a `PRAAx` derivation"
      pure (ldecl.toExpr, ldecl.fvarId, hN, hΓ, hφ)
    let φ ← goal.withContext (peelHead userDefs hφ)
    let (newφ, newPf) ← do
      if let some (lhs, rhs) := matchFmEq? φ then
        let rL ← goal.withContext (rewritePTm? hN hΓ userDefs (stepFn hN hΓ) lhs)
        let rR ← if firstOnly && rL.isSome then pure none
          else goal.withContext (rewritePTm? hN hΓ userDefs (stepFn hN hΓ) rhs)
        if rL.isNone && rR.isNone then
          throwErrorAt hypId "{tacticName}: no matching Gaussian sum redex found in `{hypId.getId}`"
        let (lhs', pfL?) := match rL with | some (e', p) => (e', some p) | none => (lhs, none)
        let (rhs', pfR?) := match rR with | some (e', p) => (e', some p) | none => (rhs, none)
        goal.withContext do
          let h0 ← if φ == hφ then pure hExpr
            else do
              let hφEq ← mkExpectedTypeHint (← mkEqRefl hφ) (← mkEq hφ φ)
              mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφEq, hExpr]
          let p1 ← match pfL? with | some pL => mkEqTransPrf (← mkEqSymmPrf pL) h0 | none => pure h0
          let p2 ← match pfR? with | some pR => mkEqTransPrf p1 pR | none => pure p1
          pure (← mkFmEq hN lhs' rhs', p2)
      else if let some (z, w, A, D) := matchDistanceBounded? φ then
        let rZ ← goal.withContext (rewritePTm? hN hΓ userDefs (stepFn hN hΓ) z)
        let rW ← goal.withContext (rewritePTm? hN hΓ userDefs (stepFn hN hΓ) w)
        if rZ.isNone && rW.isNone then
          throwErrorAt hypId "{tacticName}: no matching Gaussian sum redex found in `{hypId.getId}`"
        let (z', pfZ) ← match rZ with | some x => pure x | none => pure (z, ← goal.withContext (mkEqReflPrf hN hΓ z))
        let (w', pfW) ← match rW with | some x => pure x | none => pure (w, ← goal.withContext (mkEqReflPrf hN hΓ w))
        goal.withContext do
          let h0 ← if φ == hφ then pure hExpr
            else do
              let hφEq ← mkExpectedTypeHint (← mkEqRefl hφ) (← mkEq hφ φ)
              mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφEq, hExpr]
          let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_distance_congr_lr #[pfZ, pfW, h0]
          let newφ ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded
            #[some hN, some z', some w', some A, some D]
          pure (newφ, p)
      else if let some (z, A, D) := matchBounded? φ then
        let some (z', pfZ) ← goal.withContext (rewritePTm? hN hΓ userDefs (stepFn hN hΓ) z)
          | throwErrorAt hypId "{tacticName}: no matching Gaussian sum redex found in `{hypId.getId}`"
        goal.withContext do
          let h0 ← if φ == hφ then pure hExpr
            else do
              let hφEq ← mkExpectedTypeHint (← mkEqRefl hφ) (← mkEq hφ φ)
              mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφEq, hExpr]
          let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_bound_congr_l #[pfZ, h0]
          let newφ ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded
            #[some hN, some z', some A, some D]
          pure (newφ, p)
      else
        throwErrorAt hypId "{tacticName}: `{hypId.getId}` must be an equality, `distanceBounded`, or `bounded`"
    let newTy ← goal.withContext (mkPrfType hN hΓ newφ)
    let g1 ← goal.assert hypId.getId newTy newPf
    let (_, g2) ← g1.intro1P
    let g3 ← g2.tryClear hFVar
    return some g3

/-! ## Section 3: Tactic Engines -/

/-! ### Engine 1: `ipra_qsum_congr` / `ipra_qsum_zero` -/

private def runQSumCongr (goal : MVarId) (hi? : Option Ident)
    (carryOpt : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array MVarId) := do
  let (userDefs, simpLs) ← goal.withContext (splitUserArgs userLs)
  let (n, Γ, goalφ) ← parsePrfGoal goal
  let carried ← elabCarrySpecs goal n Γ carryOpt
  let extraPfs := carried.map Prod.snd
  let pIdents : Array Ident := match hi? with | some h => #[h] | none => #[]
  let φ ← goal.withContext (peelHead userDefs goalφ)
  let finishCast (pf : Expr) : MetaM Expr :=
    if φ == goalφ then pure pf
    else do
      let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
      mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, pf]

  -- Case A: Direct `termsEqual f g N x y`
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.termsEqual 6 then
    let a := φ.getAppArgs
    let (f, g, N, x, y) := (a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
    let nodeL ← goal.withContext (fromBody userDefs f x)
    let nodeR ← goal.withContext (fromBody userDefs g y)
    let (innerGoal, autoClosed) ← goal.withContext do
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shN ← mkShiftPTm n N
      let shX ← mkShiftPTm n x
      let shY ← mkShiftPTm n y
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shN]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let (readL, pfL) ← buildReadback n n1 Δ nodeL var0 shX
      let (readR, pfR) ← buildReadback n n1 Δ nodeR var0 shY
      if ← isDefEqSafe readL readR then
        let hEq ← mkEqReflPrf n1 Δ readL
        let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_eq #[pfL, pfR, hEq]
        goal.assign (← finishCast p)
        return (none, true)
      let innerTy ← mkPrfType n1 Δ (← mkFmEq n1 readL readR)
      let innerMVar ← mkFreshExprMVar innerTy
      let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_eq #[pfL, pfR, innerMVar]
      goal.assign (← finishCast p)
      return (some innerMVar.mvarId!, false)
    if autoClosed then return #[]
    let out ← enterAndSimplifyShift innerGoal.get! 1 pIdents carried simpLs
    return #[out]

  -- Case B: Direct `zeroTerms f N x`
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.zeroTerms 4 then
    let a := φ.getAppArgs
    let (f, N, x) := (a[1]!, a[2]!, a[3]!)
    let nodeL ← goal.withContext (fromBody userDefs f x)
    let (innerGoal, autoClosed) ← goal.withContext do
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shN ← mkShiftPTm n N
      let shX ← mkShiftPTm n x
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shN]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let (readL, pfL) ← buildReadback n n1 Δ nodeL var0 shX
      let qz ← mkQZeroPTm n1
      if ← isDefEqSafe readL qz then
        let hEq ← mkEqReflPrf n1 Δ qz
        let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_zero #[pfL, hEq]
        goal.assign (← finishCast p)
        return (none, true)
      let innerTy ← mkPrfType n1 Δ (← mkFmEq n1 readL qz)
      let innerMVar ← mkFreshExprMVar innerTy
      let p ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_zero #[pfL, innerMVar]
      goal.assign (← finishCast p)
      return (some innerMVar.mvarId!, false)
    if autoClosed then return #[]
    let out ← enterAndSimplifyShift innerGoal.get! 1 pIdents carried simpLs
    return #[out]

  -- Case C: Scalar `RationalArgmin.rationalLE (RationalFiniteSum.sum A N x) (RationalFiniteSum.sum B M y)`
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArgmin.rationalLE 3 then
    let args := φ.getAppArgs
    let lhs ← goal.withContext (peelHead userDefs args[1]!)
    let rhs ← goal.withContext (peelHead userDefs args[2]!)
    if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum 4 &&
       rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum 4 then
      let la := lhs.getAppArgs
      let ra := rhs.getAppArgs
      let (A, N1, x) := (la[1]!, la[2]!, la[3]!)
      let (B, N2, y) := (ra[1]!, ra[2]!, ra[3]!)
      unless ← goal.withContext (isDefEqSafe N1 N2) do
        throwError "ipra_qsum_congr: `RationalFiniteSum.sum` monotonicity requires matching bounds `{N1}` and `{N2}`"
      let innerGoal ← goal.withContext do
        let tLE ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.termwiseLE
          #[some n, some A, some B, some N1, some x, some y]
        let mvar ← mkFreshExprMVar (← mkPrfType n Γ tLE)
        let pfMono ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_monotone
          #[some n, some Γ, some A, some B, some N1, some x, some y, some mvar]
        goal.assign (← finishCast pfMono)
        let [g1] ← mvar.mvarId!.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
          | throwError "ipra_qsum_congr: unexpected `allI` subgoals"
        let [g2] ← g1.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
          | throwError "ipra_qsum_congr: unexpected `impI` subgoals"
        return g2
      let out ← enterAndSimplifyShift innerGoal 1 pIdents carried simpLs
      return #[out]

  -- Case D: Equality `LHS ≐ RHS`
  let some (lhs, rhs) := matchFmEq? φ
    | throwError "ipra_qsum_congr: expected `LHS ≐ RHS`, `termsEqual`, `zeroTerms`, or `rationalLE` goal, got `{goalφ}`"

  -- Case D1: Scalar `RationalFiniteSum.sum A N x ≐ RationalFiniteSum.sum B N y`
  let lhsP ← goal.withContext (peelHead userDefs lhs)
  let rhsP ← goal.withContext (peelHead userDefs rhs)
  if lhsP.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum 4 &&
     rhsP.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum 4 then
    let la := lhsP.getAppArgs
    let ra := rhsP.getAppArgs
    let (A, N1, x) := (la[1]!, la[2]!, la[3]!)
    let (B, N2, y) := (ra[1]!, ra[2]!, ra[3]!)
    unless ← goal.withContext (isDefEqSafe N1 N2) do
      throwError "ipra_qsum_congr: `RationalFiniteSum.sum` bounds `{N1}` and `{N2}` are not definitionally equal"
    let innerGoal ← goal.withContext do
      let tEq ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.termwiseEq
        #[some n, some A, some B, some N1, some x, some y]
      let mvar ← mkFreshExprMVar (← mkPrfType n Γ tEq)
      let pfExt ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_ext
        #[some n, some Γ, some A, some B, some N1, some x, some y, some mvar]
      let pfExt ← castEqLhsIfNeeded lhsP lhs (← castEqRhsIfNeeded rhsP rhs pfExt)
      goal.assign (← finishCast pfExt)
      let [g1] ← mvar.mvarId!.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
        | throwError "ipra_qsum_congr: unexpected `allI` subgoals"
      let [g2] ← g1.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
        | throwError "ipra_qsum_congr: unexpected `impI` subgoals"
      return g2
    let out ← enterAndSimplifyShift innerGoal 1 pIdents carried simpLs
    return #[out]

  -- Case D2: General Gaussian-rational sum congruence via `compileQSum`
  let some cL ← compileQSum goal n Γ userDefs extraPfs none lhs
    | throwError "ipra_qsum_congr: could not recognize LHS `{lhs}` as a Gaussian-rational sum (pass wrapper defs in `using [...]`)"
  let some cR ← compileQSum goal n Γ userDefs extraPfs cL.bound? rhs
    | throwError "ipra_qsum_congr: could not recognize RHS `{rhs}` as a Gaussian-rational sum (pass wrapper defs in `using [...]`)"
  let some Nchosen := cL.bound?.orElse fun () => cR.bound?
    | throwError "ipra_qsum_congr: both sides are `qzero` with no sum bound"
  -- Reconcile bounds if both sides have explicit bounds
  let cRBoundAdj? : Option Expr ← match cL.bound?, cR.bound? with
    | some nL, some nR =>
      if ← goal.withContext (isDefEqSafe nL nR) then pure none
      else
        let some hEq ← proveBoundEq? goal n Γ nL nR extraPfs
          | throwError "ipra_qsum_congr: could not reconcile sum bounds `{nL}` and `{nR}`"
        pure (some hEq)
    | _, _ => pure none
  let (innerGoal, autoClosed) ← goal.withContext do
    let pfCompileL ← cL.compilePf Nchosen
    let nRActual := cR.bound?.getD Nchosen
    let pfCompileR ← cR.compilePf nRActual
    let pfCompileR' ← match cRBoundAdj? with
      | none => pure pfCompileR
      | some hLR =>
        let pfIdx ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr
          #[some n, some Γ, some cR.body, some nRActual, some Nchosen, some cR.datum, some cR.datum,
            some (← mkEqSymmPrf hLR), some (← mkEqReflPrf n Γ cR.datum)]
        mkEqTransPrf pfCompileR pfIdx
    -- Build the shifted context and pointwise readbacks
    let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
    let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
        some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
    let shN ← mkShiftPTm n Nchosen
    let shDL ← mkShiftPTm n cL.datum
    let shDR ← mkShiftPTm n cR.datum
    let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shN]
    let shiftΓ ← mkShiftΓ n Γ
    let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
    let (readL, pfReadL) ← buildReadback n n1 Δ cL.node var0 shDL
    let (readR, pfReadR) ← buildReadback n n1 Δ cR.node var0 shDR
    let finishWith (hTerms : Expr) : MetaM Unit := do
      let pfCongr ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
        #[some n, some Γ, some cL.body, some cR.body, some Nchosen, some cL.datum, some cR.datum,
          some hTerms]
      let pfAll ← mkEqTransPrf pfCompileL (← mkEqTransPrf pfCongr (← mkEqSymmPrf pfCompileR'))
      goal.assign (← finishCast pfAll)
    if ← isDefEqSafe readL readR then
      let hEq ← mkEqReflPrf n1 Δ readL
      let hTerms ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_eq
        #[pfReadL, pfReadR, hEq]
      finishWith hTerms
      return (none, true)
    let innerTy ← mkPrfType n1 Δ (← mkFmEq n1 readL readR)
    let innerMVar ← mkFreshExprMVar innerTy
    let hTerms ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_eq
      #[pfReadL, pfReadR, innerMVar]
    finishWith hTerms
    return (some innerMVar.mvarId!, false)
  if autoClosed then return #[]
  let out ← enterAndSimplifyShift innerGoal.get! 1 pIdents carried simpLs
  return #[out]

/-! ### Engine 2: `ipra_qsum_fubini` -/

private def runQSumFubini (goal : MVarId) (rev : Bool) (atHyp? : Option Ident)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Option MVarId) := do
  let (userDefs, _) ← goal.withContext (splitUserArgs userLs)
  let stepRow (n Γ e : Expr) : TacticM (Option (Expr × Expr)) := do
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst 5 then
      let a := e.getAppArgs
      let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      let rhs ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst
        #[some n, some mat, some N, some M, some x]
      let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.fubini
        #[some n, some Γ, some mat, some N, some M, some x]
      return some (rhs, pf)
    return none
  let stepCol (n Γ e : Expr) : TacticM (Option (Expr × Expr)) := do
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst 5 then
      let a := e.getAppArgs
      let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      let rhs ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst
        #[some n, some mat, some N, some M, some x]
      let pf ← mkEqSymmPrf (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.fubini
        #[some n, some Γ, some mat, some N, some M, some x])
      return some (rhs, pf)
    return none
  if rev then
    applyFormulaRewrite goal "ipra_qsum_fubini" atHyp? userDefs stepCol
  else
    let st ← saveState
    try
      applyFormulaRewrite goal "ipra_qsum_fubini" atHyp? userDefs stepRow
    catch _ =>
      restoreState st
      applyFormulaRewrite goal "ipra_qsum_fubini" atHyp? userDefs stepCol

/-! ### Engine 3: `ipra_qsum_split` -/

/-- Extract `(body, bound, datum, castFn)` from any Gaussian sum head (`sum`, `row`, `column`,
`rowFirst`, `columnFirst`, `deltaSum`). -/
private def matchSumHead? (n Γ : Expr) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × (Expr → MetaM Expr))) := do
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum 4 then
    let a := e.getAppArgs
    return some (a[1]!, a[2]!, a[3]!, pure)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row 5 then
    let a := e.getAppArgs
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody #[a[1]!]
    let dat ← mkPairT n a[2]! a[4]!
    let s ← mkSum n body a[3]! dat
    return some (body, a[3]!, dat, fun pf => castEqLhsIfNeeded s e pf)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column 5 then
    let a := e.getAppArgs
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody #[a[1]!]
    let dat ← mkPairT n a[2]! a[4]!
    let s ← mkSum n body a[3]! dat
    return some (body, a[3]!, dat, fun pf => castEqLhsIfNeeded s e pf)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst 5 then
    let a := e.getAppArgs
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowSumBody #[a[1]!]
    let dat ← mkPairT n a[3]! a[4]!
    let s ← mkSum n body a[2]! dat
    return some (body, a[2]!, dat, fun pf => castEqLhsIfNeeded s e pf)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst 5 then
    let a := e.getAppArgs
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnSumBody #[a[1]!]
    let dat ← mkPairT n a[2]! a[4]!
    let s ← mkSum n body a[3]! dat
    return some (body, a[3]!, dat, fun pf => castEqLhsIfNeeded s e pf)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaSum 5 then
    let a := e.getAppArgs
    let body ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.deltaBody #[a[1]!]
    let dat ← mkPairT n a[3]! a[4]!
    let s ← mkSum n body a[2]! dat
    return some (body, a[2]!, dat, fun pf => castEqLhsIfNeeded s e pf)
  let _ := Γ
  return none

private inductive SplitMode where
  | auto
  | withHyp (hStx : Term)
  | explicit (aStx bStx : Term)

private def runQSumSplit (goal : MVarId) (mode : SplitMode) (atHyp? : Option Ident)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array MVarId) := do
  let (userDefs, _) ← goal.withContext (splitUserArgs userLs)
  let sideGoals ← IO.mkRef (#[] : Array MVarId)
  let stepSplit (n Γ e : Expr) : TacticM (Option (Expr × Expr)) := do
    let some (f, N, x, castLhs) ← matchSumHead? n Γ e | return none
    match mode with
    | .auto =>
      if let some (A, B) := matchPTmAdd? N then
        let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
        let rhs ← mkQAdd n (← mkSum n f A x) (← mkSum n offF B (← mkPairT n A x))
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.sum_split
          #[some n, some Γ, some f, some A, some B, some x]
        return some (rhs, ← castLhs pf)
      if let some (l, r) := matchPTmMul? N then
        if let some j := matchPTmSucc? l then
          let jR ← mkAppM ``HMul.hMul #[j, r]
          let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
          let rhs ← mkQAdd n (← mkSum n f jR x) (← mkSum n offF r (← mkPairT n jR x))
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_succ_mul_left
            #[some n, some Γ, some f, some j, some r, some x]
          return some (rhs, ← castLhs pf)
        if let some j := matchPTmSucc? r then
          let Rj ← mkAppM ``HMul.hMul #[l, j]
          let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
          let rhs ← mkQAdd n (← mkSum n f Rj x) (← mkSum n offF l (← mkPairT n Rj x))
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_mul_succ_right
            #[some n, some Γ, some f, some l, some j, some x]
          return some (rhs, ← castLhs pf)
      return none
    | .withHyp hStx =>
      let hExpr ← elabTerm hStx none
      let some (hN, hΓ, hφ) ← parsePrfType? (← inferType hExpr)
        | throwErrorAt hStx "ipra_qsum_split: `{hStx}` is not a `PRAAx` derivation"
      unless (← isDefEqSafe hN n) && (← isDefEqSafe hΓ Γ) do return none
      if let some (l, r) := matchFmEq? hφ then
        if ← isDefEqSafe l N then
          if let some (A, B) := matchPTmAdd? r then
            let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
            let rhs ← mkQAdd n (← mkSum n f A x) (← mkSum n offF B (← mkPairT n A x))
            let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_of_eq
              #[some n, some Γ, some f, some N, some A, some B, some x, some (← castEqLhsIfNeeded l N hExpr)]
            return some (rhs, ← castLhs pf)
        if ← isDefEqSafe r N then
          if let some (A, B) := matchPTmAdd? l then
            let hSym ← mkEqSymmPrf hExpr
            let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
            let rhs ← mkQAdd n (← mkSum n f A x) (← mkSum n offF B (← mkPairT n A x))
            let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_of_eq
              #[some n, some Γ, some f, some N, some A, some B, some x, some (← castEqLhsIfNeeded r N hSym)]
            return some (rhs, ← castLhs pf)
      if let some (A, B) := matchLe? hφ then
        if ← isDefEqSafe B N then
          let mon ← mkAppOptM ``LeanProofs.IPRA.PTm.monus #[some n, some N, some A]
          let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
          let rhs ← mkQAdd n (← mkSum n f A x) (← mkSum n offF mon (← mkPairT n A x))
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_of_le
            #[some n, some Γ, some f, some N, some A, some x, some hExpr]
          return some (rhs, ← castLhs pf)
      return none
    | .explicit aStx bStx =>
      let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
      let A ← elabTerm aStx (some ptmN)
      let B ← elabTerm bStx (some ptmN)
      let sumAB ← mkAppM ``HAdd.hAdd #[A, B]
      let hEq ← match ← proveBoundEq? goal n Γ N sumAB with
        | some p => pure p
        | none =>
          let mv ← mkFreshExprMVar (← mkPrfType n Γ (← mkFmEq n N sumAB))
          sideGoals.modify (·.push mv.mvarId!)
          pure mv
      let offF ← mkAppM ``LeanProofs.IPRA.offB #[f]
      let rhs ← mkQAdd n (← mkSum n f A x) (← mkSum n offF B (← mkPairT n A x))
      let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_split_of_eq
        #[some n, some Γ, some f, some N, some A, some B, some x, some hEq]
      return some (rhs, ← castLhs pf)
  let res? ← applyFormulaRewrite goal "ipra_qsum_split" atHyp? userDefs stepSplit (firstOnly := true)
  let sides ← sideGoals.get
  match res? with
  | some g => return #[g] ++ sides
  | none => return sides

/-! ### Engine 4: `ipra_qsum_shift` -/

private def runQSumShift (goal : MVarId) (withOpt : Option (Syntax.TSepArray `term ","))
    (atHyp? : Option Ident) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Option MVarId) := do
  let (userDefs, _) ← goal.withContext (splitUserArgs userLs)
  let hints : Array Expr ← match withOpt with
    | some hs => goal.withContext (hs.getElems.mapM fun t => elabTerm t none)
    | none => pure #[]
  let stepShift (n Γ e : Expr) : TacticM (Option (Expr × Expr)) := do
    let some (f, N, x, castLhs) ← matchSumHead? n Γ e | return none
    -- Determine `(M, hN?)` where either `N = succ M` or a hint proves `N ≐ succ M`
    let (M, hN?) ← do
      if let some m := matchPTmSucc? N then
        pure (m, none)
      else
        let mut found : Option (Expr × Expr) := none
        for h in hints do
          let some (hN, hΓ, hφ) ← parsePrfType? (← inferType h) | continue
          unless (← isDefEqSafe hN n) && (← isDefEqSafe hΓ Γ) do continue
          if let some (l, r) := matchFmEq? hφ then
            if ← isDefEqSafe l N then
              if let some m := matchPTmSucc? r then
                found := some (m, ← castEqLhsIfNeeded l N h)
                break
            if ← isDefEqSafe r N then
              if let some m := matchPTmSucc? l then
                found := some (m, ← castEqLhsIfNeeded r N (← mkEqSymmPrf h))
                break
        match found with
        | some res => pure (res.1, some res.2)
        | none => return none
    -- Readback the `zero` term
    let z0 ← mkZeroPTm n
    let node ← fromBody userDefs f x
    let (read0, pfRead0) ← buildReadbackUnshifted n Γ node z0 x
    -- Check if any hint proves `read0 ≐ qzero` or `inst2 f zero x ≐ qzero`
    let qz ← mkQZeroPTm n
    let raw0 ← mkInst2 n f z0 x
    let mut hZero? : Option Expr := none
    for h in hints do
      let some (hN, hΓ, hφ) ← parsePrfType? (← inferType h) | continue
      unless (← isDefEqSafe hN n) && (← isDefEqSafe hΓ Γ) do continue
      if let some (l, r) := matchFmEq? hφ then
        if (← isDefEqSafe l read0) && (← isDefEqSafe r qz) then
          hZero? := some (← mkEqTransPrf pfRead0 (← castEqLhsIfNeeded l read0 h))
          break
        if (← isDefEqSafe l raw0) && (← isDefEqSafe r qz) then
          hZero? := some (← castEqLhsIfNeeded l raw0 h)
          break
    let shF ← mkAppM ``LeanProofs.IPRA.shiftBody #[f]
    let tailSum ← mkSum n shF M x
    if let some h0 := hZero? then
      let pf ← match hN? with
        | none =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_zero_first
            #[some n, some Γ, some f, some M, some x, some h0]
        | some hN =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_zero_first_of_eq
            #[some n, some Γ, some f, some N, some M, some x, some hN, some h0]
      return some (tailSum, ← castLhs pf)
    else
      let pf0 ← match hN? with
        | none =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_shift_first
            #[some n, some Γ, some f, some M, some x]
        | some hN =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_shift_of_eq
            #[some n, some Γ, some f, some N, some M, some x, some hN]
      let pfClean ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qadd_congr
        #[pfRead0, ← mkEqReflPrf n Γ tailSum]
      let rhs ← mkQAdd n read0 tailSum
      return some (rhs, ← castLhs (← mkEqTransPrf pf0 pfClean))
  applyFormulaRewrite goal "ipra_qsum_shift" atHyp? userDefs stepShift (firstOnly := true)

/-! ### Engine 5: `ipra_qsum_cut` -/

private def runQSumCut (goal : MVarId) (fromOpt : Option Term)
    (pIdents : Array Ident) (carryOpt : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array MVarId) := do
  let (userDefs, simpLs) ← goal.withContext (splitUserArgs userLs)
  let (n, Γ, goalφ) ← parsePrfGoal goal
  let carried ← elabCarrySpecs goal n Γ carryOpt
  let extraPfs := carried.map Prod.snd
  let φ ← goal.withContext (peelHead userDefs goalφ)
  let finishCast (pf : Expr) : MetaM Expr :=
    if φ == goalφ then pure pf
    else do
      let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
      mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, pf]
  let some (lhs, rhs) := matchFmEq? φ
    | throwError "ipra_qsum_cut: expected an equality goal `LHS ≐ RHS`, got `{goalφ}`"
  let lhsP ← goal.withContext (peelHead userDefs lhs)
  let rhsP ← goal.withContext (peelHead userDefs rhs)
  let some (fL, NL, xL, castL) ← goal.withContext (matchSumHead? n Γ lhsP)
    | throwError "ipra_qsum_cut: could not recognize LHS `{lhs}` as a Gaussian sum"
  let some (fR, NR, xR, _castR) ← goal.withContext (matchSumHead? n Γ rhsP)
    | throwError "ipra_qsum_cut: could not recognize RHS `{rhs}` as a Gaussian sum"
  let wrapLR (pf : Expr) : MetaM Expr := do
    let p1 ← castL pf
    let p1 ← castEqLhsIfNeeded lhsP lhs p1
    let p2 ← castEqRhsIfNeeded (← mkSum n fR NR xR) rhsP p1
    let p2 ← castEqRhsIfNeeded rhsP rhs p2
    finishCast p2

  -- Check Head Cut first: `fR = offB fL`, `xR = pairT A xL`
  let isHeadCut? : Option (Expr × Expr) ← goal.withContext do
    if fR.isAppOfArity ``LeanProofs.IPRA.offB 1 then
      if ← isDefEqSafe fR.getAppArgs[0]! fL then
        if let some (A, xR', _) ← matchPairT? userDefs xR then
          if ← isDefEqSafe xR' xL then
            return some (A, NR)
    return none

  if let some (A, B) := isHeadCut? then
    let sumAB ← goal.withContext (mkAppM ``HAdd.hAdd #[A, B])
    let fromPf? : Option Expr ← match fromOpt with
      | some t => some <$> goal.withContext (elabTerm t none)
      | none => pure none
    let hN? : Option Expr ← do
      if ← goal.withContext (isDefEqSafe NL sumAB) then pure none
      else
        let cands := match fromPf? with | some p => #[p] ++ extraPfs | none => extraPfs
        let some p ← proveBoundEq? goal n Γ NL sumAB cands
          | throwError "ipra_qsum_cut: could not prove `{NL} ≐ {A} + {B}` for head cut"
        pure (some p)
    let nodeL ← goal.withContext (fromBody userDefs fL xL)
    let innerGoal ← goal.withContext do
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shA ← mkShiftPTm n A
      let shX ← mkShiftPTm n xL
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shA]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let (readL, pfReadL) ← buildReadback n n1 Δ nodeL var0 shX
      let qz ← mkQZeroPTm n1
      let innerMVar ← mkFreshExprMVar (← mkPrfType n1 Δ (← mkFmEq n1 readL qz))
      let hz ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_zero
        #[pfReadL, innerMVar]
      let pfCut ← match hN? with
        | none =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cut_head
            #[some n, some Γ, some fL, some A, some B, some xL, some hz]
        | some hN =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cut_head_of_eq
            #[some n, some Γ, some fL, some NL, some A, some B, some xL, some hN, some hz]
      goal.assign (← wrapLR pfCut)
      return innerMVar.mvarId!
    let out ← enterAndSimplifyShift innerGoal 1 (pIdents.take 1) carried simpLs
    return #[out]

  -- Otherwise: Tail Cut `sum f X x ≐ sum f A x` (symmetric if `A` is on LHS? Require `le NR NL`)
  unless (← goal.withContext (isDefEqSafe fL fR)) && (← goal.withContext (isDefEqSafe xL xR)) do
    throwError "ipra_qsum_cut: tail cut requires matching sum body and datum on both sides"
  let (X, A) := (NL, NR)
  let fromPf? : Option Expr ← match fromOpt with
    | some t => some <$> goal.withContext (elabTerm t none)
    | none => pure none
  let hAX ← do
    let cands := match fromPf? with | some p => #[p] ++ extraPfs | none => extraPfs
    match ← proveLe? goal n Γ A X cands with
    | some p => pure p
    | none => throwError "ipra_qsum_cut: could not prove `le {A} {X}` (supply via `from h`)"
  let nodeL ← goal.withContext (fromBody userDefs fL xL)
  -- Mode: 1 ident `[hi]` -> offset mode (`qsum_cut_tail_offset`); 0 or 2 idents -> `lt`/`le` mode (`qsum_cut_tail_lt`)
  if pIdents.size == 1 then
    let innerGoal ← goal.withContext do
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let mon ← mkAppOptM ``LeanProofs.IPRA.PTm.monus #[some n, some X, some A]
      let shMon ← mkShiftPTm n mon
      let shA ← mkShiftPTm n A
      let shX ← mkShiftPTm n xL
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shMon]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let idxOff ← mkAppM ``HAdd.hAdd #[shA, var0]
      let (readL, pfReadL) ← buildReadback n n1 Δ nodeL idxOff shX
      let qz ← mkQZeroPTm n1
      let innerMVar ← mkFreshExprMVar (← mkPrfType n1 Δ (← mkFmEq n1 readL qz))
      let hz ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_zero
        #[pfReadL, innerMVar]
      let pfCut ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cut_tail_offset
        #[some n, some Γ, some fL, some A, some X, some xL, some hAX, some hz]
      goal.assign (← wrapLR pfCut)
      return innerMVar.mvarId!
    let out ← enterAndSimplifyShift innerGoal 1 pIdents carried simpLs
    return #[out]
  else
    let innerGoal ← goal.withContext do
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shXBound ← mkShiftPTm n X
      let shA ← mkShiftPTm n A
      let shDat ← mkShiftPTm n xL
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shXBound]
      let leFm ← mkAppOptM ``LeanProofs.IPRA.le #[some n1, some shA, some var0]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ1 ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let Δ2 ← mkAppM ``List.cons #[leFm, Δ1]
      let (readL, pfReadL) ← buildReadback n n1 Δ2 nodeL var0 shDat
      let qz ← mkQZeroPTm n1
      let innerMVar ← mkFreshExprMVar (← mkPrfType n1 Δ2 (← mkFmEq n1 readL qz))
      let hz ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp2_congr_zero
        #[pfReadL, innerMVar]
      let pfCut ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cut_tail_lt
        #[some n, some Γ, some fL, some A, some X, some xL, some hAX, some hz]
      goal.assign (← wrapLR pfCut)
      return innerMVar.mvarId!
    let out ← enterAndSimplifyShift innerGoal 2 pIdents carried simpLs
    return #[out]

/-! ### Engine 6: `ipra_qsum_dist` / `ipra_qsum_bound` -/

private def runQSumDist (goal : MVarId) (explicitAD? : Option (Term × Term))
    (hi? : Option Ident) (carryOpt : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array MVarId) := do
  let (userDefs, simpLs) ← goal.withContext (splitUserArgs userLs)
  let (n, Γ, goalφ) ← parsePrfGoal goal
  let carried ← elabCarrySpecs goal n Γ carryOpt
  let extraPfs := carried.map Prod.snd
  let pIdents : Array Ident := match hi? with | some h => #[h] | none => #[]
  let φ ← goal.withContext (peelHead userDefs goalφ)
  let finishCast (pf : Expr) : MetaM Expr :=
    if φ == goalφ then pure pf
    else do
      let hφ ← mkExpectedTypeHint (← mkEqRefl φ) (← mkEq φ goalφ)
      mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_cast_prf #[hφ, pf]

  -- Helper to infer `(A, D')` from target `(R, D_goal)` and sum bound `N`
  let inferAD (N R Dgoal : Expr) : TacticM (Expr × Expr) := do
    match explicitAD? with
    | some (aStx, dStx) =>
      goal.withContext do
        let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
        pure (← elabTerm aStx (some ptmN), ← elabTerm dStx (some ptmN))
    | none =>
      if let some (l, r) := matchPTmMul? R then
        if ← goal.withContext (isDefEqSafe l N) then return (r, Dgoal)
        if ← goal.withContext (isDefEqSafe r N) then return (l, Dgoal)
      -- Also try peeling `R` once
      let rP ← goal.withContext (peelHead userDefs R)
      if let some (l, r) := matchPTmMul? rP then
        if ← goal.withContext (isDefEqSafe l N) then return (r, Dgoal)
        if ← goal.withContext (isDefEqSafe r N) then return (l, Dgoal)
      throwError "ipra_qsum_dist: could not infer per-term numerator from `{R}` and bound `{N}` (pass explicit `A D`)"

  let mut sideGoals : Array MVarId := #[]

  -- Helper to obtain `le one d` (via `ipra_metric_pos` or emit side goal)
  let getPos (d : Expr) (sgs : IO.Ref (Array MVarId)) : TacticM Expr := do
    if let some p ← provePos? goal n Γ d then return p
    let mv ← goal.withContext (mkFreshExprMVar (← mkPrfType n Γ (← mkLe n (← mkOnePTm n) d)))
    sgs.modify (·.push mv.mvarId!)
    return mv

  -- Helper to obtain `le a b` (via `ipra_le!` or emit side goal)
  let getLe (a b : Expr) (sgs : IO.Ref (Array MVarId)) : TacticM Expr := do
    if let some p ← proveLe? goal n Γ a b extraPfs then return p
    let mv ← goal.withContext (mkFreshExprMVar (← mkPrfType n Γ (← mkLe n a b)))
    sgs.modify (·.push mv.mvarId!)
    return mv

  let sgsRef ← IO.mkRef (#[] : Array MVarId)

  -- Case 1: `distanceBounded LHS RHS R Dgoal`
  if let some (lhs, rhs, R, Dgoal) := matchDistanceBounded? φ then
    let some cL ← compileQSum goal n Γ userDefs extraPfs none lhs
      | throwError "ipra_qsum_dist: could not recognize LHS `{lhs}` as a Gaussian-rational sum"
    let some cR ← compileQSum goal n Γ userDefs extraPfs cL.bound? rhs
      | throwError "ipra_qsum_dist: could not recognize RHS `{rhs}` as a Gaussian-rational sum"
    let some Nchosen := cL.bound?.orElse fun () => cR.bound?
      | throwError "ipra_qsum_dist: both sides are `qzero` with no sum bound"
    let cRBoundAdj? : Option Expr ← match cL.bound?, cR.bound? with
      | some nL, some nR =>
        if ← goal.withContext (isDefEqSafe nL nR) then pure none
        else
          let some hEq ← proveBoundEq? goal n Γ nL nR extraPfs
            | throwError "ipra_qsum_dist: could not reconcile sum bounds `{nL}` and `{nR}`"
          pure (some hEq)
      | _, _ => pure none
    let (A, D') ← inferAD Nchosen R Dgoal
    let hD' ← getPos D' sgsRef
    let NA ← goal.withContext (mkAppM ``HMul.hMul #[Nchosen, A])
    let sameRad ← goal.withContext do
      pure ((← isDefEqSafe NA R) && (← isDefEqSafe D' Dgoal))
    let (hDgoal?, hCross?) ← if sameRad then pure (none, none)
      else do
        let hDg ← getPos Dgoal sgsRef
        let lhsCross ← goal.withContext (mkAppM ``HMul.hMul #[NA, Dgoal])
        let rhsCross ← goal.withContext (mkAppM ``HMul.hMul #[R, D'])
        let hC ← getLe lhsCross rhsCross sgsRef
        pure (some hDg, some hC)
    let innerGoal ← goal.withContext do
      let pfCompileL ← cL.compilePf Nchosen
      let nRActual := cR.bound?.getD Nchosen
      let pfCompileR ← cR.compilePf nRActual
      let pfCompileR' ← match cRBoundAdj? with
        | none => pure pfCompileR
        | some hLR =>
          let pfIdx ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr
            #[some n, some Γ, some cR.body, some nRActual, some Nchosen, some cR.datum, some cR.datum,
              some (← mkEqSymmPrf hLR), some (← mkEqReflPrf n Γ cR.datum)]
          mkEqTransPrf pfCompileR pfIdx
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shN ← mkShiftPTm n Nchosen
      let shDL ← mkShiftPTm n cL.datum
      let shDR ← mkShiftPTm n cR.datum
      let shA ← mkShiftPTm n A
      let shD' ← mkShiftPTm n D'
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shN]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let (readL, pfReadL) ← buildReadback n n1 Δ cL.node var0 shDL
      let (readR, pfReadR) ← buildReadback n n1 Δ cR.node var0 shDR
      let innerDist ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded
        #[some n1, some readL, some readR, some shA, some shD']
      let innerMVar ← mkFreshExprMVar (← mkPrfType n1 Δ innerDist)
      let hAll ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_dist
        #[pfReadL, pfReadR, innerMVar]
      let pfSum ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_distance_bounded
        #[some n, some Γ, some cL.body, some cR.body, some Nchosen, some cL.datum, some cR.datum,
          some A, some D', some hD', some hAll]
      let pfEndpoints ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_distance_congr_lr
        #[← mkEqSymmPrf pfCompileL, ← mkEqSymmPrf pfCompileR', pfSum]
      let pfFinal ← match hDgoal?, hCross? with
        | some hDg, some hC =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder.distance_radius_mono
            #[some n, some Γ, some lhs, some rhs, some NA, some D', some R, some Dgoal,
              some hD', some hDg, some hC, some pfEndpoints]
        | _, _ => pure pfEndpoints
      goal.assign (← finishCast pfFinal)
      return innerMVar.mvarId!
    let out ← enterAndSimplifyShift innerGoal 1 pIdents carried simpLs
    sideGoals := ← sgsRef.get
    return #[out] ++ sideGoals

  -- Case 2: `bounded LHS R Dgoal`
  if let some (lhs, R, Dgoal) := matchBounded? φ then
    let some cL ← compileQSum goal n Γ userDefs extraPfs none lhs
      | throwError "ipra_qsum_bound: could not recognize `{lhs}` as a Gaussian-rational sum"
    let some Nchosen := cL.bound?
      | throwError "ipra_qsum_bound: expression is `qzero` with no sum bound"
    let (A, D') ← inferAD Nchosen R Dgoal
    let hD' ← getPos D' sgsRef
    let NA ← goal.withContext (mkAppM ``HMul.hMul #[Nchosen, A])
    let sameRad ← goal.withContext do
      pure ((← isDefEqSafe NA R) && (← isDefEqSafe D' Dgoal))
    let (hDgoal?, hCross?) ← if sameRad then pure (none, none)
      else do
        let hDg ← getPos Dgoal sgsRef
        let lhsCross ← goal.withContext (mkAppM ``HMul.hMul #[NA, Dgoal])
        let rhsCross ← goal.withContext (mkAppM ``HMul.hMul #[R, D'])
        let hC ← getLe lhsCross rhsCross sgsRef
        pure (some hDg, some hC)
    let innerGoal ← goal.withContext do
      let pfCompileL ← cL.compilePf Nchosen
      let n1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
      let var0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1,
          some (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) n1), some (mkNatLit 0), none])]
      let shN ← mkShiftPTm n Nchosen
      let shDL ← mkShiftPTm n cL.datum
      let shA ← mkShiftPTm n A
      let shD' ← mkShiftPTm n D'
      let ltFm ← mkAppOptM ``LeanProofs.IPRA.lt #[some n1, some var0, some shN]
      let shiftΓ ← mkShiftΓ n Γ
      let Δ ← mkAppM ``List.cons #[ltFm, shiftΓ]
      let (readL, pfReadL) ← buildReadback n n1 Δ cL.node var0 shDL
      let innerBnd ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded
        #[some n1, some readL, some shA, some shD']
      let innerMVar ← mkFreshExprMVar (← mkPrfType n1 Δ innerBnd)
      let hAll ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_all_imp_congr_bound
        #[pfReadL, innerMVar]
      let pfSum ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_bounded
        #[some n, some Γ, some cL.body, some Nchosen, some cL.datum, some A, some D',
          some hD', some hAll]
      let pfEndpoint ← mkAppM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_bound_congr_l
        #[← mkEqSymmPrf pfCompileL, pfSum]
      let pfFinal ← match hDgoal?, hCross? with
        | some hDg, some hC =>
          mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.bounded_radius_mono
            #[some n, some Γ, some lhs, some NA, some D', some R, some Dgoal,
              some hD', some hDg, some hC, some pfEndpoint]
        | _, _ => pure pfEndpoint
      goal.assign (← finishCast pfFinal)
      return innerMVar.mvarId!
    let out ← enterAndSimplifyShift innerGoal 1 pIdents carried simpLs
    sideGoals := ← sgsRef.get
    return #[out] ++ sideGoals

  throwError "ipra_qsum_dist: expected a `distanceBounded` or `bounded` goal, got `{goalφ}`"

/-! ### Engine 7: `ipra_qsum_unfold` -/

/-- Quick syntactic canonicality certificate for Gaussian-rational sum results (no `whnf`). -/
private def synthQuickCanon? (n Γ e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qzero_canonical
      #[some n, some Γ])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd_canonical
      #[some n, some Γ, some a[1]!, some a[2]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul_canonical
      #[some n, some Γ, some a[1]!, some a[2]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative_canonical
      #[some n, some Γ, some e.getAppArgs[1]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub_canonical
      #[some n, some Γ, some a[1]!, some a[2]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale 3 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale.natScale_canonical
      #[some n, some Γ, some a[1]!, some a[2]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum 4 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_canonical
      #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row 5 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_canonical
      #[some n, some Γ,
        some (← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowBody #[a[1]!]),
        some a[3]!, some (← mkPairT n a[2]! a[4]!)])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column 5 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_canonical
      #[some n, some Γ,
        some (← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnBody #[a[1]!]),
        some a[3]!, some (← mkPairT n a[2]! a[4]!)])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst 5 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_first_canonical
      #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!, some a[4]!])
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst 5 then
    let a := e.getAppArgs
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_first_canonical
      #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!, some a[4]!])
  return none

private def runQSumUnfold (goal : MVarId) (atHyp? : Option Ident)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Option MVarId) := do
  let (userDefs, _) ← goal.withContext (splitUserArgs userLs)
  let stepUnfold (n Γ e : Expr) : TacticM (Option (Expr × Expr)) := do
    -- `qadd qzero t` / `qadd t qzero` cleanup when `t` is canonical
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
      let a := e.getAppArgs
      if a[1]!.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
        if let some hC ← synthQuickCanon? n Γ a[2]! then
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_qadd_zero_left
            #[some n, some Γ, some a[2]!, some hC]
          return some (a[2]!, pf)
      if a[2]!.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
        if let some hC ← synthQuickCanon? n Γ a[1]! then
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_qadd_zero_right
            #[some n, some Γ, some a[1]!, some hC]
          return some (a[1]!, pf)
      return none

    -- `row mat i M x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row 5 then
      let a := e.getAppArgs
      let (mat, i, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      if ← isZeroPTm? M then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_zero
          #[some n, some Γ, some mat, some i, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row #[some n, some mat, some i, some (← mkZeroPTm n), some x]) e pf)
      if let some m := matchPTmSucc? M then
        let prev ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row
          #[some n, some mat, some i, some m, some x]
        let term ← mkInst3 n mat i m x
        let rhs ← mkQAdd n prev term
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_succ
          #[some n, some Γ, some mat, some i, some m, some x]
        return some (rhs, pf)
      return none

    -- `column mat j N x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column 5 then
      let a := e.getAppArgs
      let (mat, j, N, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      if ← isZeroPTm? N then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_zero
          #[some n, some Γ, some mat, some j, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column #[some n, some mat, some j, some (← mkZeroPTm n), some x]) e pf)
      if let some m := matchPTmSucc? N then
        let prev ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column
          #[some n, some mat, some j, some m, some x]
        let term ← mkInst3 n mat m j x
        let rhs ← mkQAdd n prev term
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_succ
          #[some n, some Γ, some mat, some j, some m, some x]
        return some (rhs, pf)
      return none

    -- `rowFirst mat N M x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst 5 then
      let a := e.getAppArgs
      let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      if ← isZeroPTm? N then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_first_zero_rows
          #[some n, some Γ, some mat, some M, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst #[some n, some mat, some (← mkZeroPTm n), some M, some x]) e pf)
      if ← isZeroPTm? M then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_first_zero_columns
          #[some n, some Γ, some mat, some N, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst #[some n, some mat, some N, some (← mkZeroPTm n), some x]) e pf)
      if let some n' := matchPTmSucc? N then
        let prev ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.rowFirst
          #[some n, some mat, some n', some M, some x]
        let term ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row
          #[some n, some mat, some n', some M, some x]
        let rhs ← mkQAdd n prev term
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.row_first_succ
          #[some n, some Γ, some mat, some n', some M, some x]
        return some (rhs, pf)
      return none

    -- `columnFirst mat N M x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst 5 then
      let a := e.getAppArgs
      let (mat, N, M, x) := (a[1]!, a[2]!, a[3]!, a[4]!)
      if ← isZeroPTm? N then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_first_zero_rows
          #[some n, some Γ, some mat, some M, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst #[some n, some mat, some (← mkZeroPTm n), some M, some x]) e pf)
      if ← isZeroPTm? M then
        let qz ← mkQZeroPTm n
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_first_zero_columns
          #[some n, some Γ, some mat, some N, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst #[some n, some mat, some N, some (← mkZeroPTm n), some x]) e pf)
      if let some m' := matchPTmSucc? M then
        let prev ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.columnFirst
          #[some n, some mat, some N, some m', some x]
        let term ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column
          #[some n, some mat, some m', some N, some x]
        let rhs ← mkQAdd n prev term
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.column_first_succ
          #[some n, some Γ, some mat, some N, some m', some x]
        return some (rhs, pf)
      return none

    -- `GaussianRationalFiniteSum.sum f N x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum 4 then
      let a := e.getAppArgs
      let (f, N, x) := (a[1]!, a[2]!, a[3]!)
      let qz ← mkQZeroPTm n
      if ← isZeroPTm? N then
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_zero
          #[some n, some Γ, some f, some x]
        return some (qz, ← castEqLhsIfNeeded (← mkSum n f (← mkZeroPTm n) x) e pf)
      if let some (l, r) := matchPTmMul? N then
        if ← isZeroPTm? l then
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_zero_mul_left
            #[some n, some Γ, some f, some r, some x]
          return some (qz, ← castEqLhsIfNeeded (← mkSum n f (← mkAppM ``HMul.hMul #[← mkZeroPTm n, r]) x) e pf)
        if ← isZeroPTm? r then
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.QSumTactics.qsum_zero_mul_right
            #[some n, some Γ, some f, some l, some x]
          return some (qz, ← castEqLhsIfNeeded (← mkSum n f (← mkAppM ``HMul.hMul #[l, ← mkZeroPTm n]) x) e pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFubini.zero_body_sum
          #[some n, some Γ, some N, some x]
        return some (qz, pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.multiplyBody 1 then
        if let some (c, d, _) ← matchPairT? userDefs x then
          let f0 := f.getAppArgs[0]!
          let rhs ← mkQMul n c (← mkSum n f0 N d)
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_multiply
            #[some n, some Γ, some f0, some c, some N, some d]
          return some (rhs, ← castEqLhsIfNeeded (← mkSum n f N (← mkPairT n c d)) e pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pairAddBody 2 then
        if let some (d1, d2, _) ← matchPairT? userDefs x then
          let fa := f.getAppArgs
          let rhs ← mkQAdd n (← mkSum n fa[0]! N d1) (← mkSum n fa[1]! N d2)
          let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows.pair_sum_add
            #[some n, some Γ, some fa[0]!, some fa[1]!, some N, some d1, some d2]
          return some (rhs, ← castEqLhsIfNeeded (← mkSum n f N (← mkPairT n d1 d2)) e pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.addBody 2 then
        let fa := f.getAppArgs
        let rhs ← mkQAdd n (← mkSum n fa[0]! N x) (← mkSum n fa[1]! N x)
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_add
          #[some n, some Γ, some fa[0]!, some fa[1]!, some N, some x]
        return some (rhs, pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.negativeBody 1 then
        let f0 := f.getAppArgs[0]!
        let rhs ← mkQNeg n (← mkSum n f0 N x)
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.sum_negative
          #[some n, some Γ, some f0, some N, some x]
        return some (rhs, pf)
      if f.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.recodeBody 1 then
        let f0 := f.getAppArgs[0]!
        let rhs ← mkSum n f0 N x
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum.sum_recode
          #[some n, some Γ, some f0, some N, some x]
        return some (rhs, pf)
      if let some m := matchPTmSucc? N then
        let node ← fromBody userDefs f x
        let (readM, pfReadM) ← buildReadbackUnshifted n Γ node m x
        let prev ← mkSum n f m x
        let pf0 ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_succ
          #[some n, some Γ, some f, some m, some x]
        let pfClean ← mkAppM ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qadd_congr
          #[← mkEqReflPrf n Γ prev, pfReadM]
        let rhs ← mkQAdd n prev readM
        return some (rhs, ← mkEqTransPrf pf0 pfClean)
      return none

    -- `RationalFiniteSum.sum A N x`
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum 4 then
      let a := e.getAppArgs
      let (A, N, x) := (a[1]!, a[2]!, a[3]!)
      if ← isZeroPTm? N then
        let zLit ← mkAppOptM ``LeanProofs.IPRA.ZT.natLit #[some n, some (mkNatLit 0)]
        let rhs ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalIntegerNormalization.integerCode
          #[some n, some zLit]
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_zero
          #[some n, some Γ, some A, some x]
        let expL ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum
          #[some n, some A, some (← mkZeroPTm n), some x]
        return some (rhs, ← castEqLhsIfNeeded expL e pf)
      if let some m := matchPTmSucc? N then
        let prev ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum
          #[some n, some A, some m, some x]
        let trm ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.term
          #[some n, some A, some m, some x]
        let rhs ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.add
          #[some n, some prev, some trm]
        let pf ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_succ
          #[some n, some Γ, some A, some m, some x]
        return some (rhs, pf)
      return none

    return none
  applyFormulaRewrite goal "ipra_qsum_unfold" atHyp? userDefs stepUnfold

/-! ## Section 4: Public Syntax & Elaboration Rules -/

end LeanProofs.IPRA.Analysis.QSumTactics

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.QSumTactics

/-- `ipra_qsum_congr ([hi])? (with [c₁, …])? (using [d₁, …])?`:
reduce equality of Gaussian-rational sums (including `row`, `column`, `rowFirst`, `columnFirst`,
`deltaSum`, scalar multiples `qmul`/`natScale`, sums/differences/negations `qadd`/`qsub`/`qnegative`,
`qzero`, and `using [d]` wrappers), direct `termsEqual` / `zeroTerms`, or `RationalFiniteSum`
equality/monotonicity to a single shifted pointwise subgoal with all structural readbacks peeled. -/
syntax "ipra_qsum_congr" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Alias for `ipra_qsum_congr` emphasizing vanishing sums (`sum ... ≐ qzero` or `zeroTerms`). -/
syntax "ipra_qsum_zero" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_fubini (←)? (at h)? (using [d₁, …])?`:
interchange `rowFirst a N M x ↔ columnFirst a N M x` in the goal or `at h`. -/
syntax "ipra_qsum_fubini" (" ←")? (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_split (with h | A B)? (at h)? (using [d₁, …])?`:
split a Gaussian-rational sum at `A + B`, `succ j * R`, `R * succ j`, `with h` (`N ≐ A + B` or
`le A N`), or explicit `A B`. -/
syntax "ipra_qsum_split" (" with " term:max)? (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_qsum_split" colGt term:max colGt term:max (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_shift (with [h₁, …])? (at h)? (using [d₁, …])?`:
peel the `i = 0` term from `sum f (succ M) x` (or `N ≐ succ M` via `with [...]`), apply readback
to the `zero` term, and collapse `qadd qzero _` automatically when a zero-term proof is supplied. -/
syntax "ipra_qsum_shift" (" with " "[" term,* "]")? (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_cut (from hAN)? ([hi (, hle)?])? (with [c₁, …])? (using [d₁, …])?`:
trim a vanishing tail (`sum f X x ≐ sum f A x`, in 2-premise `lt`/`le` or 1-premise offset form)
or vanishing head (`sum f (A + B) x ≐ sum (offB f) B (pairT A x)`). -/
syntax "ipra_qsum_cut" (" from " term:max)? (" [" ident,* "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_dist (A D)? ([hi])? (with [c₁, …])? (using [d₁, …])?`:
reduce `distanceBounded LHS RHS R D` or `bounded LHS R D` over compiled Gaussian sums to a clean
shifted pointwise distance/magnitude subgoal with automatic positivity and radius reconciliation. -/
syntax "ipra_qsum_dist" (atomic(colGt term:max colGt term:max))? (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Alias for `ipra_qsum_dist` for `bounded` goals. -/
syntax "ipra_qsum_bound" (atomic(colGt term:max colGt term:max))? (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qsum_unfold (at h)? (using [d₁, …])?`:
single-pass unfolding of Gaussian and scalar rational sum redexes (`zero`, `succ`, `row`, `column`,
`rowFirst`, `columnFirst`, `multiplyBody`, `pairAddBody`, `addBody`, `negativeBody`, `recodeBody`,
`RationalFiniteSum`) with canonical-zero cleanup. -/
syntax "ipra_qsum_unfold" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_qsum_congr $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runQSumCongr goal hi cs simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_qsum_zero $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_qsum_congr $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?))

  | `(tactic| ipra_qsum_fubini $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let out? ← runQSumFubini goal false h simpLs
    setGoals (match out? with | some g => g :: rest | none => rest)

  | `(tactic| ipra_qsum_fubini ← $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let out? ← runQSumFubini goal true h simpLs
    setGoals (match out? with | some g => g :: rest | none => rest)

  | `(tactic| ipra_qsum_split $[with $hw]? $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let mode := match hw with | some t => SplitMode.withHyp t | none => SplitMode.auto
    let rem ← runQSumSplit goal mode h simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_qsum_split $a:term $b:term $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runQSumSplit goal (.explicit a b) h simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_qsum_shift $[with [$hs,*]]? $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let out? ← runQSumShift goal hs h simpLs
    setGoals (match out? with | some g => g :: rest | none => rest)

  | `(tactic| ipra_qsum_cut $[from $hf]? $[[$ps,*]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let pIdents := match ps with | some ps => ps.getElems | none => #[]
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runQSumCut goal hf pIdents cs simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_qsum_dist $[$a:term $d:term]? $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let explicitAD? := match a, d with | some aT, some dT => some (aT, dT) | _, _ => none
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runQSumDist goal explicitAD? hi cs simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_qsum_bound $[$a:term $d:term]? $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_qsum_dist $[$a $d]? $[[$hi]]? $[with [$cs,*]]? $[using [$ls,*]]?))

  | `(tactic| ipra_qsum_unfold $[at $h]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let out? ← runQSumUnfold goal h simpLs
    setGoals (match out? with | some g => g :: rest | none => rest)
