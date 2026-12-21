import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-!
# Regression Tests for `Analysis/RationalArithmetic/FiniteSums/QSumTactics`

Exercises every tactic and edge case documented in `QSumTactics.lean`:
`ipra_qsum_congr` / `ipra_qsum_zero`, `ipra_qsum_fubini`, `ipra_qsum_split`,
`ipra_qsum_shift`, `ipra_qsum_cut`, `ipra_qsum_dist` / `ipra_qsum_bound`,
and `ipra_qsum_unfold`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.QSumTactics.Tests

open LeanProofs.IPRA
open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative qsub bounded distanceBounded)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (natScale)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum
  (sum termsEqual addBody multiplyBody)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini
  (row rowBody column columnBody rowFirst columnFirst)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (recodeBody)
open LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows (pairAddBody)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms negativeBody)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)

section Fixtures

private def mySumWrapper {n : ℕ} (f : PTm 2) (N a b : PTm n) : PTm n :=
  sum f N (pairT a b)

private def myPairData {n : ℕ} (a b : PTm n) : PTm n := pairT a b

ipra_subst myPairData

private def myDoubleWrapper {n : ℕ} (M : PTm 3) (N K x : PTm n) : PTm n :=
  rowFirst M N K x

end Fixtures

/-! ## 1. `ipra_qsum_congr` / `ipra_qsum_zero` Tests -/

section CongrTests

/-- 1. Basic `sum` congruence with `[hi]` and carried hypothesis `with [h]`. -/
theorem test_congr_basic_with_hi {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] termsEqual f g N x y) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g N y := by
  ipra_qsum_congr [hi] with [h]
  exact GaussianRationalFiniteSum.term_equal_at f g _ _ _ (var 0) h hi

/-- 2. Basic `sum` congruence WITHOUT `[hi]` (verifies zero `unusedVariables` warning). -/
theorem test_congr_no_hi {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (N x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i u v : PTm m),
      Δ ⊢[PRAAx] inst2 f i u ≐ inst2 g i v) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g N y := by
  ipra_qsum_congr
  exact h (var 0) (Syn.shift x) (Syn.shift y)

/-- 3. `row M i N x ≐ sum f N y` (verifies `row_body_at` does NOT corrupt readback). -/
theorem test_congr_row_vs_sum {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (i N x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a j u v : PTm m),
      Δ ⊢[PRAAx] inst3 M a j u ≐ inst2 f j v) :
    Γ ⊢[PRAAx] row M i N x ≐ sum f N y := by
  ipra_qsum_congr
  exact h (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift y)

/-- 4. `column M j N x ≐ qmul c (row M' i N y)` (scalar multiplication + `column`/`row`). -/
theorem test_congr_col_vs_qmul_row {n : ℕ} {Γ : List (Fm PTm n)}
    (M M' : PTm 3) (i j N c x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k a b s u v : PTm m),
      Δ ⊢[PRAAx] inst3 M k b u ≐ qmul s (inst3 M' a k v)) :
    Γ ⊢[PRAAx] column M j N x ≐ qmul c (row M' i N y) := by
  ipra_qsum_congr
  exact h (var 0) (Syn.shift i) (Syn.shift j) (Syn.shift c) (Syn.shift x) (Syn.shift y)

/-- 5. Left and right scalar multiplication `qmul c (sum ...)` and `qmul (sum ...) c`. -/
theorem test_congr_qmul_left_right {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (N c x y : PTm n)
    (hL : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k s u v : PTm m),
      Δ ⊢[PRAAx] qmul s (inst2 f k u) ≐ inst2 g k v)
    (hR : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k s u v : PTm m),
      Δ ⊢[PRAAx] qmul (inst2 f k u) s ≐ inst2 g k v) :
    Γ ⊢[PRAAx] (qmul c (sum f N x) ≐ sum g N y) ⋏ (qmul (sum f N x) c ≐ sum g N y) := by
  refine .andI ?_ ?_
  · ipra_qsum_congr
    exact hL (var 0) (Syn.shift c) (Syn.shift x) (Syn.shift y)
  · ipra_qsum_congr
    exact hR (var 0) (Syn.shift c) (Syn.shift x) (Syn.shift y)

/-- 6. `natScale k (sum f N x) ≐ sum g N y`. -/
theorem test_congr_natScale {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (k N x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i t u v : PTm m),
      Δ ⊢[PRAAx] natScale t (inst2 f i u) ≐ inst2 g i v) :
    Γ ⊢[PRAAx] natScale k (sum f N x) ≐ sum g N y := by
  ipra_qsum_congr
  exact h (var 0) (Syn.shift k) (Syn.shift x) (Syn.shift y)

/-- 7. `sum f N x ≐ qadd (sum g N y) (sum h N z)` (different data -> `pairAddBody`). -/
theorem test_congr_qadd_diff_data {n : ℕ} {Γ : List (Fm PTm n)}
    (f g h : PTm 2) (N x y z : PTm n)
    (hp : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i u v w : PTm m),
      Δ ⊢[PRAAx] inst2 f i u ≐ qadd (inst2 g i v) (inst2 h i w)) :
    Γ ⊢[PRAAx] sum f N x ≐ qadd (sum g N y) (sum h N z) := by
  ipra_qsum_congr
  exact hp (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift z)

/-- 8. `qsub` and `qnegative` sum congruence. -/
theorem test_congr_qsub_and_qneg {n : ℕ} {Γ : List (Fm PTm n)}
    (f g h : PTm 2) (N x y z : PTm n)
    (hs : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i u v w : PTm m),
      Δ ⊢[PRAAx] inst2 f i u ≐ qsub (inst2 g i v) (inst2 h i w))
    (hn : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i u v : PTm m),
      Δ ⊢[PRAAx] inst2 f i u ≐ qnegative (inst2 g i v)) :
    Γ ⊢[PRAAx] (sum f N x ≐ qsub (sum g N y) (sum h N z)) ⋏
      (sum f N x ≐ qnegative (sum g N y)) := by
  refine .andI ?_ ?_
  · ipra_qsum_congr
    exact hs (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift z)
  · ipra_qsum_congr
    exact hn (var 0) (Syn.shift x) (Syn.shift y)

/-- 9. Vanishing sums (`ipra_qsum_zero` in both orientations) with carried hypothesis. -/
theorem test_qsum_zero_both_sides {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (i j R z x : PTm n) (hFlag : Γ ⊢[PRAAx] le one i)
    (hRow : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a b r u : PTm m),
      (Δ ⊢[PRAAx] le one a) → (Δ ⊢[PRAAx] inst3 M b r (pairT a u) ≐ qzero))
    (hSum : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (r u : PTm m),
      Δ ⊢[PRAAx] qzero ≐ inst2 f r u) :
    Γ ⊢[PRAAx] (row M j R (pairT i z) ≐ qzero) ⋏ (qzero ≐ sum f R x) := by
  refine .andI ?_ ?_
  · ipra_qsum_zero with [hFlag]
    exact hRow (Syn.shift i) (Syn.shift j) (var 0) (Syn.shift z) hFlag
  · ipra_qsum_zero
    exact hSum (var 0) (Syn.shift x)

/-- 10. Nested `offB (offB (rowBody M))` multi-layer offset readback. -/
theorem test_congr_nested_offB {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (A B i N x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a b r k u v : PTm m),
      Δ ⊢[PRAAx] inst3 M r (a + (b + k)) u ≐ inst2 f k v) :
    Γ ⊢[PRAAx] sum (offB (offB (rowBody M))) N (pairT B (pairT A (pairT i x))) ≐ sum f N y := by
  ipra_qsum_congr
  exact h (Syn.shift A) (Syn.shift B) (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift y)

/-- 11. `shiftBody`, `multiplyBody`, `recodeBody`, and `addBody` readback. -/
theorem test_congr_compound_bodies {n : ℕ} {Γ : List (Fm PTm n)}
    (f g h : PTm 2) (c N x y : PTm n)
    (h1 : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (s k u v : PTm m),
      Δ ⊢[PRAAx] qmul s (inst2 f (succ k) u) ≐ recode (qadd (inst2 g k v) (inst2 h k v))) :
    Γ ⊢[PRAAx] sum (multiplyBody (shiftBody f)) N (pairT c x) ≐
      sum (recodeBody (GaussianRationalFiniteSum.addBody g h)) N y := by
  ipra_qsum_congr
  exact h1 (Syn.shift c) (var 0) (Syn.shift x) (Syn.shift y)

/-- 12. User wrapper `def` peeled via `using [mySumWrapper]` + local `let` binding. -/
theorem test_congr_user_wrapper_and_let {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (N a b y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k u v w : PTm m),
      Δ ⊢[PRAAx] inst2 f k (pairT u v) ≐ inst2 g k w) :
    Γ ⊢[PRAAx] mySumWrapper f N a b ≐ sum g N y := by
  let target := sum g N y
  change Γ ⊢[PRAAx] mySumWrapper f N a b ≐ target
  ipra_qsum_congr using [mySumWrapper]
  exact h (var 0) (Syn.shift a) (Syn.shift b) (Syn.shift y)

/-- 13. Bound reconciliation via `ipra_ring` (`A + B` vs `B + A`) and via local hypothesis `hMN`. -/
theorem test_congr_bound_reconciliation {n : ℕ} {Γ : List (Fm PTm n)}
    (f g : PTm 2) (A B M N x y : PTm n) (hMN : Γ ⊢[PRAAx] M ≐ N)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k u v : PTm m),
      Δ ⊢[PRAAx] inst2 f k u ≐ inst2 g k v) :
    Γ ⊢[PRAAx] (sum f (A + B) x ≐ sum g (B + A) y) ⋏ (sum f M x ≐ sum g N y) := by
  refine .andI ?_ ?_
  · ipra_qsum_congr
    exact h (var 0) (Syn.shift x) (Syn.shift y)
  · ipra_qsum_congr
    exact h (var 0) (Syn.shift x) (Syn.shift y)

/-- 14. Direct `termsEqual` and `zeroTerms` goals. -/
theorem test_congr_direct_predicates {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (r N x y : PTm n)
    (hEq : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a k u v : PTm m),
      Δ ⊢[PRAAx] inst3 M a k u ≐ inst2 f k v)
    (hZ : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a k u : PTm m),
      Δ ⊢[PRAAx] inst3 M a k u ≐ qzero) :
    Γ ⊢[PRAAx] termsEqual (rowBody M) f N (pairT r x) y ⋏ zeroTerms (rowBody M) N (pairT r x) := by
  refine .andI ?_ ?_
  · ipra_qsum_congr
    exact hEq (Syn.shift r) (var 0) (Syn.shift x) (Syn.shift y)
  · ipra_qsum_zero
    exact hZ (Syn.shift r) (var 0) (Syn.shift x)

/-- 15. Scalar `RationalFiniteSum.sum` extensionality and monotonicity. -/
theorem test_congr_scalar_rational_sum {n : ℕ} {Γ : List (Fm PTm n)}
    (A B : PTm 2) (N x y : PTm n)
    (hEq : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k u v : PTm m),
      Δ ⊢[PRAAx] RationalArgmin.rationalEq (RationalFiniteSum.term A k u) (RationalFiniteSum.term B k v))
    (hLE : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k u v : PTm m),
      Δ ⊢[PRAAx] RationalArgmin.rationalLE (RationalFiniteSum.term A k u) (RationalFiniteSum.term B k v)) :
    Γ ⊢[PRAAx] (RationalFiniteSum.sum A N x ≐ RationalFiniteSum.sum B N y) ⋏
      RationalArgmin.rationalLE (RationalFiniteSum.sum A N x) (RationalFiniteSum.sum B N y) := by
  refine .andI ?_ ?_
  · ipra_qsum_congr
    exact hEq (var 0) (Syn.shift x) (Syn.shift y)
  · ipra_qsum_congr
    exact hLE (var 0) (Syn.shift x) (Syn.shift y)

/-- 16. Auto-close when readbacks are definitionally equal. -/
theorem test_congr_autoclose {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (i N x : PTm n) :
    Γ ⊢[PRAAx] sum (rowBody M) N (pairT i x) ≐ row M i N x := by
  ipra_qsum_congr

/-- 17. `myPairData` opaque pair datum peeled via `using [myPairData]`. -/
theorem test_congr_user_pair_datum {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (r N x y : PTm n)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a k u v : PTm m),
      Δ ⊢[PRAAx] inst3 M a k u ≐ inst2 f k v) :
    Γ ⊢[PRAAx] sum (rowBody M) N (myPairData r x) ≐ sum f N y := by
  ipra_qsum_congr using [myPairData]
  exact h (Syn.shift r) (var 0) (Syn.shift x) (Syn.shift y)

end CongrTests

/-! ## 2. `ipra_qsum_fubini` Tests -/

section FubiniTests

/-- 18. `rowFirst → columnFirst` inside `qmul` and `←` reverse direction, plus `at h`. -/
theorem test_fubini_basic_and_at_hyp {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (N K w x y : PTm n)
    (h : Γ ⊢[PRAAx] rowFirst M N K x ≐ y) :
    Γ ⊢[PRAAx] (qmul w (rowFirst M N K x) ≐ qmul w (columnFirst M N K x)) ⋏
      (columnFirst M N K x ≐ y) := by
  ipra_qsum_fubini at h
  refine .andI ?_ h
  ipra_qsum_fubini

/-- 19. Composed `ipra_qsum_fubini` (with user wrapper) + `ipra_qsum_congr`. -/
theorem test_fubini_then_congr {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (N K x y : PTm n)
    (hCol : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (j R u v : PTm m),
      Δ ⊢[PRAAx] column M j R u ≐ inst2 f j v) :
    Γ ⊢[PRAAx] myDoubleWrapper M N K x ≐ sum f K y := by
  ipra_qsum_fubini using [myDoubleWrapper]
  ipra_qsum_congr
  exact hCol (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift y)

end FubiniTests

/-! ## 3. `ipra_qsum_split` Tests -/

section SplitTests

/-- 20. Split at `A + B`, `succ j * R`, `with h` (`N ≐ A + B` and `le A N`), explicit `A B`, and `at h`. -/
theorem test_split_modes {n : ℕ} {Γ : List (Fm PTm n)}
    (f : PTm 2) (A B N j R x y : PTm n)
    (hEq : Γ ⊢[PRAAx] N ≐ A + B) (hLe : Γ ⊢[PRAAx] le A N)
    (hHyp : Γ ⊢[PRAAx] sum f (A + B) x ≐ y) :
    Γ ⊢[PRAAx]
      (sum f (A + B) x ≐ qadd (sum f A x) (sum (offB f) B (pairT A x))) ⋏
      ((sum f (succ j * R) x ≐ qadd (sum f (j * R) x) (sum (offB f) R (pairT (j * R) x))) ⋏
      ((sum f N x ≐ qadd (sum f A x) (sum (offB f) B (pairT A x))) ⋏
      ((sum f N x ≐ qadd (sum f A x) (sum (offB f) (monus N A) (pairT A x))) ⋏
      ((sum f (B + A) x ≐ qadd (sum f A x) (sum (offB f) B (pairT A x))) ⋏
      (qadd (sum f A x) (sum (offB f) B (pairT A x)) ≐ y))))) := by
  ipra_qsum_split at hHyp
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ hHyp))))
  · ipra_qsum_split
  · ipra_qsum_split
  · ipra_qsum_split with hEq
  · ipra_qsum_split with hLe
  · ipra_qsum_split A B

end SplitTests

/-! ## 4. `ipra_qsum_shift` Tests -/

section ShiftTests

/-- 21. Plain `ipra_qsum_shift`, vanishing zero term `with [h0]`, `with [hN, h0]`, and `at h`. -/
theorem test_shift_modes {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (i N K x y : PTm n)
    (hN : Γ ⊢[PRAAx] N ≐ succ K)
    (h0Row : Γ ⊢[PRAAx] inst3 M i zero x ≐ qzero)
    (h0F : Γ ⊢[PRAAx] inst2 f zero x ≐ qzero)
    (hHyp : Γ ⊢[PRAAx] sum f (succ K) x ≐ y) :
    Γ ⊢[PRAAx]
      (row M i (succ K) x ≐ qadd (inst3 M i zero x) (sum (shiftBody (rowBody M)) K (pairT i x))) ⋏
      ((row M i (succ K) x ≐ sum (shiftBody (rowBody M)) K (pairT i x)) ⋏
      ((sum f N x ≐ sum (shiftBody f) K x) ⋏
      (sum (shiftBody f) K x ≐ y))) := by
  ipra_qsum_shift with [h0F] at hHyp
  refine .andI ?_ (.andI ?_ (.andI ?_ hHyp))
  · ipra_qsum_shift
  · ipra_qsum_shift with [h0Row]
  · ipra_qsum_shift with [hN, h0F]

end ShiftTests

/-! ## 5. `ipra_qsum_cut` Tests -/

section CutTests

/-- 22. Tail cut (`lt`/`le` 2-premise mode, offset 1-premise mode) and head cut. -/
theorem test_cut_modes {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f : PTm 2) (A B X R x : PTm n) (hAX : Γ ⊢[PRAAx] le A X)
    (hTail : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a r k u : PTm m),
      (Δ ⊢[PRAAx] le a k) → (Δ ⊢[PRAAx] row M k r u ≐ qzero))
    (hTailOff : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a k u : PTm m),
      Δ ⊢[PRAAx] inst2 f (a + k) u ≐ qzero)
    (hHead : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a k u : PTm m),
      (Δ ⊢[PRAAx] lt k a) → (Δ ⊢[PRAAx] inst2 f k u ≐ qzero)) :
    Γ ⊢[PRAAx]
      (rowFirst M X R x ≐ rowFirst M A R x) ⋏
      ((sum f X x ≐ sum f A x) ⋏
      (sum f (A + B) x ≐ sum (offB f) B (pairT A x))) := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_qsum_cut from hAX [_hj, hle]
    exact hTail (Syn.shift A) (Syn.shift R) (var 0) (Syn.shift x) hle
  · ipra_qsum_cut from hAX [_hj]
    exact hTailOff (Syn.shift A) (var 0) (Syn.shift x)
  · ipra_qsum_cut [hi]
    exact hHead (Syn.shift A) (var 0) (Syn.shift x) hi

-- Both tail bounds are anonymous. The carried proof must still cross
-- both, even when its context is hidden by a local definition.
private example {n : ℕ} {Γ : List (Fm PTm n)} (A X x : PTm (n + 1))
    (hAX : Γ.map Fm.shift ⊢[PRAAx] le A X)
    (hx : Γ.map Fm.shift ⊢[PRAAx] x ≐ qzero) :
    Γ.map Fm.shift ⊢[PRAAx] sum (var 1) X x ≐ sum (var 1) A x := by
  let Δ := Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] x ≐ qzero := hx
  ipra_qsum_cut from hAX with [h]
  simpa [inst2] using h

end CutTests

/-! ## 6. `ipra_qsum_dist` / `ipra_qsum_bound` Tests -/

section DistTests

/-- 23. Auto-inferred `distanceBounded` over `column` vs `offB (columnBody)` (mirroring `FrozenSuffix.column_error`). -/
theorem test_dist_column_offset {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (j B C E q x y : PTm n)
    (hCell : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k jj b c e qq u v : PTm m),
      (Δ ⊢[PRAAx] lt k (c * e)) →
      (Δ ⊢[PRAAx] distanceBounded (inst3 M k jj u) (inst3 M (b + k) jj v) (num 4) (unit qq))) :
    Γ ⊢[PRAAx] distanceBounded (column M j (C * E) x)
      (sum (offB (columnBody M)) (C * E) (pairT B (pairT j y))) ((C * E) * num 4) (unit q) := by
  ipra_qsum_dist [hi]
  exact hCell (var 0) (Syn.shift j) (Syn.shift B) (Syn.shift C) (Syn.shift E) (Syn.shift q)
    (Syn.shift x) (Syn.shift y) hi

/-- 24. Explicit `A D'` with radius relaxation and `ipra_qsum_bound` on `row`. -/
theorem test_dist_explicit_and_bound {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f g : PTm 2) (i N A D x y : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPair : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k a d u v : PTm m),
      Δ ⊢[PRAAx] distanceBounded (inst2 f k u) (inst2 g k v) a d)
    (hRow : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (ii k a d u : PTm m),
      Δ ⊢[PRAAx] bounded (inst3 M ii k u) a d) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (A * N + one) D ⋏
      bounded (row M i N x) (N * A) D := by
  refine .andI ?_ ?_
  · ipra_qsum_dist A D
    exact hPair (var 0) (Syn.shift A) (Syn.shift D) (Syn.shift x) (Syn.shift y)
  · ipra_qsum_bound
    exact hRow (Syn.shift i) (var 0) (Syn.shift A) (Syn.shift D) (Syn.shift x)

/-- 25. Composite linear sum metric `distanceBounded (qmul c (sum f N x)) (qadd (sum g N y) (sum h N z))`. -/
theorem test_dist_composite_linear {n : ℕ} {Γ : List (Fm PTm n)}
    (f g h : PTm 2) (c N A D x y z : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hTerm : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k s a d u v w : PTm m),
      Δ ⊢[PRAAx] distanceBounded (qmul s (inst2 f k u)) (qadd (inst2 g k v) (inst2 h k w)) a d) :
    Γ ⊢[PRAAx] distanceBounded (qmul c (sum f N x)) (qadd (sum g N y) (sum h N z)) (N * A) D := by
  ipra_qsum_dist
  exact hTerm (var 0) (Syn.shift c) (Syn.shift A) (Syn.shift D)
    (Syn.shift x) (Syn.shift y) (Syn.shift z)

end DistTests

/-! ## 7. `ipra_qsum_unfold` Tests -/

section UnfoldTests

/-- 26. Unfold zero/succ/row/column/rowFirst/columnFirst/multiplyBody/pairAddBody/negativeBody/recodeBody/RationalFiniteSum + `at h`. -/
theorem test_unfold_suite {n : ℕ} {Γ : List (Fm PTm n)}
    (M : PTm 3) (f g A : PTm 2) (c i N K x y z : PTm n)
    (hHyp : Γ ⊢[PRAAx] sum (multiplyBody f) N (pairT c x) ≐ z) :
    Γ ⊢[PRAAx]
      (sum f zero x ≐ qzero) ⋏
      ((row M i (succ N) x ≐ qadd (row M i N x) (inst3 M i N x)) ⋏
      ((columnFirst M N (succ K) x ≐ qadd (columnFirst M N K x) (column M K N x)) ⋏
      ((sum (pairAddBody f g) N (pairT x y) ≐ qadd (sum f N x) (sum g N y)) ⋏
      ((sum (negativeBody f) N x ≐ qnegative (sum f N x)) ⋏
      ((sum (recodeBody f) N x ≐ sum f N x) ⋏
      ((qadd qzero (sum f N x) ≐ sum f N x) ⋏
      ((RationalFiniteSum.sum A (succ N) x ≐
          RationalArithmetic.add (RationalFiniteSum.sum A N x) (RationalFiniteSum.term A N x)) ⋏
      (qmul c (sum f N x) ≐ z)))))))) := by
  ipra_qsum_unfold at hHyp
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ hHyp)))))))
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold
  · ipra_qsum_unfold

end UnfoldTests

end LeanProofs.IPRA.Analysis.QSumTactics.Tests
