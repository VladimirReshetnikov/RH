import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TailBlocksDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceIteration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotIteration

/-!
# The off-axis test from one long window, and why the long window already suffices

Notation of `OffAxisTest`, `TailBlocksSplit`, `TailBlocksDecay`. `X^c_N` is the rotated window
over the first `N` nodes at displacement one (order `J`), `Q` the germ of the continued transform
`Ψ` about an off-axis centre and `z` a point of its chart. `germTest … N J x Q z B` asks
`|Q(z)| ≥ 2(B+1)+3` and `|X^c_N - Q(z)| ≤ 1`.

## The window side needs no vertical chain

With the phases `c_i = y_i^{-iτ}` sampled to norm at most one, `X^c_N = Σ c_i w_i E_J(a_i)` is the
window at `σ + iτ` evaluated with the real-axis truncated exponential (`OffAxisTest.phase_sum_eq`):
no Taylor expansion in the imaginary direction occurs, and positivity controls it exactly,
`|X^c_N| ≤ X_N` (`TailBlocksSplit.rotated_dominated`). The "window overlaps between heights" of the
chain route (`WideTransformTest`) are therefore not needed for the window side.

## Results

* `germ_test_of_long_window`: `germTest` for the SHORT window `N` from (i) `|Q(z)| ≥ 2(B+1)+3`,
  (ii) the agreement of `Q(z)` with the rotated LONG window, `|X^c_{N+K} - Q(z)| ≤ E/D`, and
  (iii) a bound `R/D` of the real block `X_{N+K} - X_N`, with `R + E ≤ D`.
* `germ_test_of_table`: the same with (iii) discharged (`TailBlocksDecay.block_decay_of_rows`) from
  the moment table of the long window, an argument floor `2t` on the nodes `N ≤ i < N+K` and
  `2t ≤ d+1`: then `R = 4(B+1)`, `D = 2^t`, and the payment is `4(B+1) + E ≤ 2^t`.
* `tail_contradiction`: every formula follows from the data of `germ_test_of_table`.
* `table_test_contradiction`: every formula follows from `germTest` for ANY window that carries a
  moment table (at `P ≥ 5(d+1)`, against a germ with the cap `B` on the disk of radius four),
  positivity and phase bounds; in particular for the long window `N+K` itself, WITHOUT the block
  estimate.

## Verdict

`table_test_contradiction` shows that the agreement clause (ii) with the long window, together
with (i), is already refuted by positivity of that window (`|X^c_{N+K}| ≤ X_{N+K} ≤ 2(B+1)`): the
block-tail transfer from `N+K` to `N` adds nothing for the contradiction. So the finite form
"`Ψ` is within `ε` of ONE long window at the test point" is not weaker than `germTest`: it is
`germTest` for that window. The identity `Ψ(σ+iτ) = lim_{K} X^c_{N+K}` off the real axis is the
analytic-continuation input of the L-function side and is not reducible to real-axis data plus
positivity: the real-axis data (tables, caps, block tails) only ever bound the window side, and
the bound they give (`2(B+1)`) is exactly what the large value (i) contradicts.

Not proved here, and open: (i) `big`; (ii) `long`, the agreement of the continued germ `Q` with a
rotated window at the test point (the L-function input); the phases and their bounds; and, for the
block route, the argument floor `argumentFloor argument N K x (2t)` on the far nodes, `2t ≤ d+1`,
the moment table of the long window, the germ data, and the payment `4(B+1) + E ≤ 2^t`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotIteration (rows_window_congr)
open FinitePolePilotTail (argumentFloor positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows disk_of_coefficients)
open ActualLaplaceIteration (five_payment)
open OffAxisTest (phasedWeight germTest testLevel germ_test_contradiction)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open RationalArgmin (rationalLE)
open TailBlocksSplit (short_long_distance)
open TailBlocksDecay (block_decay_of_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The phase bounds of a window give those of every shorter window. -/
theorem phase_bounds_mono (phase : PTm 2) (M L x : PTm n) (h : Γ ⊢[PRAAx] phaseBounds phase (M+L) x) :
    Γ ⊢[PRAAx] phaseBounds phase M x := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M+Syn.shift L) :=
    lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M)) (le_add_right (Syn.shift M) (Syn.shift L))
  exact h.allOpen.wk.impE (by simpa only [Δ,Syn.shift,PTm.subst_add] using hi)

/-- **The off-axis test of the short window from the long window.** -/
theorem germ_test_of_long_window (phase weight argument : PTm 2) (N K J x Q z B R E D : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (N+K) x) (hD : Γ ⊢[PRAAx] le one D)
    (tail : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix (offB weight) (offB argument) K J (pairT N x)))
      (fstT (radiusPoint R D)))
    (long : Γ ⊢[PRAAx] distanceBounded (shiftedPrefix (phasedWeight phase weight) argument (N+K) J x)
      (evaluate Q z) E D)
    (pay : Γ ⊢[PRAAx] le (R+E) D)
    (big : Γ ⊢[PRAAx] lower (evaluate Q z) (testLevel B) one) :
    Γ ⊢[PRAAx] germTest phase weight argument N J x Q z B := by
  have near := distance_triangle_same _ _ _ R E D hD
    (short_long_distance phase weight argument N K J x R D hw ha hc hD tail) long
  refine .andI big ?_
  exact distance_radius_mono _ _ (R+E) D one one hD (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul D).eqSymm pay) near

/-- **The off-axis test of the short window from the table of the long window.** The block of the
nodes `N ≤ i < N+K` is paid by the argument floor `2t` and the displacement-two cap of the long
window; the agreement of `Q(z)` with the rotated long window is within `E/2^t`, and
`4(B+1) + E ≤ 2^t`. -/
theorem germ_test_of_table (phase weight argument : PTm 2) (N K d x C B P t Q z E : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument (N+K) d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (N+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument N K x (two*t)) (hJ : Γ ⊢[PRAAx] le (two*t) (succ d))
    (long : Γ ⊢[PRAAx] distanceBounded (shiftedPrefix (phasedWeight phase weight) argument (N+K) (succ d) x)
      (evaluate Q z) E (unit t))
    (pay : Γ ⊢[PRAAx] le (two*(two*(B+one))+E) (unit t))
    (big : Γ ⊢[PRAAx] lower (evaluate Q z) (testLevel B) one) :
    Γ ⊢[PRAAx] germTest phase weight argument N (succ d) x Q z B :=
  germ_test_of_long_window phase weight argument N K (succ d) x Q z B (two*(two*(B+one))) E (unit t)
    hw ha hc (unit_positive t)
    (block_decay_of_rows weight argument N K d x C B P t hw ha hC hcan germ rows hP floor hJ) long pay big

/-- **The finite pole contradiction through the block tail.** -/
theorem tail_contradiction (phase weight argument : PTm 2) (N K d x C B P t Q z E : PTm n) (φ : Fm PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument (N+K) d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (N+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument N K x (two*t)) (hJ : Γ ⊢[PRAAx] le (two*t) (succ d))
    (long : Γ ⊢[PRAAx] distanceBounded (shiftedPrefix (phasedWeight phase weight) argument (N+K) (succ d) x)
      (evaluate Q z) E (unit t))
    (pay : Γ ⊢[PRAAx] le (two*(two*(B+one))+E) (unit t))
    (big : Γ ⊢[PRAAx] lower (evaluate Q z) (testLevel B) one) :
    Γ ⊢[PRAAx] φ := by
  have test := germ_test_of_table phase weight argument N K d x C B P t Q z E hw ha hC hcan germ rows hP hc
    floor hJ long pay big
  have five := five_payment (succ d) P hP
  have initial := disk_of_coefficients weight argument (N+K) d x C P hC five.andE₁ rows
  exact germ_test_contradiction phase weight argument N K d x C B (monus P (succ d)) Q z φ hw ha hC hcan germ
    initial five.andE₂ (phase_bounds_mono phase N K x hc) test

/-- **The test on any window with a table is already contradictory.** `germTest` for the window
`N` itself (with its moment table at `P ≥ 5(d+1)`, positivity and phase bounds) derives every
formula; no block estimate is involved. Applied to the long window `N+K`, this shows that the
agreement of `Ψ` with one long window at the test point is not a weaker input than `germTest`. -/
theorem table_test_contradiction (phase weight argument : PTm 2) (N d x C B P Q z : PTm n) (φ : Fm PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase N x)
    (test : Γ ⊢[PRAAx] germTest phase weight argument N (succ d) x Q z B) :
    Γ ⊢[PRAAx] φ := by
  have five := five_payment (succ d) P hP
  have covered : Γ ⊢[PRAAx] le (N+zero) N := le_congr (add_zero _).eqSymm (.eqRefl _) (le_refl _)
  have initial := disk_of_coefficients weight argument (N+zero) d x C P hC five.andE₁
    (rows_window_congr weight argument d x C P (add_zero N).eqSymm rows)
  exact germ_test_contradiction phase weight argument N zero d x C B (monus P (succ d)) Q z φ
    (positive_terms_mono weight (N+zero) N x covered hw) (positive_terms_mono argument (N+zero) N x covered ha)
    hC hcan germ initial five.andE₂ hc test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksTest
