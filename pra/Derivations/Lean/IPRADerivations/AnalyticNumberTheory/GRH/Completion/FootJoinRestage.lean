import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBufferEquality

/-!
# The last stage of the real continuation read at the datum `x`: restaged programs

## The situation

The last window of the node-source continuation (`AgreementEndpointCentre.lastWindow g s₀ c T P x`)
and the two halves of the head (`HeadGermStage.headHalf`) are quadratures whose weight and argument
programs are read at the stage datum `(T(x), x)`, with the node count and the degree read at
`(T(x), P(x), x)`. The window of a vertical path (`VerticalWindowFamily.vertWindow W a Nw Kp`) reads
its starting weights, its arguments, its node count and its degree at the datum `x`.

## Notation

* `restage T w`: the program `(i, x) ↦ w(i, (T(x), x))` of `(node, datum)`; `restage_at` is the
  readback (an equality of terms);
* `atLast T P f`: the program `x ↦ f(T(x), P(x), x)` of the datum, for `f` a program of
  `(stage, demand, datum)`; `at_last` is the readback (an equality of terms);
* `footWeight g s₀ c T P`, `footArgument g s₀ c T P`, `footCount g s₀ c T P`, `footDegree T P`: the
  weight, argument, node count and degree of the last window as programs of the datum `x`.

## Results (arbitrary programs and terms, arbitrary context)

* `restaged_buffer`: **`buffer (restage T w) (restage T a) d N x ≐ buffer w a d N (T(x), x)`**, an
  equation between the coefficient lists
  (`PrimeRemainderLaplaceCoefficientBufferEquality.buffer_equal`), for every degree `d` and node
  count `N`;
* `foot_window`: **`buffer (footWeight …) (footArgument …) (lastDegree T P x) (footCount …)(x) x ≐
  lastWindow g s₀ c T P x`**; `foot_degree_at`: `(footDegree T P)(x)` is `lastDegree T P x` (an
  equality of terms);
* `foot_half`: a half of the head at the last stage is the quadrature of the restaged programs at
  the datum `x`;
* `foot_model`: **the headed model of the last stage is the truncated product of the headed table
  of `G(T(x),P(x),x)`, the two restaged halves and `H(T(x),P(x),x)`**, in the degree
  `lastDegree T P x`: an equation between the coefficient lists;
* `restage_positive`, `restage_bounded`: positivity and bounds of a program on the node range at
  `(T(x), x)` are those of the restaged program at `x`.

Not proved here: nothing is assumed. The degree is the one of the last stage of the real
continuation; nothing here changes a degree.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinRestage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms positive_term positive_congr)
open GaussianRationalFiniteSum (termsEqual subst_termsEqual)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderLaplaceCoefficientBufferEquality (buffer_equal)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ChartRecentringGuard (constantCap)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram product_program_at subst_truncatedProduct)
open AgreementEndpointCentre (lastWindow)
open HeadGermFactor (headedTable subst_headedTable)
open HeadGermStage (headHalf head_half_at headedFactor headed_factor_at)
open HeadGermCentre (lastDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- A program of `(node, datum)` read at the stage datum `(T(x), x)`. -/
def restage (T : PTm 1) (w : PTm 2) : PTm 2 :=
  inst2 w (var 0) (pairT (scalarAt T (var 1)) (var 1))

theorem restage_at (T : PTm 1) (w : PTm 2) (i x : PTm n) :
    inst2 (restage T w) i x = inst2 w i (pairT (scalarAt T x) x) := by
  change Syn.subst ![i, x] (restage T w) = _
  simp only [restage, subst_inst2, subst_pairT, subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- A program of `(stage, demand, datum)` read at `(T(x), P(x), x)`. -/
def atLast (T P : PTm 1) (f : PTm 3) : PTm 1 :=
  inst3 f (scalarAt T (var 0)) (scalarAt P (var 0)) (var 0)

theorem at_last (T P : PTm 1) (f : PTm 3) (x : PTm n) :
    inst1 (atLast T P f) x = inst3 f (scalarAt T x) (scalarAt P x) x := by
  change Syn.subst ![x] (atLast T P f) = _
  simp only [atLast, subst_inst3, subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero]

/-! ### A restaged quadrature -/

theorem restage_terms (T : PTm 1) (w : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] termsEqual (restage T w) w N x (pairT (scalarAt T x) x) := by
  unfold termsEqual
  ipra_enter [_hi] using [subst_pairT, subst_scalarAt]
  rw [restage_at]; exact .eqRefl _

/-- **The quadrature of the restaged programs at the datum `x` is the quadrature at the stage datum
`(T(x), x)`**: the same coefficient list. -/
theorem restaged_buffer (T : PTm 1) (w a : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] buffer (restage T w) (restage T a) d N x ≐ buffer w a d N (pairT (scalarAt T x) x) :=
  buffer_equal (restage T w) (restage T a) w a d N x (pairT (scalarAt T x) x)
    (restage_terms T w N x) (restage_terms T a N x)

/-- Nonnegative real values on the node range at `(T(x), x)` are nonnegative real values of the
restaged program at `x`. -/
theorem restage_positive (T : PTm 1) (w : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] positiveTerms w N (pairT (scalarAt T x) x)) :
    Γ ⊢[PRAAx] positiveTerms (restage T w) N x := by
  unfold positiveTerms
  ipra_enter [hi] with [h] using [subst_positiveTerms, subst_pairT, subst_scalarAt]
  rw [restage_at]; exact positive_term w _ _ (var 0) h hi

/-- A bound on the node range at `(T(x), x)` is a bound of the restaged program at `x`. -/
theorem restage_bounded (T : PTm 1) (w : PTm 2) (N x A B : PTm n)
    (h : Γ ⊢[PRAAx] summandsBounded w N (pairT (scalarAt T x) x) A B) :
    Γ ⊢[PRAAx] summandsBounded (restage T w) N x A B := by
  unfold summandsBounded
  ipra_enter [hi] with [h] using [subst_summandsBounded, subst_pairT, subst_scalarAt]
  rw [restage_at]; exact summand_bound_at w _ _ _ _ (var 0) h hi

/-! ### The last window -/

/-- The weights of the last window as a program of `(node, datum)`. -/
abbrev footWeight (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  restage T (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P)

/-- The arguments of the last window as a program of `(node, datum)`. -/
abbrev footArgument (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  restage T (nodeJoinArgument g s₀ c T P)

/-- The node count of the last window as a program of the datum. -/
abbrev footCount (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 :=
  atLast T P (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c))

/-- The degree of the last stage as a program of the datum. -/
abbrev footDegree (T P : PTm 1) : PTm 1 := atLast T P degreeProgram

theorem foot_degree_at (T P : PTm 1) (x : PTm n) :
    inst1 (footDegree T P) x = lastDegree T P x := at_last T P degreeProgram x

/-- **The last window of the real continuation is the quadrature of the restaged programs at the
datum `x`**, in every degree `d` (for `d = lastDegree T P x` the right side is
`lastWindow g s₀ c T P x`). -/
theorem foot_window_degree (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (d x : PTm n) :
    Γ ⊢[PRAAx] buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) d
        (inst1 (footCount g s₀ c T P) x) x ≐
      buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P) d
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x)
          (scalarAt P x) x)
        (pairT (scalarAt T x) x) := by
  rw [at_last]; exact restaged_buffer T _ _ _ _ x

theorem foot_window (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 (footCount g s₀ c T P) x) x ≐ lastWindow g s₀ c T P x :=
  foot_window_degree g s₀ c T P (lastDegree T P x) x

/-! ### The head and the model of the last stage -/

/-- **A half of the head at the last stage is the quadrature of the restaged programs at the datum
`x`.** -/
theorem foot_half (T P : PTm 1) (w a : PTm 2) (Nh : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] inst3 (headHalf w a Nh) (scalarAt T x) (scalarAt P x) x ≐
      buffer (restage T w) (restage T a) (lastDegree T P x) (inst1 Nh x) x := by
  rw [head_half_at]; exact (restaged_buffer T w a _ _ x).eqSymm

/-- **The headed model of the last stage with the head read at the datum `x`.** -/
theorem foot_model (T P : PTm 1) (G : PTm 3) (wp bp wm bm : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x : PTm n) :
    Γ ⊢[PRAAx]
      inst3 (productProgram (headedFactor G (headHalf wp bp Nh) (headHalf wm bm Nh)) H)
        (scalarAt T x) (scalarAt P x) x ≐
      truncatedProduct
        (headedTable (inst3 G (scalarAt T x) (scalarAt P x) x)
          (buffer (restage T wp) (restage T bp) (lastDegree T P x) (inst1 Nh x) x)
          (buffer (restage T wm) (restage T bm) (lastDegree T P x) (inst1 Nh x) x)
          (lastDegree T P x))
        (inst3 H (scalarAt T x) (scalarAt P x) x) (lastDegree T P x) (lastDegree T P x)
        (lastDegree T P x) := by
  rw [product_program_at, headed_factor_at]
  ipra_congr (truncatedProduct (headedTable (var 0) (var 1) (var 2) (var 3)) (var 4) (var 3) (var 3)
      (var 3) : PTm 5)
    with [.eqRefl (inst3 G (scalarAt T x) (scalarAt P x) x), foot_half T P wp bp Nh x,
      foot_half T P wm bm Nh x, .eqRefl (lastDegree T P x),
      .eqRefl (inst3 H (scalarAt T x) (scalarAt P x) x)]
    using [subst_truncatedProduct, subst_headedTable]

#print axioms restaged_buffer
#print axioms restage_positive
#print axioms restage_bounded
#print axioms foot_window
#print axioms foot_half
#print axioms foot_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinRestage
