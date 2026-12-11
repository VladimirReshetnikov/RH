import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootLowerModel

/-!
# The start of the vertical chain at a real foot with no upper bound on the real degree

## The situation

Notation of `FootJoinStart`, `FootJoinHalfStart`, `FootHeadStart`: the last window of the real
continuation is the quadrature of `Wf = footWeight g s₀ c T P`, `bf = footArgument g s₀ c T P`
over `N = footCount g s₀ c T P (x)` nodes in the degree `d = lastDegree T P x`; `realAg` is its
agreement with the model of the last real stage on the inner disk at the precision
`pr = lastPrecision T P x`; `footProduct … d' x` is the model in a degree `d'`; `Kp(x)` is the
degree of the vertical family; `W` caps the last real window at displacement one.

`FootHeadStart.foot_head_degree`, `vertical_start_head_core`, `vertical_start_head` and
`FootJoinHalfStart.vertical_start_half` carry the guard `guardW`,
`(d ∸ Kp(x))·W·2^(p+3) ≤ 2^(Kp(x)+1)`, which bounds the real degree `d` above. Here it is replaced
through `LandauCompanionTruncation.head_degree_down_geometric` and
`buffer_half_down_geometric`, and the hypothesis `closeQ` (the model in the two degrees) is
produced through `FootLowerModel`.

## Results (arbitrary terms, arbitrary context). All conclusions are verbatim those of the
theorems named.

With `closeQ` still a hypothesis:

* `foot_head_degree_geometric`: `FootHeadStart.foot_head_degree` with `guardW` replaced by
  `W·2^(p+3) ≤ 2^Kp(x)`;
* `vertical_start_head_core_geometric`: `FootHeadStart.vertical_start_head_core`, the same;
* `vertical_start_head_geometric`: `FootHeadStart.vertical_start_head`, the same;
* `vertical_start_half_geometric`: `FootJoinHalfStart.vertical_start_half` (the whole last window)
  with `guardW` replaced by `(1 + Aq)·2^(p+3) ≤ 2^Kp(x)`.

With `closeQ` produced:

* `guard_drop_one`: `(1 + A)·2^e ≤ 2^K` gives `A·2^e ≤ 2^K`;
* `foot_window_close`: **`closeQ` at every precision `e`** from `realAg`, the positivity of the
  last window, the cap `W`, `Kp(x) ≤ d`, `(1 + W)·2^e ≤ 2^Kp(x)` and `lowG`;
* `vertical_start_head_core_low`, `vertical_start_head_low`: **the starting agreement for a head
  of the last real window**, with `guardW` and `closeQ` replaced by the one guard
  `(1 + W)·2^(p+3) ≤ 2^Kp(x)` and by `lowG`;
* `vertical_start_half_low`: **the starting agreement for the whole last window**, with `guardW`
  and `closeQ` replaced by `(1 + Aq)·2^(p+3) ≤ 2^Kp(x)` and by `lowG`.

## The complete list of the hypotheses that mention the real degree or the real precision

`d = lastDegree T P x`, `pr = lastPrecision T P x`. For `vertical_start_head_low`:

* `realAg`: the conclusion of the real continuation, at the precision `pr` (a statement about the
  last window, not a bound);
* `hP`: `32·tt(x) ≤ P(x)` (LOWER bound on the real precision);
* `hd`: `2·tt(x) ≤ d + 1` (LOWER bound);
* `hprec`: `p + 3 ≤ pr` (LOWER bound);
* `hK`: `Kp(x) ≤ d` (LOWER bound);
* `cap`: `X_N^(d+1) ≤ W`, the value of the last window in the degree `d` at displacement one
  (`shiftedPrefix Wf bf N (d+1) x`) is at most `W`. It is not a bound on `d` in form: with
  nonnegative weights and arguments the left side increases with `d` and stays below the value of
  the whole exponential sum. Whether one `W` serves all real precisions is NOT settled here: the
  node count `N` and the programs `Wf`, `bf` depend on `P`, and `W` enters `pay` and the guard
  `(1 + W)·2^(p+3) ≤ 2^Kp(x)`;
* `lowG`: `truncatedTable (polarChart … d) d Kp(x) ≐ polarChart … Kp(x)` (an EQUATION);
* `hs`, `guards`, `posW`, `posB`: statements about the kernel grid `nodeJoinStage g s₀ c T P` and
  the last window; they contain `P` through the programs only, and neither `d` nor `pr`.

No hypothesis is an upper bound on `d`, `pr` or `P(x)`. The hypotheses `pay`, the guard
`(1 + W)·2^(p+3) ≤ 2^Kp(x)`, `foot`, `step`, `rate`, `lamFoot`, `wideF'`, `wideH'`, `wideF`,
`wideH`, `guard'`, `guard` do not contain `d` or `pr` (the last six are in the degree `Kp(x)`).

For the theorems with the suffix `_geometric` the list is the same with `lowG` replaced by
`closeQ` (an agreement of the models of the degrees `d` and `Kp(x)`, not a bound). For
`vertical_start_half_low` the list is `realAg`, `hprec` (`p + 2 ≤ pr`), `hK`, `capQ` (a cap `Aq`
of the model of the degree `d` on the inner disk; not a bound on `d` in form, uniformity in `P`
not settled here) and `lowG`.

## Not proved here (named hypotheses)

`lowG` (see `FootLowerJet`: the pole-sum chart of the lower degree is the low prefix of the one of
the higher degree; the only new hypothesis); `realAg`; `posW`, `posB`; `hs`, `guards` (or `hMN`,
`floor`); `hd`; the cap `W` (or `Aq`); `pay`, `hprec`, `hK`, the guard; `foot`, `step`, `rate`,
`lamFoot`, `|u(x)| ≤ 1/2`; the caps and guards of the turn of the truncated product.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerStart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open RationalArgmin (rationalLE)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (gridGuards)
open ChartRecentringGuard (constantCap)
open NodeJoinMass (nodeJoinStage)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTail (argumentFloor)
open AnchorGermTable (anchorGerm)
open AnchorGermTruncation (truncatedTable)
open ModelJoinProduct (productProgram)
open PoleSumChart (polarChart)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open AgreementEndpointCentre (lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow)
open VerticalTurnArguments (turnedArgument)
open VerticalAgreementModel (vertModel)
open FootJoinAgreement (inner_mono)
open FootJoinRestage (restage footWeight footArgument footCount)
open FootJoinStart (footProduct foot_agreement)
open FootJoinHalf (halfAgreement innerCap half_of_inner half_bridge cap_of_inner)
open FootJoinHalfStart (vertical_start_half_core)
open FootHeadTail (head_inner_cap)
open FootHeadWindow (head_count_le head_floor head_count_at)
open FootHeadStart (footHead)
open LandauCompanionTruncation (buffer_half_down_geometric head_degree_down_geometric)
open FootLowerModel (foot_model_half_close foot_model_half_close_of_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The head in the degree of the vertical family -/

/-- **`FootHeadStart.foot_head_degree` with no upper bound on the real degree**: the guard is
`W·2^(p+3) ≤ 2^Kp(x)`. -/
theorem foot_head_degree_geometric (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Mh Kp : PTm 1) (x W t p : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hMN : Γ ⊢[PRAAx] le (inst1 Mh x) (inst1 (footCount g s₀ c T P) x))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (floor : Γ ⊢[PRAAx] argumentFloor (footArgument g s₀ c T P) (inst1 Mh x)
      (monus (inst1 (footCount g s₀ c T P) x) (inst1 Mh x)) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ (lastDegree T P x)))
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) (lastPrecision T P x))
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardW : Γ ⊢[PRAAx] le (W*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (closeQ : Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ (succ (succ p)))) :
    Γ ⊢[PRAAx] halfAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (inst1 Kp x) (inst1 Mh x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ p) :=
  head_degree_down_geometric _ _ _ _ _ _ x _ _ W t p _ hMN posW posB floor hd cap pay hprec
    (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg)
    hK guardW closeQ

/-! ### The starting agreement, `closeQ` a hypothesis -/

/-- **`FootHeadStart.vertical_start_head_core` with no upper bound on the real degree**: the
guard is `W·2^(p+3) ≤ 2^Kp(x)`. -/
theorem vertical_start_head_core_geometric (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Mh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' W t : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    -- the head and the tail
    (hMN : Γ ⊢[PRAAx] le (inst1 Mh x) (inst1 (footCount g s₀ c T P) x))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (floor : Γ ⊢[PRAAx] argumentFloor (footArgument g s₀ c T P) (inst1 Mh x)
      (monus (inst1 (footCount g s₀ c T P) x) (inst1 Mh x)) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ (lastDegree T P x)))
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) (lastPrecision T P x))
    -- the change of degree
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardW : Γ ⊢[PRAAx] le (W*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (closeQ : Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ (succ (succ p))))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        Mh Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  vertical_start_half_core (footWeight g s₀ c T P) (footArgument g s₀ c T P) Mh K rb q0 r0 Ru Wu
    Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' hv
    (foot_head_degree_geometric g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh Mh
      Kp x W t p realAg hMN posW posB floor hd cap pay hprec hK guardW closeQ)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **`FootHeadStart.vertical_start_head` with no upper bound on the real degree**: the guard is
`W·2^(p+3) ≤ 2^Kp(x)`. -/
theorem vertical_start_head_geometric (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' W : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    -- the head and the tail
    (hP : Γ ⊢[PRAAx] le (num 32*scalarAt tt x) (scalarAt P x))
    (hs : Γ ⊢[PRAAx] sourceReady (nodeJoinStage g s₀ c T P) (pairT (scalarAt T x) x))
    (guards : Γ ⊢[PRAAx] gridGuards (nodeJoinStage g s₀ c T P) (num 32*scalarAt tt x)
      (scalarAt T x) x)
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (hd : Γ ⊢[PRAAx] le (two*scalarAt tt x) (succ (lastDegree T P x)))
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit (scalarAt tt x)))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) (lastPrecision T P x))
    -- the change of degree
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardW : Γ ⊢[PRAAx] le (W*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (closeQ : Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ (succ (succ p))))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footHead g s₀ c T P tt) Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  let G := nodeJoinStage g s₀ c T P
  vertical_start_head_core_geometric g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm
    Nh (footHead g s₀ c T P tt) μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W (scalarAt tt x) hv realAg
    (head_count_le G (constantCap c) T P tt x hP) posW posB
    (head_floor G T (num 32*scalarAt tt x) _ _ x hs guards (by rw [head_count_at]; exact le_refl _))
    hd cap pay hprec hK guardW closeQ foot step rate lamFoot hR wideF' wideH' wideF wideH guard'
    guard

/-- **`FootJoinHalfStart.vertical_start_half` (the whole last window) with no upper bound on the
real degree**: the guard is `(1 + Aq)·2^(p+3) ≤ 2^Kp(x)`. -/
theorem vertical_start_half_geometric (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' Aq : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hprec : Γ ⊢[PRAAx] le (succ (succ p)) (lastPrecision T P x))
    -- the change of degree: the window
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one)
    (guardW : Γ ⊢[PRAAx] le ((one+Aq)*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    -- the change of degree: the model
    (closeQ : Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ (succ (succ p))))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footCount g s₀ c T P) Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  let fa := foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg
  vertical_start_half_core (footWeight g s₀ c T P) (footArgument g s₀ c T P)
    (footCount g s₀ c T P) K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr Kp
    lam qd x p R Af Ah Af' Ah' hv
    (half_bridge _ _ _ _ (succ p)
      (buffer_half_down_geometric (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (lastDegree T P x) (inst1 Kp x) (inst1 (footCount g s₀ c T P) x) x (one+Aq)
        (succ (succ (succ p))) hK (cap_of_inner _ _ _ Aq fa capQ) guardW)
      (half_of_inner _ _ _ (inner_mono _ _ _ (succ (succ p)) hprec fa)) closeQ)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-! ### The model in the two degrees, produced -/

/-- `(1 + A)·2^e ≤ 2^K` gives `A·2^e ≤ 2^K`. -/
theorem guard_drop_one (A e K : PTm n) (h : Γ ⊢[PRAAx] le ((one+A)*unit e) (unit K)) :
    Γ ⊢[PRAAx] le (A*unit e) (unit K) :=
  le_trans (mul_le_mul_right (unit e) (le_congr (.eqRefl A) (add_comm A one) (le_add_right A one)))
    h

/-- **The hypothesis `closeQ` from the conclusion of the real continuation**: the last real window
agrees with the model of the degree `d = lastDegree T P x` on the inner disk and is capped there by
its value `≤ W` at displacement one, so the model of the degree `d` is within `2^-e` of its own low
prefix of the degree `Kp(x)`, which is the model of the degree `Kp(x)` (`lowG`). -/
theorem foot_window_close (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Kp : PTm 1) (x W e : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardQ : Γ ⊢[PRAAx] le ((one+W)*unit e) (unit (inst1 Kp x)))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x)
          (lastDegree T P x)) (lastDegree T P x) (inst1 Kp x) ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x)) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x) e :=
  foot_model_half_close K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P
    (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
      (inst1 (footCount g s₀ c T P) x) x)
    (lastDegree T P x) (inst1 Kp x) x W e (lastPrecision T P x) hK
    (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg)
    (head_inner_cap (footWeight g s₀ c T P) (footArgument g s₀ c T P)
      (inst1 (footCount g s₀ c T P) x) (inst1 (footCount g s₀ c T P) x) (lastDegree T P x) x W
      (le_refl _) posW posB cap)
    guardQ lowG

/-! ### The starting agreement, `closeQ` produced -/

/-- **The starting agreement of the vertical chain for a head of the last real window, every
hypothesis on the real degree a lower bound or an equation.** Against
`FootHeadStart.vertical_start_head_core`: `guardW` and `closeQ` are replaced by the guard
`(1 + W)·2^(p+3) ≤ 2^Kp(x)` and by `lowG`. -/
theorem vertical_start_head_core_low (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Mh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' W t : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    -- the head and the tail
    (hMN : Γ ⊢[PRAAx] le (inst1 Mh x) (inst1 (footCount g s₀ c T P) x))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (floor : Γ ⊢[PRAAx] argumentFloor (footArgument g s₀ c T P) (inst1 Mh x)
      (monus (inst1 (footCount g s₀ c T P) x) (inst1 Mh x)) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ (lastDegree T P x)))
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) (lastPrecision T P x))
    -- the change of degree
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardQ : Γ ⊢[PRAAx] le ((one+W)*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x)
          (lastDegree T P x)) (lastDegree T P x) (inst1 Kp x) ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        Mh Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  vertical_start_head_core_geometric g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm
    Nh Mh μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W t hv realAg hMN posW posB floor hd cap pay hprec
    hK (guard_drop_one W _ _ guardQ)
    (foot_window_close g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh Kp x W
      (succ (succ (succ p))) realAg posW posB cap hK guardQ lowG)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **The starting agreement of the vertical chain for the head `footHead g s₀ c T P tt` of the
last real window, every hypothesis on the real degree and precision a lower bound or an
equation.** Against `FootHeadStart.vertical_start_head`: `guardW` and `closeQ` are replaced by the
guard `(1 + W)·2^(p+3) ≤ 2^Kp(x)` and by `lowG`. -/
theorem vertical_start_head_low (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' W : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    -- the head and the tail
    (hP : Γ ⊢[PRAAx] le (num 32*scalarAt tt x) (scalarAt P x))
    (hs : Γ ⊢[PRAAx] sourceReady (nodeJoinStage g s₀ c T P) (pairT (scalarAt T x) x))
    (guards : Γ ⊢[PRAAx] gridGuards (nodeJoinStage g s₀ c T P) (num 32*scalarAt tt x)
      (scalarAt T x) x)
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (hd : Γ ⊢[PRAAx] le (two*scalarAt tt x) (succ (lastDegree T P x)))
    (cap : Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit (scalarAt tt x)))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) (lastPrecision T P x))
    -- the change of degree
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (guardQ : Γ ⊢[PRAAx] le ((one+W)*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x)
          (lastDegree T P x)) (lastDegree T P x) (inst1 Kp x) ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footHead g s₀ c T P tt) Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  vertical_start_head_geometric g s₀ c T P tt K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm
    Nh μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W hv realAg hP hs guards posW posB hd cap pay hprec
    hK (guard_drop_one W _ _ guardQ)
    (foot_window_close g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh Kp x W
      (succ (succ (succ p))) realAg posW posB cap hK guardQ lowG)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **The starting agreement of the vertical chain for the whole last real window, every
hypothesis on the real degree and precision a lower bound or an equation.** Against
`FootJoinHalfStart.vertical_start_half`: `guardW` and `closeQ` are replaced by the guard
`(1 + Aq)·2^(p+3) ≤ 2^Kp(x)` and by `lowG`. -/
theorem vertical_start_half_low (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' Aq : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hprec : Γ ⊢[PRAAx] le (succ (succ p)) (lastPrecision T P x))
    -- the change of degree
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one)
    (guardW : Γ ⊢[PRAAx] le ((one+Aq)*unit (succ (succ (succ p)))) (unit (inst1 Kp x)))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x)
          (lastDegree T P x)) (lastDegree T P x) (inst1 Kp x) ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
    -- the foot
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh Kp) zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
        (buffer (restage T wp) (restage T bp) (inst1 Kp x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footCount g s₀ c T P) Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  vertical_start_half_geometric g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh
    μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' Aq hv realAg hprec hK capQ guardW
    (foot_model_half_close_of_cap K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P
      (lastDegree T P x) (inst1 Kp x) x Aq (succ (succ (succ p))) hK capQ
      (guard_drop_one Aq _ _ guardW) lowG)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

#print axioms foot_head_degree_geometric
#print axioms vertical_start_head_core_geometric
#print axioms vertical_start_head_geometric
#print axioms vertical_start_half_geometric
#print axioms foot_window_close
#print axioms vertical_start_head_core_low
#print axioms vertical_start_head_low
#print axioms vertical_start_half_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerStart
