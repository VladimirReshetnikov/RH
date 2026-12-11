import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalfStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCap

/-!
# The starting agreement of the vertical chain for the HEAD of the last real window

## The situation

Notation of `FootJoinStart`, `FootJoinHalfStart`: the last window of the real continuation is the
quadrature of `Wf = footWeight g s₀ c T P`, `bf = footArgument g s₀ c T P` over
`N = footCount g s₀ c T P (x)` nodes in the degree `d = lastDegree T P x`; the real continuation
concludes `realAg`, the agreement of that window with the model of the last stage on the inner disk
at the precision `pr = lastPrecision T P x`; `footProduct … d' x` is the model in a degree `d'`.

`FootJoinHalfStart.vertical_start_half` starts the vertical chain from the WHOLE last window, so
the vertical family must bound the turned arguments `|u(x)·b_i|` of all `N` nodes; the largest
argument of the last window grows with the real precision `P(x)`. Here the vertical family is the
HEAD: the first `M = Mh(x)` nodes, with `M ≤ N` and every node from `M` on of argument at least
`32·t`. The tail is paid on the half of the inner disk by `FinitePolePilotTail.tail_distance`
(through `FootHeadTail.head_half_agreement`).

* `footHead g s₀ c T P tt`: the head count `FootHeadWindow.headCount` of the kernel grid of the
  continuation, `x ↦ windowAt (nodeJoinStage g s₀ c T P) (32·tt(x)) x`, for a program `tt` of the
  datum (the tail exponent `t = tt(x)`).

## Results (arbitrary terms, arbitrary context)

* `foot_cap_of_window`: the cap of the last window at displacement one in the form read by the tail
  estimate, from `|lastWindow(1)| ≤ W` and the positivity of the last window;
* `foot_head_half_agreement`: **`halfAgreement (buffer Wf bf d M x) (footProduct … d x) e`** from
  `realAg`, `M ≤ N`, the positivity of the last window, the floor `32·t` of the nodes `M ≤ i < N`,
  `2·t ≤ d+1`, the cap `W`, `2·W·2^(e+1) ≤ 2^t` and `e + 1 ≤ pr`;
* `foot_head_degree`: **the hypothesis `realK` of `vertical_start_half_core` for the head**:
  `halfAgreement (buffer Wf bf Kp(x) M x) (footProduct … Kp(x) x) (p+1)`, with in addition
  `Kp(x) ≤ d`, `(d ∸ Kp(x))·W·2^(p+3) ≤ 2^(Kp(x)+1)`, `closeQ` (the model in the two degrees on the
  half of the inner disk at `p+3`), `2·W·2^(p+3) ≤ 2^t` and `p + 3 ≤ pr`;
* `vertical_start_head_core`: **the starting agreement of the vertical chain for
  `vertWindow Wf (turnedArgument u bf) Mh Kp`**, any head count program `Mh` with the two
  hypotheses `M ≤ N` and `argumentFloor`;
* `vertical_start_head`: **the same for `Mh = footHead g s₀ c T P tt`**, with `M ≤ N` from
  `32·tt(x) ≤ P(x)` and the floor from `sourceReady` and `gridGuards` of the kernel grid at the
  stage datum `(T(x), x)` for the floor `32·tt(x)`.

The precision: the start at `p` needs `p + 3 ≤ pr` (one bit more than `vertical_start_half`: the
tail) and `t ≥ p + 3 + binaryLength(2·W)` (`FootHeadTail.tail_pay`).

Not proved here (named hypotheses): `realAg`; `posW`, `posB` (nonnegative real weights and
arguments of the last real window); `hs`, `guards` (or `hMN`, `floor` in the generic statements);
`hd`; the cap `W` of the last real window at displacement one; `pay`, `hprec`, `hK`, `guardW`;
`closeQ`; `foot`, `step`, `rate`, `lamFoot`, `|u(x)| ≤ 1/2`; the caps and guards of the turn of the
truncated product. `guardW` bounds `d = lastDegree T P x` ABOVE (see `FootHeadTail`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadStart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms positive_sum)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalTranslation (evaluate_congr)
open RationalArgmin (rationalLE)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowAt gridGuards)
open ChartRecentringGuard (constantCap)
open NodeJoinMass (nodeJoinStage)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement real_of_bounded)
open FinitePolePilotTail (argumentFloor)
open WideTransformCap (value_one)
open AnchorGermTable (anchorGerm)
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
open FootJoinRestage (restage footWeight footArgument footCount foot_window)
open FootJoinStart (footProduct foot_agreement)
open FootJoinHalf (halfAgreement)
open FootJoinHalfStart (vertical_start_half_core)
open FootHeadTail (shifted_positive_terms head_half_agreement head_degree_down)
open FootHeadWindow (headCount head_count_at head_count_le head_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The node count of the head of the last real window for the tail exponent `tt(x)`. -/
abbrev footHead (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1) : PTm 1 :=
  headCount (nodeJoinStage g s₀ c T P) tt

/-! ### The cap at displacement one -/

/-- The cap of the last real window at displacement one, in the form read by the tail estimate,
from a bound of the value of the last window at `ζ = 1`. -/
theorem foot_cap_of_window (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x W : PTm n)
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (h : Γ ⊢[PRAAx] bounded (evaluate (lastWindow g s₀ c T P x) qone) W one) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (shiftedPrefix (footWeight g s₀ c T P) (footArgument g s₀ c T P)
        (inst1 (footCount g s₀ c T P) x) (succ (lastDegree T P x)) x))
      (fstT (radiusPoint W one)) :=
  real_of_bounded _ W (sum_canonical _ _ _)
    (positive_sum _ _ _ (shifted_positive_terms _ _ _ (succ (lastDegree T P x)) x posW posB))
    (bound_congr
      ((evaluate_congr (foot_window g s₀ c T P x).eqSymm (.eqRefl qone)).eqTrans
        (value_one (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (footCount g s₀ c T P) x) x))
      (.eqRefl _) (.eqRefl _) h)

/-! ### The head against the model of the last real stage -/

/-- **The head of the last real window agrees with the model of the last real stage on the half of
the inner disk**, in the degree of the last real stage, at every precision `e` with `e + 1 ≤ pr`
and `2·W·2^(e+1) ≤ 2^t`. -/
theorem foot_head_half_agreement (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Mh : PTm 1) (x W t e : PTm n)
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
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ e)) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ e) (lastPrecision T P x)) :
    Γ ⊢[PRAAx] halfAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x) (inst1 Mh x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      e :=
  head_half_agreement _ _ _ _ _ _ _ W t e _ hMN posW posB floor hd cap pay hprec
    (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg)

/-- **The head in the degree `Kp(x)` of the vertical family against the model in that degree**, on
the half of the inner disk at the precision `p + 1`: the hypothesis `realK` of
`FootJoinHalfStart.vertical_start_half_core` with the node count of the head. -/
theorem foot_head_degree (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
    (guardW : Γ ⊢[PRAAx] le
      (monus (lastDegree T P x) (inst1 Kp x)*W*unit (succ (succ (succ p))))
      (one*unit (succ (inst1 Kp x))))
    (closeQ : Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ (succ (succ p)))) :
    Γ ⊢[PRAAx] halfAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (inst1 Kp x) (inst1 Mh x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ p) :=
  head_degree_down _ _ _ _ _ _ x _ _ W t p _ hMN posW posB floor hd cap pay hprec
    (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg)
    hK guardW closeQ

/-! ### The starting agreement -/

/-- **The starting agreement of the vertical chain for a head of the last real window**, any head
count program `Mh` with `Mh(x) ≤ N` and the floor `32·t` of the arguments of the nodes from `Mh(x)`
on. -/
theorem vertical_start_head_core (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
    (guardW : Γ ⊢[PRAAx] le
      (monus (lastDegree T P x) (inst1 Kp x)*W*unit (succ (succ (succ p))))
      (one*unit (succ (inst1 Kp x))))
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
  vertical_start_half_core (footWeight g s₀ c T P) (footArgument g s₀ c T P) Mh
    K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr Kp lam
    qd x p R Af Ah Af' Ah' hv
    (foot_head_degree g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh Mh Kp x W t p
      realAg hMN posW posB floor hd cap pay hprec hK guardW closeQ)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **The starting agreement of the vertical chain for the head `footHead g s₀ c T P tt` of the last
real window**: the nodes below the argument floor `32·tt(x)`. The head is inside the last window if
`32·tt(x) ≤ P(x)`; the floor of the tail is `ActualScheduleWindow.far_node_window` for the kernel
grid of the continuation at the stage datum `(T(x), x)`. -/
theorem vertical_start_head (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1)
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
    (guardW : Γ ⊢[PRAAx] le
      (monus (lastDegree T P x) (inst1 Kp x)*W*unit (succ (succ (succ p))))
      (one*unit (succ (inst1 Kp x))))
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
  let cover : Γ ⊢[PRAAx] le (windowAt G (num 32*scalarAt tt x) x) (inst1 (headCount G tt) x) := by
    rw [head_count_at]; exact le_refl _
  vertical_start_head_core g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh
    (footHead g s₀ c T P tt) μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W (scalarAt tt x) hv realAg
    (head_count_le G (constantCap c) T P tt x hP) posW posB
    (head_floor G T (num 32*scalarAt tt x) _ _ x hs guards cover)
    hd cap pay hprec hK guardW closeQ foot step rate lamFoot hR wideF' wideH' wideF wideH guard'
    guard

#print axioms foot_cap_of_window
#print axioms foot_head_half_agreement
#print axioms foot_head_degree
#print axioms vertical_start_head_core
#print axioms vertical_start_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadStart
