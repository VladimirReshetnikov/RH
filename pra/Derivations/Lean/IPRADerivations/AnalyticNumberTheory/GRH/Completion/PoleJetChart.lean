import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleJetSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootLowerPolar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootLowerStart

/-!
# The chart of the pole sum of a lower degree IS the low prefix of the chart of a higher degree

## The statement

Notation of `PoleSumChart`: `polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` is the chart of the degree
`d` of the model with its poles displayed, about the centre `c` with the step `μ`.
`truncatedTable P D K` keeps the coefficients of the degrees `0, …, K` of a table of the degree `D`
(`AnchorGermTruncation`). For `Kd ≤ d`, with no other hypothesis,

  `truncatedTable (polarChart … c μ d) d Kd ≐ polarChart … c μ Kd`       (`polar_chart_low`).

This is the hypothesis `lowG` of `FootLowerJet.foot_product_low`, `FootLowerModel` and
`FootLowerStart`. It is `FootLowerPolar.polar_chart_low` with its four jets supplied:
`PoleJetSum.pole_sum_germ_jet` (the germs of the two weighted pole sums) and
`PoleJetGerm.pole_germ_jet` (the pole germs at `rb` and at `r0`).

## Results (arbitrary terms, arbitrary context)

* `polar_germ_jet`, `polar_chart_jet`, **`polar_chart_low`**: the germs and the charts of the pole
  sum of the degrees `d` and `Kd ≤ d` at the same centre (and step) have the same jet of the order
  `Kd`, and the chart of the degree `Kd` is the truncation of the chart of the degree `d`;
* `foot_product_low_jet`: **`truncatedTable (footProduct … d x) d Kd ≐ footProduct … Kd x` for
  `Kd ≤ d`**, no other hypothesis (`FootLowerJet.foot_product_low`);
* `foot_model_half_close_jet`, `foot_model_half_close_of_cap_jet`:
  `FootLowerModel.foot_model_half_close`, `foot_model_half_close_of_cap` without `lowG`;
* `foot_window_close_jet`, `vertical_start_head_core_low_jet`, `vertical_start_head_low_jet`,
  `vertical_start_half_low_jet`: `FootLowerStart.foot_window_close`,
  `vertical_start_head_core_low`, `vertical_start_head_low`, `vertical_start_half_low` without
  `lowG`.

The conclusions are verbatim those of the theorems named; the hypotheses are theirs with `lowG`
removed and nothing added.

## Not proved here (named hypotheses of the consumers, unchanged)

`realAg`; `posW`, `posB`; `hs`, `guards` (or `hMN`, `floor`); `hd`; the cap `W` (or `Aq`, or the
chart `F` with its agreement and cap); `pay`, `hprec`, `hK`, the guards; `foot`, `step`, `rate`,
`lamFoot`, `|u(x)| ≤ 1/2`; the caps and guards of the turn of the truncated product.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialLowJetProduct (jetEqual)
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
open NodeJoinMass (nodeJoinStage)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTail (argumentFloor)
open AnchorGermTable (anchorGerm)
open AnchorGermTruncation (truncatedTable)
open ModelJoinProduct (productProgram)
open PoleSumChart (polarGerm polarChart)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open AgreementEndpointCentre (lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow)
open VerticalTurnArguments (turnedArgument)
open VerticalAgreementModel (vertModel)
open FootJoinRestage (restage footWeight footArgument footCount)
open FootJoinStart (footProduct)
open FootJoinHalf (halfAgreement innerCap)
open FootHeadStart (footHead)
open PoleJetGerm (pole_germ_jet)
open PoleJetSum (pole_sum_germ_jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart of the pole sum -/

/-- The germs of the pole-sum model of the degrees `d` and `Kd ≤ d` at the same centre have the
same jet of the order `Kd`. -/
theorem polar_germ_jet (K rb q0 r0 Ru Wu Rt Wt c d Kd : PTm n) (hK : Γ ⊢[PRAAx] le Kd d) :
    Γ ⊢[PRAAx] jetEqual (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) d
      (polarGerm K rb q0 r0 Ru Wu Rt Wt c Kd) Kd Kd :=
  FootLowerPolar.polar_germ_jet K rb q0 r0 Ru Wu Rt Wt c d Kd hK
    (pole_sum_germ_jet Rt Wt (length Rt) c d Kd hK)
    (pole_sum_germ_jet Ru Wu (length Ru) c d Kd hK)
    (pole_germ_jet rb c d Kd hK) (pole_germ_jet r0 c d Kd hK)

/-- **The chart of the pole sum of the degree `Kd ≤ d` is the low prefix of the chart of the
degree `d`**, at the same centre `c` and step `μ`, as coefficient lists: the hypothesis `lowG` of
`FootLowerJet.foot_product_low`, with no hypothesis besides `Kd ≤ d`. -/
theorem polar_chart_low (K rb q0 r0 Ru Wu Rt Wt c μ d Kd : PTm n) (hK : Γ ⊢[PRAAx] le Kd d) :
    Γ ⊢[PRAAx] truncatedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) d Kd ≐
      polarChart K rb q0 r0 Ru Wu Rt Wt c μ Kd :=
  FootLowerPolar.polar_chart_low K rb q0 r0 Ru Wu Rt Wt c μ d Kd hK
    (pole_sum_germ_jet Rt Wt (length Rt) c d Kd hK)
    (pole_sum_germ_jet Ru Wu (length Ru) c d Kd hK)
    (pole_germ_jet rb c d Kd hK) (pole_germ_jet r0 c d Kd hK)

/-- The charts of the pole sum of the degrees `d` and `Kd ≤ d` have the same jet of the order
`Kd`. -/
theorem polar_chart_jet (K rb q0 r0 Ru Wu Rt Wt c μ d Kd : PTm n) (hK : Γ ⊢[PRAAx] le Kd d) :
    Γ ⊢[PRAAx] jetEqual (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) d
      (polarChart K rb q0 r0 Ru Wu Rt Wt c μ Kd) Kd Kd :=
  FootLowerJet.jet_of_low _ d _ Kd hK (polar_chart_low K rb q0 r0 Ru Wu Rt Wt c μ d Kd hK)

/-! ### The model at the foot -/

/-- **The model at the foot of the degree `Kd ≤ d` is the low prefix of the model of the degree
`d`**, as coefficient lists. -/
theorem foot_product_low_jet (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1) (d Kd x : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d) :
    Γ ⊢[PRAAx] truncatedTable
        (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) d Kd ≐
      footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x :=
  FootLowerJet.foot_product_low K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d Kd x
    hK (polar_chart_low _ _ _ _ _ _ _ _ _ _ d Kd hK)

/-- **`FootLowerModel.foot_model_half_close` without `lowG`**: if `F` agrees on the inner disk
with the model of the degree `d` and `|F| ≤ W` there, then the models of the degrees `d` and
`Kd ≤ d` are within `2^-e` on the half of the inner disk as soon as `(1 + W)·2^e ≤ 2^Kd`. -/
theorem foot_model_half_close_jet (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (F d Kd x W e pr : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (agree : Γ ⊢[PRAAx] innerAgreement F
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) pr)
    (cap : Γ ⊢[PRAAx] innerCap F W one)
    (guard : Γ ⊢[PRAAx] le ((one+W)*unit e) (unit Kd)) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x) e :=
  FootLowerModel.foot_model_half_close K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P
    F d Kd x W e pr hK agree cap guard (polar_chart_low _ _ _ _ _ _ _ _ _ _ d Kd hK)

/-- **`FootLowerModel.foot_model_half_close_of_cap` without `lowG`**: from a cap `Aq` of the model
of the degree `d` on the inner disk and the guard `Aq·2^e ≤ 2^Kd`. -/
theorem foot_model_half_close_of_cap_jet (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (d Kd x Aq e : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) Aq one)
    (guard : Γ ⊢[PRAAx] le (Aq*unit e) (unit Kd)) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x) e :=
  FootLowerModel.foot_model_half_close_of_cap K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm
    Nh T P d Kd x Aq e hK capQ guard (polar_chart_low _ _ _ _ _ _ _ _ _ _ d Kd hK)

/-! ### The start of the vertical chain -/

/-- **`FootLowerStart.foot_window_close` without `lowG`**: the hypothesis `closeQ` at every
precision `e` from the conclusion of the real continuation, the positivity of the last window, the
cap `W`, `Kp(x) ≤ d` and `(1 + W)·2^e ≤ 2^Kp(x)`. -/
theorem foot_window_close_jet (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
    (guardQ : Γ ⊢[PRAAx] le ((one+W)*unit e) (unit (inst1 Kp x))) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x) e :=
  FootLowerStart.foot_window_close g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm
    Nh Kp x W e realAg posW posB cap hK guardQ
    (polar_chart_low _ _ _ _ _ _ _ _ _ _ (lastDegree T P x) (inst1 Kp x) hK)

/-- **`FootLowerStart.vertical_start_head_core_low` without `lowG`**: the starting agreement of
the vertical chain for a head of the last real window; every hypothesis on the real degree is a
lower bound. -/
theorem vertical_start_head_core_low_jet (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
  FootLowerStart.vertical_start_head_core_low g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr
    wp bp wm bm Nh Mh μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W t hv realAg hMN posW posB floor hd
    cap pay hprec hK guardQ
    (polar_chart_low _ _ _ _ _ _ _ _ _ _ (lastDegree T P x) (inst1 Kp x) hK)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **`FootLowerStart.vertical_start_head_low` without `lowG`**: the starting agreement of the
vertical chain for the head `footHead g s₀ c T P tt` of the last real window; every hypothesis on
the real degree and precision is a lower bound. -/
theorem vertical_start_head_low_jet (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1)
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
  FootLowerStart.vertical_start_head_low g s₀ c T P tt K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr
    wp bp wm bm Nh μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' W hv realAg hP hs guards posW posB hd
    cap pay hprec hK guardQ
    (polar_chart_low _ _ _ _ _ _ _ _ _ _ (lastDegree T P x) (inst1 Kp x) hK)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **`FootLowerStart.vertical_start_half_low` without `lowG`**: the starting agreement of the
vertical chain for the whole last real window; every hypothesis on the real degree and precision
is a lower bound. -/
theorem vertical_start_half_low_jet (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
  FootLowerStart.vertical_start_half_low g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr
    wp bp wm bm Nh μ κ u ctr Kp lam qd x p R Af Ah Af' Ah' Aq hv realAg hprec hK capQ guardW
    (polar_chart_low _ _ _ _ _ _ _ _ _ _ (lastDegree T P x) (inst1 Kp x) hK)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

#print axioms polar_germ_jet
#print axioms polar_chart_low
#print axioms polar_chart_jet
#print axioms foot_product_low_jet
#print axioms foot_model_half_close_jet
#print axioms foot_model_half_close_of_cap_jet
#print axioms foot_window_close_jet
#print axioms vertical_start_head_core_low_jet
#print axioms vertical_start_head_low_jet
#print axioms vertical_start_half_low_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetChart
