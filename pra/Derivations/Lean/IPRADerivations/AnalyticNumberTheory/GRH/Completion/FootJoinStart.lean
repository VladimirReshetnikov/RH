import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinRestage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinDirection

/-!
# The starting agreement of the vertical chain from the conclusion of the real continuation

## The two ends

The real continuation (`HeadGermAgreement.headed_pole_sum_agreement`, `headed_agreement`) concludes,
with `T' = T(x)`, `P' = P(x)`, `d = lastDegree T P x`, `p_r = lastPrecision T P x = P' ∸ (d+1)`:

    `innerAgreement (lastWindow g s₀ c T P x)
       (productProgram (headedFactor (polarProgram … μr ctrr degreeProgram) (headHalf wp bp Nh)
          (headHalf wm bm Nh)) (anchorFamily κr lamr) at (T', P', x)) p_r`.

The vertical chain (`VerticalAgreementCentre.vertical_centre_agreement`) starts from

    `innerAgreement (vertWindow Wv a Nw Kp at (0, k₀, x)) (vertModel … at (0, k₀, x)) k₀`,

with the programs of the vertical path read at the datum `x`, in the degree `Kp(x)`.

## Notation

Programs of the foot (`FootJoinRestage`): `Wf = footWeight g s₀ c T P`,
`bf = footArgument g s₀ c T P`, `Nf = footCount g s₀ c T P` (the last window read at `x`),
`restage T wp`, … (the head read at `x`). The direction is a program `u` of the datum,
`v = u(x)`; the arguments of the vertical path are `VerticalTurnArguments.turnedArgument u b`
(`a_i = v·b_i`, by definition).

* `footProduct … d x`: the headed pole-sum model at the last real centre `ctrr(T', x)` with the
  real step `μr(x)`, in an ARBITRARY degree `d`: the truncated product of
  `polarChart … d − Hp_d + Hm_d` (the two halves of the head read at `x`) and
  `lamr(T',P',x)·anchorGerm κr(x) d`. For `d = lastDegree T P x` it is the model of the last stage
  of the real continuation (`foot_product_last`, an equation between coefficient lists).

## Results (arbitrary terms, arbitrary context)

* `foot_agreement`: the conclusion of the real continuation in the programs of the foot:
  `innerAgreement (buffer Wf bf d Nf(x) x) (footProduct … d x) p_r`, `d = lastDegree T P x`
  (the datum, gap 2: no hypothesis);
* `vertical_start_core`: `VerticalAgreementCentre.vertical_model_start` with the turning hypotheses
  discharged: from the agreement `2^-(p+1)` of the foot window and the foot product IN THE DEGREE
  `Kp(x)`, `|v| ≤ 1`, and the four equations at the foot
  (`foot`: `ctr(0,x) ≐ ctrr(T',x)`; `step`: `μ(x) ≐ μr(x)·v`; `rate`: `κ(x) ≐ κr(x)·v`;
  `lamFoot`: `lam(0,k₀,x) ≐ lamr(T',P',x)`), the starting agreement at the precision `p`;
* `vertical_start_of_real`: **the starting agreement at the precision `p` from the conclusion of
  the real continuation**, with a change of degree: hypotheses `p + 2 ≤ P' ∸ (d+1)`, and the two
  agreements `closeW`, `closeQ` at `p + 3` between the degrees `Kp(x)` and `d` of the foot window
  and of the foot product. Loss: two bits for the change of degree, one for the turn of the
  truncated product;
* `vertical_start_same_degree`: **the same when the vertical family has the degree of the last
  real stage**, `Kp = footDegree T P`: no change of degree, hypothesis `p + 1 ≤ P' ∸ (d+1)`;
* `vertical_start_mesh`: `vertical_start_of_real` for the stage path of the continuation
  (`μr = joinScale g`), the vertical mesh (`μ = upVector S`) and the direction
  `FootJoinDirection.turnProgram g S`: `|v| ≤ 1` and `step` are discharged from `1 ≤ u`, `1 ≤ v'`,
  `1 ≤ S(x)` and `2·v' ≤ S(x)·u`.

In every statement the conclusion is the hypothesis `start` of
`VerticalAgreementCentre.vertical_centre_agreement` for `p = horizon D Tv Pv 0 x` and
`qd = horizon D Tv Pv 0 x` (both are free terms here).

Not proved here (named hypotheses):
(real) `realAg`, the conclusion of the real continuation;
(precision) `hprec`, a lower bound on the final precision of the real continuation;
(degree) `closeW`, `closeQ` in `vertical_start_of_real` and `vertical_start_mesh`.
`FootJoinTruncation.buffer_degree_down` supplies `closeW` for `Kp(x) ≤ d` from a cap of the last
window polynomial on `|ζ| ≤ 2`, which the real continuation does not conclude;
`FootJoinHalfStart.vertical_start_half` replaces both by statements on the half of the inner disk
and needs no cap of the window, for `Kp(x) ≤ d` and `|v| ≤ 1/2`. Nothing is proved for
`Kp(x) > d`: the moments of the orders `d < j ≤ Kp(x)` of the last window are not controlled by
the conclusion of the real continuation. In `vertical_start_same_degree` nothing is assumed about
the degree, but there the degree equation `Kp(x) ≐ anchorDegree R q` of the vertical family
(`VerticalWindowFamily.vertical_side_stage`) becomes the condition
`lastDegree T P x ≐ anchorDegree R q` on `P(x)`;
(foot) `foot`, `rate`, `lamFoot` (and `step`, `hv` outside `vertical_start_mesh`);
(truncation) `2 ≤ R`, the four caps on `|ζ| ≤ R` and the two guards of
`VerticalAgreementTurn.product_turned_close`, unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinStart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open AnchorGermTable (anchorGerm)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram)
open ModelJoinPath (joinScale)
open PoleSumChart (polarChart polar_chart_length)
open PoleSumStage (polarProgram polar_program_at)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow)
open VerticalTurnArguments (turnedArgument turned_argument_terms)
open VerticalAgreementMesh (upVector)
open VerticalAgreementModel (vertModel)
open VerticalAgreementCentre (vertical_model_start)
open FootJoinAgreement (inner_mono inner_bridge inner_congr)
open FootJoinRestage (restage footWeight footArgument footCount footDegree foot_degree_at
  foot_window foot_model)
open FootJoinDirection (turnProgram direction_up_vector turn_program_bounded polar_foot_turned
  anchor_foot_turned)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The model at the foot in an arbitrary degree -/

/-- **The headed pole-sum model at the last real centre, in the degree `d`**, with the head read at
the datum `x`. -/
abbrev footProduct (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh T P : PTm 1) (d x : PTm n) : PTm n :=
  truncatedProduct
    (headedTable
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d)
      (buffer (restage T wp) (restage T bp) d (inst1 Nh x) x)
      (buffer (restage T wm) (restage T bm) d (inst1 Nh x) x) d)
    (scaled (anchorGerm (inst1 κr x) d) (inst3 lamr (scalarAt T x) (scalarAt P x) x)) d d d

/-- The model of the last stage of the real continuation is the foot product in the degree of the
last stage. -/
theorem foot_product_last (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx]
      inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x ≐
      footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x := by
  have h := foot_model (Γ := Γ) T P (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
    wp bp wm bm Nh (anchorFamily κr lamr) x
  rw [polar_program_at, anchor_family_at] at h
  exact h

/-- **The conclusion of the real continuation in the programs of the foot.** -/
theorem foot_agreement (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1) (x : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x)) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 (footCount g s₀ c T P) x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      (lastPrecision T P x) :=
  inner_congr _ _ _ _ _ _ (foot_window g s₀ c T P x).eqSymm
    (foot_product_last K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P x) (.eqRefl _)
    realAg

/-! ### The start from an agreement in the degree of the vertical family -/

/-- **The starting agreement of the vertical chain from the agreement at the foot in the degree
`Kp(x)`.** The window is any quadrature `(W, b)` over `Nw(x)` nodes read at the datum `x`. -/
theorem vertical_start_core (W b : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one one)
    (realK : Γ ⊢[PRAAx] innerAgreement (buffer W b (inst1 Kp x) (inst1 Nw x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ p))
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
      (inst3 (vertWindow W (turnedArgument u b) Nw Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh Kp lam) zero qd x) p :=
  vertical_model_start W (turnedArgument u b) b Nw K rb q0 r0 Ru Wu Rt Wt μ κ ctr
    (restage T wp) (turnedArgument u (restage T bp)) (restage T bp)
    (restage T wm) (turnedArgument u (restage T bm)) (restage T bm) Nh Kp lam qd x (inst1 u x) p
    (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
      (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) (inst1 Kp x))
    (scaled (anchorGerm (inst1 κr x) (inst1 Kp x)) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
    R Af Ah Af' Ah' hv
    (turned_argument_terms u b (inst1 Nw x) x)
    (turned_argument_terms u (restage T bp) (inst1 Nh x) x)
    (turned_argument_terms u (restage T bm) (inst1 Nh x) x)
    realK (polar_chart_length _ _ _ _ _ _ _ _ _ _ _) (anchor_scaled_length _ _ _)
    (polar_foot_turned _ _ _ _ _ _ _ _ _ _ _ _ _ _ foot step)
    (anchor_foot_turned _ _ _ _ _ _ rate lamFoot)
    hR wideF' wideH' wideF wideH guard' guard

/-! ### The start from the conclusion of the real continuation -/

/-- **The starting agreement of the vertical chain from the conclusion of the real continuation,
with a change of degree.** `d = lastDegree T P x`; precision `p` from `p + 2 ≤ P(x) ∸ (d+1)` and
the two changes of degree at `p + 3`. -/
theorem vertical_start_of_real (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one one)
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    -- the precision
    (hprec : Γ ⊢[PRAAx] le (succ (succ p)) (lastPrecision T P x))
    -- the change of degree
    (closeW : Γ ⊢[PRAAx] innerAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (inst1 Kp x)
        (inst1 (footCount g s₀ c T P) x) x)
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 (footCount g s₀ c T P) x) x)
      (succ (succ (succ p))))
    (closeQ : Γ ⊢[PRAAx] innerAgreement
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
  vertical_start_core (footWeight g s₀ c T P) (footArgument g s₀ c T P) (footCount g s₀ c T P)
    K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr Kp lam qd x p R Af Ah Af' Ah'
    hv
    (inner_bridge _ _ _ _ (succ p) closeW
      (inner_mono _ _ _ (succ (succ p)) hprec
        (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg))
      closeQ)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- **The starting agreement when the vertical family has the degree of the last real stage**
(`Kp = footDegree T P`): no change of degree; precision `p` from `p + 1 ≤ P(x) ∸ (d+1)`. -/
theorem vertical_start_same_degree (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one one)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hprec : Γ ⊢[PRAAx] le (succ p) (lastPrecision T P x))
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 (footDegree T P) x))
        (inst3 (vertWindow (restage T wp) (turnedArgument u (restage T bp)) Nh (footDegree T P))
          zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument u (restage T bm)) Nh (footDegree T P))
          zero qd x)
        (inst1 (footDegree T P) x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 (footDegree T P) x)) (inst3 lam zero qd x))
      R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x)
          (inst1 (footDegree T P) x))
        (buffer (restage T wp) (restage T bp) (inst1 (footDegree T P) x) (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) (inst1 (footDegree T P) x) (inst1 Nh x) x)
        (inst1 (footDegree T P) x))
      R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) (inst1 (footDegree T P) x))
        (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 (footDegree T P) x+inst1 (footDegree T P) x) (inst1 (footDegree T P) x)*
        (Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 (footDegree T P) x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 (footDegree T P) x+inst1 (footDegree T P) x) (inst1 (footDegree T P) x)*
        (Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 (footDegree T P) x)))) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footCount g s₀ c T P) (footDegree T P)) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr (restage T wp)
          (turnedArgument u (restage T bp)) (restage T wm) (turnedArgument u (restage T bm))
          Nh (footDegree T P) lam) zero qd x) p :=
  vertical_start_core (footWeight g s₀ c T P) (footArgument g s₀ c T P) (footCount g s₀ c T P)
    K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr (footDegree T P) lam qd x p
    R Af Ah Af' Ah' hv
    (by
      rw [foot_degree_at]
      exact inner_mono _ _ _ (succ p) hprec
        (foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x realAg))
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-! ### The stage path of the continuation and the vertical mesh -/

/-- **The starting agreement for the stage path of the continuation and the vertical mesh of the
denominator `S`**, with the direction `turnProgram g S`: `|v| ≤ 1` from `2·v' ≤ S(x)·u`. -/
theorem vertical_start_mesh (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (S κ : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' : PTm n)
    -- the two steps
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv' : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (fine : Γ ⊢[PRAAx] le (two*scalarAt g.shiftDenominator x)
      (inst1 S x*scalarAt g.shiftNumerator x))
    -- the conclusion of the real continuation
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt (joinScale g) ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hprec : Γ ⊢[PRAAx] le (succ (succ p)) (lastPrecision T P x))
    (closeW : Γ ⊢[PRAAx] innerAgreement
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (inst1 Kp x)
        (inst1 (footCount g s₀ c T P) x) x)
      (buffer (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 (footCount g s₀ c T P) x) x)
      (succ (succ (succ p))))
    (closeQ : Γ ⊢[PRAAx] innerAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt (joinScale g) κr ctrr lamr wp bp wm bm Nh T P
        (lastDegree T P x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt (joinScale g) κr ctrr lamr wp bp wm bm Nh T P
        (inst1 Kp x) x)
      (succ (succ (succ p))))
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 (turnProgram g S) x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 (upVector S) x) (inst1 Kp x))
        (inst3 (vertWindow (restage T wp) (turnedArgument (turnProgram g S) (restage T bp)) Nh Kp)
          zero qd x)
        (inst3 (vertWindow (restage T wm) (turnedArgument (turnProgram g S) (restage T bm)) Nh Kp)
          zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 (joinScale g) x)
          (inst1 Kp x))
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
      (inst3 (vertWindow (footWeight g s₀ c T P)
        (turnedArgument (turnProgram g S) (footArgument g s₀ c T P))
        (footCount g s₀ c T P) Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt (upVector S) κ ctr (restage T wp)
          (turnedArgument (turnProgram g S) (restage T bp)) (restage T wm)
          (turnedArgument (turnProgram g S) (restage T bm)) Nh Kp lam) zero qd x) p :=
  vertical_start_of_real g s₀ c T P K rb q0 r0 Ru Wu Rt Wt (joinScale g) κr ctrr lamr wp bp wm bm Nh
    (upVector S) κ (turnProgram g S) ctr Kp lam qd x p R Af Ah Af' Ah'
    (turn_program_bounded g S x hu hS fine) realAg hprec closeW closeQ foot
    (direction_up_vector g S x hu hv' hS).eqSymm rate lamFoot hR wideF' wideH' wideF wideH guard'
    guard

#print axioms foot_agreement
#print axioms vertical_start_core
#print axioms vertical_start_of_real
#print axioms vertical_start_same_degree
#print axioms vertical_start_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinStart
