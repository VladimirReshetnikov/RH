import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalf

/-!
# The starting agreement of the vertical chain with a degree lowered at the foot, for `|v| ≤ 1/2`

Notation of `FootJoinStart` (`footProduct`, the programs of the foot, the direction `v = u(x)`) and
of `FootJoinHalf` (`halfAgreement`: agreement on `|ζ| ≤ 1/16`; `innerCap`: cap on `|ζ| ≤ 1/8`).
`d = lastDegree T P x` is the degree of the last stage of the real continuation, `Kp(x)` the degree
of the vertical family.

When the degree of the vertical family is BELOW the degree of the last real stage and the vertical
step is at most half the real step, the window polynomial of the degree `Kp(x)` is controlled by
the conclusion of the real continuation alone: the agreement gives a cap of the window polynomial
of the degree `d` on the inner disk, the cap gives the truncation tail on the half of the inner
disk, and the turned charts are read only there.

## Results (arbitrary terms, arbitrary context)

* `vertical_start_half_core`: `FootJoinStart.vertical_start_core` with `|v| ≤ 1/2` and the
  agreement at the foot, in the degree `Kp(x)`, asked on the half of the inner disk only;
* `vertical_start_half`: **the starting agreement at the precision `p` from the conclusion of the
  real continuation**, with
  `p + 2 ≤ P(x) ∸ (d+1)`, `Kp(x) ≤ d`, a cap `Aq` of the model of the last real stage on the inner
  disk, the guard `(d ∸ Kp(x))·(1 + Aq)·2^(p+3) ≤ 2^(Kp(x)+1)` and the change of degree `closeQ`
  of the MODEL on the half of the inner disk at `p + 3`. No hypothesis on the window other than
  the conclusion of the real continuation;
* `turn_program_half`: `|turnProgram g S (x)| ≤ 1/2` from `(2·v')·2 ≤ S(x)·u`;
* `vertical_start_half_mesh`: the same for the stage path of the continuation and the vertical
  mesh of the denominator `S`, with `|v| ≤ 1/2` and `step` discharged.

Not proved here (named hypotheses): `realAg`; `hprec`; `Kp(x) ≤ d` (`hK`); the cap `capQ` and the
guard `guardW`; `closeQ` (reduced in `FootJoinModel.foot_product_half_close` to the pole-sum chart
and the anchor germ in the two degrees, caps of the two halves of the head on the inner disk, caps
on the unit disk and the two truncations); `foot`, `rate`, `lamFoot` (and `step`, `|v| ≤ 1/2` outside the
mesh statement); the caps and guards of the turn of the truncated product.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinHalfStart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open WideTransformCharts (on_datum)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open AnchorGermTable (anchorGerm)
open ModelJoinProduct (productProgram)
open ModelJoinPath (joinScale)
open PoleSumChart (polarChart polar_chart_length)
open PoleSumStage (polarProgram polar_program_at)
open PoleSumAnchor (anchorFamily anchor_scaled_length)
open AgreementEndpointCentre (lastWindow lastPrecision)
open HeadGermFactor (headedTable headed_length)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow)
open VerticalTurnArguments (turnedArgument turned_argument_terms)
open VerticalAgreementMesh (upVector)
open VerticalAgreementTurn (vert_window_turned headed_turned product_turned_close)
open VerticalAgreementModel (vertModel headed_model_at vert_anchor_at)
open VerticalAgreementCentre (vert_window_length)
open FootJoinAgreement (inner_mono)
open FootJoinRestage (restage footWeight footArgument footCount)
open FootJoinDirection (turnProgram turn_program_at direction_modulus direction_up_vector
  polar_foot_turned anchor_foot_turned)
open FootJoinStart (footProduct foot_agreement)
open FootJoinHalf (halfAgreement innerCap half_of_inner half_bridge cap_of_inner buffer_half_down
  turned_half_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The starting agreement of the vertical chain from the agreement at the foot on the half of
the inner disk**, in the degree `Kp(x)`, for a direction `|v| ≤ 1/2`. -/
theorem vertical_start_half_core (W b : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (μ κ u : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    (realK : Γ ⊢[PRAAx] halfAgreement (buffer W b (inst1 Kp x) (inst1 Nw x) x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (inst1 Kp x) x)
      (succ p))
    (foot : Γ ⊢[PRAAx] inst2 ctr zero x ≐ inst2 ctrr (scalarAt T x) x)
    (step : Γ ⊢[PRAAx] inst1 μ x ≐ qmul (inst1 μr x) (inst1 u x))
    (rate : Γ ⊢[PRAAx] inst1 κ x ≐ qmul (inst1 κr x) (inst1 u x))
    (lamFoot : Γ ⊢[PRAAx] inst3 lam zero qd x ≐ inst3 lamr (scalarAt T x) (scalarAt P x) x)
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
          Nh Kp lam) zero qd x) p := by
  have hv1 : Γ ⊢[PRAAx] bounded (inst1 u x) one one :=
    bounded_radius_mono _ one two one one Common.one_le_two (le_refl one) (by ipra_le!) hv
  simp only [headed_model_at, polar_program_at, vert_anchor_at, on_datum]
  exact turned_half_close _ _ _ _ (inst1 u x) p hv
    (vert_window_turned W (turnedArgument u b) b Nw Kp qd x (inst1 u x)
      (turned_argument_terms u b (inst1 Nw x) x))
    (product_turned_close _ _ _ _ (inst1 Kp x) (inst1 u x) (succ p) R Af' Ah' Af Ah
      (headed_length _ _ _ _) (anchor_scaled_length _ _ _) (headed_length _ _ _ _)
      (anchor_scaled_length _ _ _) hv1
      (headed_turned _ _ _ _ _ _ (inst1 Kp x) (inst1 u x)
        (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
        (vert_window_length (restage T wp) (turnedArgument u (restage T bp)) Nh Kp zero qd x)
        (vert_window_length (restage T wm) (turnedArgument u (restage T bm)) Nh Kp zero qd x)
        (polar_chart_length _ _ _ _ _ _ _ _ _ _ _) (buffer_length _ _ _ _ _)
        (buffer_length _ _ _ _ _)
        (polar_foot_turned _ _ _ _ _ _ _ _ _ _ _ _ _ _ foot step)
        (vert_window_turned (restage T wp) (turnedArgument u (restage T bp)) (restage T bp) Nh Kp
          qd x (inst1 u x) (turned_argument_terms u (restage T bp) (inst1 Nh x) x))
        (vert_window_turned (restage T wm) (turnedArgument u (restage T bm)) (restage T bm) Nh Kp
          qd x (inst1 u x) (turned_argument_terms u (restage T bm) (inst1 Nh x) x)))
      (anchor_foot_turned _ _ _ _ _ _ rate lamFoot)
      hR wideF' wideH' wideF wideH guard' guard)
    realK

/-- **The starting agreement of the vertical chain from the conclusion of the real continuation,
the degree lowered from `d = lastDegree T P x` to `Kp(x) ≤ d`, for a direction `|v| ≤ 1/2`.** The
window side of the change of degree is paid by the guard
`(d ∸ Kp(x))·(1 + Aq)·2^(p+3) ≤ 2^(Kp(x)+1)`, `Aq` a cap of the model of the last real stage on
the inner disk. -/
theorem vertical_start_half (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
    (guardW : Γ ⊢[PRAAx] le
      (monus (lastDegree T P x) (inst1 Kp x)*(one+Aq)*unit (succ (succ (succ p))))
      (one*unit (succ (inst1 Kp x))))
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
    (footCount g s₀ c T P) K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P μ κ u ctr Kp lam
    qd x p R Af Ah Af' Ah' hv
    (half_bridge _ _ _ _ (succ p)
      (buffer_half_down (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 Kp x) (inst1 (footCount g s₀ c T P) x) x (one+Aq) one (succ (succ (succ p))) hK
        (le_refl one) (cap_of_inner _ _ _ Aq fa capQ) guardW)
      (half_of_inner _ _ _ (inner_mono _ _ _ (succ (succ p)) hprec fa))
      closeQ)
    foot step rate lamFoot hR wideF' wideH' wideF wideH guard' guard

/-- `|turnProgram g S (x)| ≤ 1/2` if the vertical step is at most half the last real step:
`(2·v')·2 ≤ S(x)·u`. -/
theorem turn_program_half (g : Grid) (S : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (fine : Γ ⊢[PRAAx] le (two*scalarAt g.shiftDenominator x*two)
      (inst1 S x*scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] bounded (inst1 (turnProgram g S) x) one two := by
  rw [turn_program_at]
  exact bounded_radius_mono _ _ _ one two (positive_product _ _ hS hu) Common.one_le_two
    (le_congr (.eqRefl _) (one_mul _).eqSymm fine) (direction_modulus _ _ _ hu hS)

/-- **The same for the stage path of the continuation and the vertical mesh of the denominator
`S`**, with the direction `turnProgram g S`. -/
theorem vertical_start_half_mesh (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1)
    (S κ : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (lam : PTm 3)
    (qd x p R Af Ah Af' Ah' Aq : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv' : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (fine : Γ ⊢[PRAAx] le (two*scalarAt g.shiftDenominator x*two)
      (inst1 S x*scalarAt g.shiftNumerator x))
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt (joinScale g) ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (hprec : Γ ⊢[PRAAx] le (succ (succ p)) (lastPrecision T P x))
    (hK : Γ ⊢[PRAAx] le (inst1 Kp x) (lastDegree T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt (joinScale g) κr ctrr lamr wp bp wm bm Nh T P
        (lastDegree T P x) x) Aq one)
    (guardW : Γ ⊢[PRAAx] le
      (monus (lastDegree T P x) (inst1 Kp x)*(one+Aq)*unit (succ (succ (succ p))))
      (one*unit (succ (inst1 Kp x))))
    (closeQ : Γ ⊢[PRAAx] halfAgreement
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
  vertical_start_half g s₀ c T P K rb q0 r0 Ru Wu Rt Wt (joinScale g) κr ctrr lamr wp bp wm bm Nh
    (upVector S) κ (turnProgram g S) ctr Kp lam qd x p R Af Ah Af' Ah' Aq
    (turn_program_half g S x hu hS fine) realAg hprec hK capQ guardW closeQ foot
    (direction_up_vector g S x hu hv' hS).eqSymm rate lamFoot hR wideF' wideH' wideF wideH guard'
    guard

#print axioms vertical_start_half_core
#print axioms vertical_start_half
#print axioms turn_program_half
#print axioms vertical_start_half_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinHalfStart
