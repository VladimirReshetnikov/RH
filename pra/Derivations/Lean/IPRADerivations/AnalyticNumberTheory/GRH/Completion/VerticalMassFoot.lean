import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalfStart

/-!
# The mass of the vertical window at the foot from the conclusion of the real continuation

Notation of `FootJoinStart` and `FootJoinHalfStart`: the last window of the real continuation is
the quadrature of the programs `footWeight g s₀ c T P`, `footArgument g s₀ c T P` over
`footCount g s₀ c T P` nodes at the datum `x`, in the degree `d = lastDegree T P x`; the real
continuation concludes `innerAgreement (lastWindow …) (model of the last stage) (lastPrecision T P x)`
(`realAg`), and `footProduct … d x` is that model in the programs of the foot. The window of the
vertical path is

  `vertWindow (footWeight …) (turnedArgument u (footArgument …)) (footCount …) Kp`,

with the arguments `u(x)·b_i(x)` (`u(x)` the direction of the turn).

The value of every chart of a quadrature at its centre is the sum of its weights, whatever the
arguments and the degree (`AgreementEndpointValue.window_centre_value`,
`VerticalDominationCentre.stage_zero_centre`). So the value of the first chart of the vertical
window at its centre is the value of the last real window at its centre, and the real agreement
bounds it by `1 + Aq`, `Aq` a cap of the model of the last real stage on the inner disk
(`FootJoinHalf.cap_of_inner`; the same cap `capQ` is a hypothesis of
`FootJoinHalfStart.vertical_start_half`).

## Results

* `foot_centre_bound`: `|vertWindow(0, qd, x)(centre)| ≤ 1 + Aq` from `realAg` and
  `innerCap (footProduct … d x) Aq one`. No sign condition, no hypothesis on the turn or the degree;
* `mass_side_at_foot`: **the window side of the vertical agreement chain for the window of the
  foot**: `AgreementChain.sideInputs (vertWindow …) (onDatum Kp) Aw D Tv Pv x` from `realAg`,
  `capQ`, nonnegative real weights and arguments of the last real window, a purely imaginary
  direction, `|u(x)·b_i(x)| ≤ R`, `Kp(x) ≐ anchorDegree R q`, `Tv ≤ 2^q` and the payments
  `massPayments Aw D R q (3·(1 + Aq)) 1 Tv Pv x`:
  `3·(1 + Aq)·3^R ≤ Aw(t,p,x)` and `3·(1 + Aq)·2^(k+2) ≤ 2^q` at every stage `t < Tv`.
  The node count of the last real window does not occur in an inequality.

Not proved here (named hypotheses): `realAg`, `capQ`; `positiveTerms` of the weights and of the
arguments of the last real window on its node range (the node-source positivity of the real path,
read at the datum `x`); `imaginary (u(x))`; the bound `R` of the turned arguments on the whole
node range and `1 ≤ R`; the degree equation; `Tv ≤ 2^q`; the payments.

## The degree at the foot (read from the definitions; not a Lean statement)

`FootJoinHalfStart.vertical_start_half` needs `Kp(x) ≤ lastDegree T P x = ⌊P/5⌋ ∸ 1`, and here
`Kp(x) ≐ anchorDegree R q = 16·(2R² + 2R + q + 40)`. Together: `160R² + 160R + 80q + 3205 ≤ P`.
With the payments of this module `q` is bounded below by `k + 2 + log₂(3·(1 + Aq))` (`k` the largest
demand `horizon D Tv Pv (t+1) x`) and by `log₂ Tv`; the node count no longer enters `q`. The bound
`R` still contains the largest argument of the last real window: `R ≥ |u(x)|·max_i b_i(x)`, and the
window of the last real stage is cut at the argument floor `32·stepTail(c)(P+2) + P`
(`ActualScheduleWindow.floorAt`, `far_node_window`), so `max_i b_i` grows at least linearly with
`P`. Hence `160R² ≤ P` forces `|u(x)|` of the order of `P^(-1/2)` or smaller: the turn, and with it
the step of the vertical mesh, cannot be chosen independently of `P`. Whether the remaining
conditions can then be met is not decided by this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFoot

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open WideTransformCharts (onDatum)
open FinitePolePilotDisk (innerAgreement)
open ModelJoinProduct (productProgram)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open AnchorGermOverlap (anchorDegree)
open AgreementEndpointCentre (lastWindow lastPrecision centrePoint centre_bounded)
open AgreementEndpointValue (window_centre_value)
open AgreementChain (sideInputs)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow vert_window_at)
open VerticalTurnArguments (turnedArgument turned_argument_terms turned_imaginary_positive)
open VerticalDominationCentre (stage_zero_centre)
open FootJoinRestage (footWeight footArgument footCount)
open FootJoinStart (footProduct foot_agreement)
open FootJoinHalf (innerCap inner_cap_at cap_of_inner)
open VerticalMassFamily (massPayments)
open VerticalMassCentre (mass_side_of_centre_three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The value of the first chart of the vertical window at its centre is at most `1 + Aq`**, `Aq`
a cap of the model of the last real stage on the inner disk. -/
theorem foot_centre_bound (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1) (u Kp : PTm 1) (qd x Aq : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one) :
    Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow (footWeight g s₀ c T P)
        (turnedArgument u (footArgument g s₀ c T P)) (footCount g s₀ c T P) Kp) zero qd x)
        centrePoint) (one+Aq) one := by
  have fa := foot_agreement g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh x
    realAg
  have at0 := inner_cap_at _ _ _ qzero (cap_of_inner _ _ _ Aq fa capQ) centre_bounded
  rw [vert_window_at]
  exact bound_congr
    ((window_centre_value (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
        (inst1 (footCount g s₀ c T P) x) x).eqTrans
      (stage_zero_centre (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P)) Kp
        _ _ x).eqSymm)
    (.eqRefl _) (.eqRefl _) at0

/-- **The window side of the vertical agreement chain for the window of the foot**, from the
conclusion of the real continuation and a cap `Aq` of its model on the inner disk: the mass is
`3·(1 + Aq)`. -/
theorem mass_side_at_foot (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1) (u Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q x Aq Tv Pv : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (hT : Γ ⊢[PRAAx] le Tv (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 u x))
    (rowsA : Γ ⊢[PRAAx] summandsBounded (turnedArgument u (footArgument g s₀ c T P))
      (inst1 (footCount g s₀ c T P) x) x R one)
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q (num 3*(one+Aq)) one Tv Pv x) :
    Γ ⊢[PRAAx] sideInputs
      (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footCount g s₀ c T P) Kp) (onDatum Kp) Aw D Tv Pv x :=
  mass_side_of_centre_three (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
    (footCount g s₀ c T P) Kp Aw D R q zero (one+Aq) one Tv Pv x hR (le_refl one) hK hT posW rowsA
    (turned_imaginary_positive _ (footArgument g s₀ c T P) _ x (inst1 u x)
      (turned_argument_terms u (footArgument g s₀ c T P) _ x) himag posB)
    (foot_centre_bound g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh u Kp zero x
      Aq realAg capQ)
    pay

#print axioms foot_centre_bound
#print axioms mass_side_at_foot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFoot
