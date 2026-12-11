import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowTwoSidedCentre

/-!
# The window of the vertical path at the foot from the VALUE of the last real window at its centre

Notation of `VerticalMassFoot`: the window of the vertical path at the foot is

  `vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
     (footCount g s₀ c T P) Kp`,

and the value of its first chart at the centre is the sum of the weights of the last real window,
i.e. the value `W_T(0) = evaluate (lastWindow g s₀ c T P x) centrePoint` of the last real window at
its centre (`FootJoinRestage.foot_window`, `AgreementEndpointValue.window_centre_value`,
`VerticalDominationCentre.stage_zero_centre`).

`VerticalMassFoot.foot_centre_bound` bounds this value by `1 + Aq`, `Aq` a cap of the last real
MODEL on the whole inner disk (`capQ`). The caps of the model on a disk that the tree proves
(`PoleSumChart.polar_chart_cap`, `HeadGermFactor.headed_cap`,
`AnchorGermProduct.product_disk_cap`) contain the lengths of the root lists, the bound `Mw` of the
weights, the reciprocal `F/e` of the separation of the centre from the roots and the factor
`d + 1` of the truncated product (`d` the last degree): none of them is fixed before the mesh.
Only the value at the centre is needed for the window side, and that value has the bound of
`WindowTwoSidedCentre.window_upper_at_foot`, which contains none of these.

## Results

* `foot_stage_zero`: **`|vertWindow(0, qd, x)(centre)| ≤ Bn/Bd` from `|W_T(0)| ≤ Bn/Bd`**: the
  hypothesis `h0` of `VerticalCentreWindow.centre_two_sided_window` and of
  `VerticalMassCentre.mass_side_of_centre_three`, with no cap on a disk;
* `mass_side_at_foot_value`: **`VerticalMassFoot.mass_side_at_foot` with `realAg` and `capQ`
  replaced by `|W_T(0)| ≤ Bn/Bd`**: the mass is `3·Bn/Bd`, the payments are
  `massPayments Aw D R q (3·Bn) Bd Tv Pv x`;
* `foot_centre_two_sided`: **`VerticalCentreWindow.centre_two_sided_window` for the window of the
  foot with `h0` replaced by `|W_T(0)| ≤ Bn/Bd`**:
  `|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl` at a centre of a
  stage `t ≤ 2^p` of the vertical path.

With `Bn/Bd` the constant of `window_upper_at_foot` (applied to
`W = evaluate (lastWindow g s₀ c T P x) centrePoint` and the agreement of
`HeadGermCentre.headed_centre`), the cap `Aq` no longer occurs in the bound of the root sum on the
vertical path nor in the mass; it remains only in the guard
`(d ∸ Kp(x))·(1 + Aq)·2^(p+3) ≤ 2^(Kp(x)+1)` of `FootJoinHalfStart.vertical_start_half`, where it
is paid by the degree of the vertical family.

Not proved here (named hypotheses): the bound `Bn/Bd` of the value of the last real window at its
centre; `positiveTerms` of the weights and of the arguments of the last real window;
`imaginary (u(x))`; the bound `R` of the turned arguments, `1 ≤ R`, the degree equation,
`Tv ≤ 2^q`, the payments; in `foot_centre_two_sided` every hypothesis of
`centre_two_sided_window` other than `h0` and `imagA`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedFoot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (evaluate qmul qzero canonical)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianUniformFiniteSumBound (summandsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open WideTransformCharts (onDatum)
open AnchorGermTable (anchorGerm)
open AnchorGermOverlap (anchorDegree)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open AgreementEndpointCentre (lastWindow centrePoint)
open AgreementEndpointValue (window_centre_value)
open AgreementChain (sideInputs)
open HeadGermCentre (lastDegree)
open MarginFamilyTable (value_congr)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalWindowFamily (vertWindow vert_window_at)
open VerticalTurnArguments (turnedArgument turned_argument_terms turned_imaginary_positive)
open VerticalDominationCentre (stage_zero_centre)
open VerticalCentreWindow (centre_two_sided_window)
open FootJoinRestage (footWeight footArgument footCount foot_window)
open VerticalMassFamily (massPayments)
open VerticalMassCentre (mass_side_of_centre_three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The value of the first chart of the vertical window at its centre is the value of the last
real window at its centre**: a bound of the latter is a bound of the former. -/
theorem foot_stage_zero (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (u Kp : PTm 1)
    (qd x Bn Bd : PTm n)
    (hW : Γ ⊢[PRAAx] bounded (evaluate (lastWindow g s₀ c T P x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow (footWeight g s₀ c T P)
        (turnedArgument u (footArgument g s₀ c T P)) (footCount g s₀ c T P) Kp) zero qd x)
        centrePoint) Bn Bd := by
  rw [vert_window_at]
  exact bound_congr
    ((value_congr (foot_window g s₀ c T P x).eqSymm (.eqRefl _)).eqTrans
      ((window_centre_value (footWeight g s₀ c T P) (footArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (footCount g s₀ c T P) x) x).eqTrans
        (stage_zero_centre (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P)) Kp
          _ _ x).eqSymm))
    (.eqRefl _) (.eqRefl _) hW

/-- **The window side of the vertical agreement chain for the window of the foot, from the value
of the last real window at its centre**: the mass is `3·Bn/Bd`; no cap of the model on a disk. -/
theorem mass_side_at_foot_value (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (u Kp : PTm 1)
    (Aw : PTm 3) (D : PR 3) (R q x Bn Bd Tv Pv : PTm n)
    (hW : Γ ⊢[PRAAx] bounded (evaluate (lastWindow g s₀ c T P x) centrePoint) Bn Bd)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (hT : Γ ⊢[PRAAx] le Tv (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 u x))
    (rowsA : Γ ⊢[PRAAx] summandsBounded (turnedArgument u (footArgument g s₀ c T P))
      (inst1 (footCount g s₀ c T P) x) x R one)
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q (num 3*Bn) Bd Tv Pv x) :
    Γ ⊢[PRAAx] sideInputs
      (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footCount g s₀ c T P) Kp) (onDatum Kp) Aw D Tv Pv x :=
  mass_side_of_centre_three (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
    (footCount g s₀ c T P) Kp Aw D R q zero Bn Bd Tv Pv x hR hBd hK hT posW rowsA
    (turned_imaginary_positive _ (footArgument g s₀ c T P) _ x (inst1 u x)
      (turned_argument_terms u (footArgument g s₀ c T P) _ x) himag posB)
    (foot_stage_zero g s₀ c T P u Kp zero x Bn Bd hW) pay

/-- **The two-sided bound of the untwisted root sum at a centre of the vertical path from the
value of the last real window at its centre.**
`|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem foot_centre_two_sided (g : Grid) (s₀ : Inputs) (cg T P : PTm 1) (u Kp : PTm 1)
    (t qd x R p Bn Bd : PTm n)
    (K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    -- the last real window at its centre
    (hW : Γ ⊢[PRAAx] bounded (evaluate (lastWindow g s₀ cg T P x) centrePoint) Bn Bd)
    -- the window along the vertical path
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ cg T P)
      (inst1 (footCount g s₀ cg T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ cg T P)
      (inst1 (footCount g s₀ cg T P) x) x)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 u x))
    (rowsA : Γ ⊢[PRAAx] summandsBounded (turnedArgument u (footArgument g s₀ cg T P))
      (inst1 (footCount g s₀ cg T P) x) x R one)
    -- the continuation
    (agree : Γ ⊢[PRAAx] distanceBounded
      (evaluate (inst3 (vertWindow (footWeight g s₀ cg T P)
        (turnedArgument u (footArgument g s₀ cg T P)) (footCount g s₀ cg T P) Kp) t qd x)
        centrePoint)
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c)
      (twoSidedNum (Bn*num 3) Bd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd) :=
  centre_two_sided_window (footWeight g s₀ cg T P) (turnedArgument u (footArgument g s₀ cg T P))
    (footCount g s₀ cg T P) Kp t qd zero x R p Bn Bd K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm
    e F Mw J E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd hR hBd hK ht posW rowsA
    (turned_imaginary_positive _ (footArgument g s₀ cg T P) _ x (inst1 u x)
      (turned_argument_terms u (footArgument g s₀ cg T P) _ x) himag posB)
    (foot_stage_zero g s₀ cg T P u Kp zero x Bn Bd hW)
    agree hE1 hBp hBm headPos headNeg hll hld lamLower he hF hJ hc far bnd hq0 hκ hWu hWt farU0
    farU1 farT0 farT1 far1 hkl hkv hBc explicitPart weightLower hBt twisted

#print axioms foot_stage_zero
#print axioms mass_side_at_foot_value
#print axioms foot_centre_two_sided

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedFoot
