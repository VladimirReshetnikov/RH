import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementCentre

/-!
# The agreement at a centre of the vertical path, with the window side in the mass form

`VerticalAgreementCentre.vertical_centre_agreement` takes the window side of the chain as the
hypothesis `window : verticalInputs Wv a Nw Kp Aw D R q Wnw Wdw T P x` (rows of the weights and
payments with the node count, `VerticalWindowFamily`). Here the same conclusion is derived from

  `window : massInputs Wv a m Nw Kp Aw D R q Mn Md z T P x`

(`VerticalMassFamily`: the mass of the weights of every stage through a majorant `m` at the datum
`z`, and the payments `Mn·3^R ≤ Aw·Md`, `Mn·2^(k+2) ≤ Md·2^q`). Every other hypothesis and the
conclusion are those of `vertical_centre_agreement`, unchanged; the proof differs in one argument
(`VerticalMassFamily.mass_side_of_inputs` in place of `vertical_side_of_inputs`).

## Result

* `mass_centre_agreement`: `|vertWindow(T,P,x)(centre) − model value| ≤ 2^-(P ∸ binaryLength(Kp(x)+1))`,
  the hypothesis `agree` of `VerticalCentreBound.centre_two_sided`.

Not proved here (named hypotheses): all hypotheses of `vertical_centre_agreement` other than the
window side (the pole sum, the degree, the head with its bounds `hAp`, `hAm` in the count form over
the fixed head range `Nh`, the anchor, `vertModelInputs`, `clockInputs`, the starting agreement,
`binaryLength (Kp(x)+1) ≤ P`), `1 ≤ Md`, and `massInputs`. The head halves inside
`vertModelInputs` are not restated in the mass form (`VerticalMassFamily.mass_germ_side` is the
one-stage statement; it is not threaded through `vertModelStageBody`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open GaussianUniformFiniteSumBound (summandsBounded)
open FinitePolePilotDisk (innerAgreement)
open WideTransformCharts (onDatum)
open AgreementChain (clockInputs)
open AnchorGermTable (anchorGerm)
open AnchorGermOverlap (anchorDegree)
open PoleSumChart (polarBounds polarCap polarChart)
open AgreementEndpointCentre (centrePoint)
open VerticalWindowFamily (vertWindow)
open VerticalAgreementModel (vertModel vertModelInputs vert_model_side_of_inputs)
open VerticalAgreementCentre (chain_rows rows_centre vert_window_length vert_model_length
  vert_model_centre)
open VerticalMassFamily (massInputs mass_side_of_inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The agreement of the window of the vertical path with the headed model at the centre of the
stage `T`, the window side in the mass form.** -/
theorem mass_centre_agreement (Wv a m : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V J R q Mn Md z Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n)
    -- the pole sum
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*two*(two*F)) (e*(V*one)))
    (reach34 : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    -- the degree, the head, the anchor
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsAp : Γ ⊢[PRAAx] summandsBounded ap (inst1 Nh x) x R one)
    (rowsAm : Γ ⊢[PRAAx] summandsBounded am (inst1 Nh x) x R one)
    (hAp : Γ ⊢[PRAAx] le (inst1 Nh x*(Wp*pw (num 3) (two*R))) (Ap*Wd))
    (hAm : Γ ⊢[PRAAx] le (inst1 Nh x*(Wm*pw (num 3) (two*R))) (Am*Wd))
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) R one) (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (R*two)) Ah)
    (hb : Γ ⊢[PRAAx] le (two*((Ag+(Am+Ap))+Ah)) (unit b))
    -- the window, in the mass form
    (hMd : Γ ⊢[PRAAx] le one Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    -- the stages
    (window : Γ ⊢[PRAAx] massInputs Wv a m Nw Kp Aw D R q Mn Md z T P x)
    (model : Γ ⊢[PRAAx] vertModelInputs rb r0 Ru Rt μ κ ctr wp ap wm am Nh Kp lam Aq D e F M J q
      Wp Wm Wd Λ Ag Ap Am Ah b T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum Kp) Aw Aq D T P x)
    -- the starting agreement
    (start : Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow Wv a Nw Kp) zero (horizon D T P zero x) x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) zero
        (horizon D T P zero x) x)
      (horizon D T P zero x))
    (hP : Γ ⊢[PRAAx] le (binaryLength (succ (inst1 Kp x))) P) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (inst3 (vertWindow Wv a Nw Kp) T P x) centrePoint)
      (qsub
        (qmul (evaluate (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x)
              (inst1 Wu x) (inst1 Rt x) (inst1 Wt x) (inst2 ctr T x) (inst1 μ x) (inst1 Kp x))
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam T P x))
            (qmul (radiusPoint one (num 8)) qzero)))
        (qmul
          (qsub (evaluate (inst3 (vertWindow wp ap Nh Kp) T P x) centrePoint)
            (evaluate (inst3 (vertWindow wm am Nh Kp) T P x) centrePoint))
          (evaluate (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam T P x))
            (qmul (radiusPoint one (num 8)) qzero))))
      one (unit (monus P (binaryLength (succ (inst1 Kp x))))) :=
  distance_congr (.eqRefl _)
    (vert_model_centre K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam T P x)
    (.eqRefl _) (.eqRefl _)
    (rows_centre _ _ _ _ (vert_window_length Wv a Nw Kp T P x)
      (vert_model_length K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam T P x) hP
      (chain_rows (vertWindow Wv a Nw Kp)
        (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) Kp Aw Aq D T P x
        (mass_side_of_inputs Wv a m Nw Kp Aw D R q Mn Md z T P x hR hMd hK rowsA window)
        (vert_model_side_of_inputs K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam Aq D
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T P x he hF hV bnd hμ reach reach34 hJ reachJ hAg
          hR hWd hK rowsAp rowsAm hAp hAm hκ hΛ hAh hb model)
        clocks (vert_window_length Wv a Nw Kp zero _ x)
        (vert_model_length K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam zero _ x) start))

#print axioms mass_centre_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassAgreement
