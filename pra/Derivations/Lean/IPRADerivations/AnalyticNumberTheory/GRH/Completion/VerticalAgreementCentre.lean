import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementTurn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreWindow

/-!
# The agreement of the window continued along a vertical path with the headed model, at a centre

## The reference argument

`Lib/Analytic/Landau.lean`, lines 143–160 (`eventuallyEq_of_eq_far_right`): the continued function
equals the transform wherever both are defined, by the identity theorem from the agreement far to
the right. The finite form is the chain `WideTransformChain.pair_chain`: two families of charts
with their changes of centre, and the coefficient table of the pair at the first centre, give the
coefficient table at the last centre. `AgreementChain.agreement_chain` applies it to a window and
the weighted model `ModelGermChart.modelChart`; the node-source continuation on the real axis has
its own chain (`AgreementEndpointNode.germ_join_agreement`, `HeadGermAgreement.headed_agreement`),
tied to the node-source window. Here `pair_chain` is applied to the pair

    window: `VerticalWindowFamily.vertWindow Wv a Nw Kp`,
    model:  `VerticalAgreementModel.vertModel …` (pole-sum charts along `ctr`, minus the head carried
            along the path, times the anchor germ),

both of the constant degree `d = Kp(x)`.

## Results (arbitrary terms, arbitrary context)

* `chain_rows`: `pair_chain` for two families of the degree `onDatum Kp` from their two
  `sideInputs`, the clocks, and the agreement on the inner disk of the first chart at the demand
  `k₀ = horizon D T P 0 x`: `pairRows W(T,P,x) Q(T,P,x) d P`;
* `rows_centre`: the coefficient table at precision `P` gives
  `|W(0) − Q(0)| ≤ 2^-(P ∸ ℓ)`, `ℓ = binaryLength (d+1)`;
* `headed_product_centre`: the truncated product `(G − Hp + Hm)·H` at the centre is
  `G(0)·H(0) − (Hp(0) − Hm(0))·H(0)`, exactly (no tail: `LastCentreGerm.truncated_product_zero`);
* `vertical_model_start`: **the starting agreement** `start` of the chain from the agreement of the
  real quadrature at the foot (`VerticalAgreementTurn.vertical_start` for the factors of
  `vertModel` at the stage zero);
* `vertical_centre_agreement`: **the hypothesis `agree` of
  `VerticalCentreBound.centre_two_sided` / `VerticalCentreWindow.centre_two_sided_window` at the
  centre `ctr(T,x)` of the stage `T`**, with `E₁ = 2^-(P ∸ ℓ)`, the chart
  `polarChart … (ctr(T,x)) (μ(x)) d`, the anchor factor `lam(T,P,x)·anchorGerm κ(x) d` and
  `Hp`, `Hm` the values at the centre of the two halves of the head at the stage `T`;
* `two_sided_at_vertical_stage`: **`|Σ_u(ctr(T,x))| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd +
  2^-(P ∸ ℓ))·ld/ll + Bp + Bm + Bc)·kv/kl`**: the composition with `centre_two_sided_window`.

The stage `T` is a parameter: for the centre of the stage `t` of a path take `T = t`; the demands
`horizon D t P · x` of the chain then depend on `t`, and so does the precision `k₀` asked of the
starting agreement.

Not proved here (named hypotheses of `two_sided_at_vertical_stage`; none is derived in the tree for
an actual vertical path):
(start) `start`, or for `vertical_model_start` the agreement `real` of the last stage of the real
continuation in the degree `Kp(x)`, the turned factors `tG`, `tH`, `turnedTerms` for the window and
the two halves, the caps and the two truncation guards;
(window side) `window` (`verticalInputs`: the bounds of the weights at every stage, the cap program,
the payment), `rowsA`, `1 ≤ R`, `1 ≤ Wdw`, `Kp(x) ≐ anchorDegree R q`;
(model side) `model` (`vertModelInputs`: at every stage the separations of the centres, the step
equation, the precision relations, the bounds of the weights of the halves, the anchor scalars, the
truncation guard, the cap program) and the global hypotheses of
`VerticalAgreementModel.vert_model_side_of_inputs`;
(clocks) `clocks`; `ℓ ≤ P`;
(domination) nonnegative real starting weights `posW`, purely imaginary arguments `imagA`,
`T ≤ 2^q`, the bound `h0` at the first centre;
(centre) every hypothesis of `centre_two_sided_window` other than `agree`: the bounds of the two
halves of the head at the centre, `lamLower`, the germ and the dictionary, the explicit part, the
weight, the twisted root sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero canonical)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength)
open GaussianUniformFiniteSumBound (summandsBounded)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement inner_at)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open WideTransformCharts (onDatum on_datum)
open WideTransformPair (pairRows pair_rows_of_disk disk_of_pair_rows)
open WideTransformChain (pairObservation pair_chain)
open AgreementChain (sideInputs clockInputs pair_inputs_of_sides)
open AnchorGermTable (anchorGerm)
open AnchorGermOverlap (anchorDegree)
open AnchorGermProduct (truncatedProduct product_length)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarCap polarChart polar_chart_length)
open PoleSumStage (polarProgram polar_program_at)
open PoleSumAnchor (anchor_scaled_length)
open HeadGermFactor (headedTable headed_length headed_evaluation)
open LastCentreGerm (truncated_product_zero)
open PositivityBoundCentre (centre_code)
open AgreementEndpointCentre (centrePoint centre_bounded)
open VerticalWindowFamily (vertWindow vert_window_at verticalInputs vertical_side_of_inputs)
open VerticalDominationRows (imaginaryTerms)
open VerticalTurnArguments (turnedTerms)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalCentreWindow (centre_two_sided_window)
open VerticalAgreementTurn (turnedChart vert_window_turned vertical_start)
open VerticalAgreementModel (headedModel headed_model_at vertAnchor vert_anchor_at vertModel
  vertModelInputs vert_model_side_of_inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chain for two families of a constant degree -/

/-- **The chain**: two sides, the clocks and the agreement on the inner disk of the first chart at
the demand `horizon D T P 0 x` give the coefficient table at the stage `T`, precision `P`. -/
theorem chain_rows (W Q : PTm 3) (Kp : PTm 1) (Aw Aq : PTm 3) (D : PR 3) (T P x : PTm n)
    (window : Γ ⊢[PRAAx] sideInputs W (onDatum Kp) Aw D T P x)
    (model : Γ ⊢[PRAAx] sideInputs Q (onDatum Kp) Aq D T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum Kp) Aw Aq D T P x)
    (hW0 : Γ ⊢[PRAAx] length (inst3 W zero (horizon D T P zero x) x) ≐ succ (inst1 Kp x))
    (hQ0 : Γ ⊢[PRAAx] length (inst3 Q zero (horizon D T P zero x) x) ≐ succ (inst1 Kp x))
    (start : Γ ⊢[PRAAx] innerAgreement (inst3 W zero (horizon D T P zero x) x)
      (inst3 Q zero (horizon D T P zero x) x) (horizon D T P zero x)) :
    Γ ⊢[PRAAx] pairRows (inst3 W T P x) (inst3 Q T P x) (inst1 Kp x) P := by
  have base : Γ ⊢[PRAAx] pairObservation W Q (onDatum Kp) zero (horizon D T P zero x) x := by
    simpa only [pairObservation, on_datum] using pair_rows_of_disk _ _ _ _ hW0 hQ0 start
  simpa only [pairObservation, on_datum] using
    pair_chain W Q (onDatum Kp) Aw Aq D T P x
      (pair_inputs_of_sides W Q (onDatum Kp) Aw Aq D T P x window model clocks) base

/-- **The centre from the coefficient table**: `|W(0) − Q(0)| ≤ 2^-(P ∸ ℓ)`,
`ℓ = binaryLength (d+1)`. -/
theorem rows_centre (W Q d P : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] le (binaryLength (succ d)) P)
    (rows : Γ ⊢[PRAAx] pairRows W Q d P) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W centrePoint) (evaluate Q centrePoint) one
      (unit (monus P (binaryLength (succ d)))) :=
  inner_at _ _ _ qzero (disk_of_pair_rows W Q d P hW hQ hP rows) centre_bounded

/-! ### The headed product at the centre -/

/-- **The truncated product `(G − Hp + Hm)·H` at the centre**:
`G(0)·H(0) − (Hp(0) − Hm(0))·H(0)`, exactly. -/
theorem headed_product_centre (G Hp Hm H d : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d)
    (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (truncatedProduct (headedTable G Hp Hm d) H d d d) centrePoint ≐
      qsub (qmul (evaluate G centrePoint) (evaluate H centrePoint))
        (qmul (qsub (evaluate Hp centrePoint) (evaluate Hm centrePoint)) (evaluate H centrePoint)) := by
  have e1 : Γ ⊢[PRAAx] evaluate (truncatedProduct (headedTable G Hp Hm d) H d d d) centrePoint ≐
      qmul (evaluate (headedTable G Hp Hm d) centrePoint) (evaluate H centrePoint) :=
    (LastCentreGerm.evaluate_congr centre_code).eqTrans
      ((truncated_product_zero _ H d d d (headed_length _ _ _ _) hH).eqTrans
        (qmul_congr (LastCentreGerm.evaluate_congr centre_code).eqSymm
          (LastCentreGerm.evaluate_congr centre_code).eqSymm))
  refine e1.eqTrans ?_
  ipra_gauss_eq with [headed_evaluation G Hp Hm d centrePoint hG hHp hHm]

theorem vert_window_length (w a : PTm 2) (Nh Kp : PTm 1) (t p x : PTm n) :
    Γ ⊢[PRAAx] length (inst3 (vertWindow w a Nh Kp) t p x) ≐ succ (inst1 Kp x) := by
  rw [vert_window_at]; exact buffer_length _ _ _ _ _

theorem vert_model_length (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam : PTm 3) (t p x : PTm n) :
    Γ ⊢[PRAAx] length (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) t p x) ≐
      succ (inst1 Kp x) := by
  rw [headed_model_at]; exact product_length _ _ _ _ _

/-- **The model of the vertical path at the centre of a stage.** -/
theorem vert_model_centre (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam : PTm 3) (t p x : PTm n) :
    Γ ⊢[PRAAx]
      evaluate (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) t p x)
        centrePoint ≐
      qsub
        (qmul (evaluate (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x)
              (inst1 Wu x) (inst1 Rt x) (inst1 Wt x) (inst2 ctr t x) (inst1 μ x) (inst1 Kp x))
            centrePoint)
          (evaluate (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam t p x)) centrePoint))
        (qmul
          (qsub (evaluate (inst3 (vertWindow wp ap Nh Kp) t p x) centrePoint)
            (evaluate (inst3 (vertWindow wm am Nh Kp) t p x) centrePoint))
          (evaluate (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam t p x)) centrePoint)) := by
  simp only [headed_model_at, polar_program_at, vert_anchor_at, on_datum]
  exact headed_product_centre _ _ _ _ _ (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (vert_window_length wp ap Nh Kp t p x) (vert_window_length wm am Nh Kp t p x)
    (anchor_scaled_length _ _ _)

/-! ### The starting agreement -/

/-- **The starting agreement of the vertical chain from the last stage of the real continuation.**
`G`, `H` are the chart of the pole sum and the anchor factor of the real path at the foot, the head
of the real path is the pair of quadratures `(wp, bp)`, `(wm, bm)`, the window is the quadrature
`(Wv, b)`; all in the degree `Kp(x)`. The direction is `v`, `|v| ≤ 1`. -/
theorem vertical_model_start (Wv a b : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap bp wm am bm : PTm 2) (Nh Kp : PTm 1)
    (lam : PTm 3) (qd x v p G H R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (turnedP : Γ ⊢[PRAAx] turnedTerms ap bp (inst1 Nh x) x v)
    (turnedM : Γ ⊢[PRAAx] turnedTerms am bm (inst1 Nh x) x v)
    (real : Γ ⊢[PRAAx] innerAgreement (buffer Wv b (inst1 Kp x) (inst1 Nw x) x)
      (truncatedProduct
        (headedTable G (buffer wp bp (inst1 Kp x) (inst1 Nh x) x)
          (buffer wm bm (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x))
        H (inst1 Kp x) (inst1 Kp x) (inst1 Kp x))
      (succ p))
    (hG : Γ ⊢[PRAAx] length G ≐ succ (inst1 Kp x)) (hH : Γ ⊢[PRAAx] length H ≐ succ (inst1 Kp x))
    (tG : Γ ⊢[PRAAx] turnedChart
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x)) G v)
    (tH : Γ ⊢[PRAAx] turnedChart
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) H v)
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr zero x) (inst1 μ x) (inst1 Kp x))
        (inst3 (vertWindow wp ap Nh Kp) zero qd x) (inst3 (vertWindow wm am Nh Kp) zero qd x)
        (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam zero qd x)) R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap
      (headedTable G (buffer wp bp (inst1 Kp x) (inst1 Nh x) x)
        (buffer wm bm (inst1 Kp x) (inst1 Nh x) x) (inst1 Kp x)) R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (guard' : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement (inst3 (vertWindow Wv a Nw Kp) zero qd x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) zero qd x) p := by
  simp only [headed_model_at, polar_program_at, vert_anchor_at, on_datum]
  exact vertical_start Wv a b Nw Kp qd x v p G _ _ H _ _ _ _ R Af Ah Af' Ah' hv turned real hG
    (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _) hH (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (vert_window_length wp ap Nh Kp zero qd x) (vert_window_length wm am Nh Kp zero qd x)
    (anchor_scaled_length _ _ _) tG (vert_window_turned wp ap bp Nh Kp qd x v turnedP)
    (vert_window_turned wm am bm Nh Kp qd x v turnedM) tH hR wideF' wideH' wideF wideH guard' guard

/-! ### The agreement at the centre of a stage -/

/-- **The agreement of the window of the vertical path with the headed model at the centre of the
stage `T`**: the hypothesis `agree` of `VerticalCentreBound.centre_two_sided`, with
`E₁ = 2^-(P ∸ binaryLength (Kp(x)+1))`. -/
theorem vertical_centre_agreement (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V J R q Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n)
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
    -- the window
    (hWdw : Γ ⊢[PRAAx] le one Wdw)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    -- the stages
    (window : Γ ⊢[PRAAx] verticalInputs Wv a Nw Kp Aw D R q Wnw Wdw T P x)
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
    (rows_centre _ _ (inst1 Kp x) P (vert_window_length Wv a Nw Kp T P x)
      (vert_model_length K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam T P x) hP
      (chain_rows (vertWindow Wv a Nw Kp)
        (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) Kp Aw Aq D T P x
        (vertical_side_of_inputs Wv a Nw Kp Aw D R q Wnw Wdw T P x hR hWdw hK rowsA window)
        (vert_model_side_of_inputs K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam Aq D
          e F M U V J R q Wp Wm Wd Λ Ag Ap Am Ah b T P x he hF hV bnd hμ reach reach34 hJ reachJ hAg
          hR hWd hK rowsAp rowsAm hAp hAm hκ hΛ hAh hb model)
        clocks (vert_window_length Wv a Nw Kp zero _ x)
        (vert_model_length K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam zero _ x) start))

/-! ### The two-sided bound at the centre of a stage of the vertical path -/

/-- **The two-sided bound of the untwisted root sum at the centre of the stage `T` of the vertical
path**:
`|Σ_u(ctr(T,x))| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd + 2^-(P ∸ ℓ))·ld/ll + Bp + Bm + Bc)·kv/kl`,
`d = Kp(x)`, `ℓ = binaryLength (d+1)`. -/
theorem two_sided_at_vertical_stage (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V J R q Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n)
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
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
    -- the window
    (hWdw : Γ ⊢[PRAAx] le one Wdw)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    -- the stages
    (window : Γ ⊢[PRAAx] verticalInputs Wv a Nw Kp Aw D R q Wnw Wdw T P x)
    (model : Γ ⊢[PRAAx] vertModelInputs rb r0 Ru Rt μ κ ctr wp ap wm am Nh Kp lam Aq D e F M J q
      Wp Wm Wd Λ Ag Ap Am Ah b T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum Kp) Aw Aq D T P x)
    -- the starting agreement
    (start : Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow Wv a Nw Kp) zero (horizon D T P zero x) x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam) zero
        (horizon D T P zero x) x)
      (horizon D T P zero x))
    (hP : Γ ⊢[PRAAx] le (binaryLength (succ (inst1 Kp x))) P)
    -- the domination
    (hBd : Γ ⊢[PRAAx] le one Bd) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms Wv (inst1 Nw x) x)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0v x) centrePoint)
      Bn Bd)
    -- the head at the centre
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow wp ap Nh Kp) T P x) centrePoint) Bpn Bpd)
    (headNeg : Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow wm am Nh Kp) T P x) centrePoint) Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam T P x) ll ld)
    -- the germ at the centre
    (hc : Γ ⊢[PRAAx] canonical (inst2 ctr T x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr T x) e F)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x)))
    (hκr : Γ ⊢[PRAAx] κr ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU0 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst1 r0 x) e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (inst1 r0 x) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr T x) (chartOne (inst1 r0 x))) e F)
    -- the explicit part at `s = ctr(T,x) − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κr f
        (qsub (inst2 ctr T x) (inst1 r0 x))) Bcn Bcd)
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr T x) (inst1 r0 x))) kl kv)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr T x))
      Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr T x))
      (twoSidedNum (Bn*num 3) Bd one (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll ld
        Bpn Bpd Bmn Bmd (polarRadius (inst1 Ru x) (inst1 Rt x) F M)
        (e*pw J (succ (inst1 Kp x))) kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bd (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll Bpd Bmd
        (e*pw J (succ (inst1 Kp x))) kl Bcd Btd) :=
  centre_two_sided_window Wv a Nw Kp T P q0v x R q Bn Bd
    (inst1 K x) (inst1 rb x) (inst1 q0 x) κr f (inst1 r0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
    (inst1 Wt x) (inst2 ctr T x) (inst1 μ x) (inst1 Kp x) (inst1 κ x) (inst3 lam T P x)
    (evaluate (inst3 (vertWindow wp ap Nh Kp) T P x) centrePoint)
    (evaluate (inst3 (vertWindow wm am Nh Kp) T P x) centrePoint)
    e F M J one (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll ld Bpn Bpd Bmn Bmd kl kv
    Bcn Bcd Btn Btd hR hBd hK hT posW rowsA imagA h0
    (vertical_centre_agreement Wv a Nw K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam Aw Aq D
      e F M U V J R q Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b T P x he hF hV bnd hμ reach reach34 hJ reachJ
      hAg hR hWd hK rowsAp rowsAm hAp hAm hκ hΛ hAh hb hWdw rowsA window model clocks start hP)
    (unit_positive _) hBp hBm headPos headNeg hll hld lamLower he hF hJ hc far bnd hq0 hκr hWu hWt
    farU0 farU1 farT0 farT1 far1 hkl hkv hBc explicitPart weightLower hBt twisted

#print axioms chain_rows
#print axioms rows_centre
#print axioms headed_product_centre
#print axioms vert_model_centre
#print axioms vertical_model_start
#print axioms vertical_centre_agreement
#print axioms two_sided_at_vertical_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementCentre
