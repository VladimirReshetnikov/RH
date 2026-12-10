import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundStep

/-!
# The positivity stage of the real segment at one mesh point

Notation of `RealSegmentMargin`: `c(i, x)` the mesh points, `L = append (untwistedRoots q J k)
(PrincipalTaylorSplit.roots q J kp)` the untwisted list of the model, `Σ_u(z) = rootSum L z`, and

    `positivityStage c q J k kp h Gn Gd i x`:   `Re (h·Σ_u(c(i, x))) ≤ Gn/Gd`.

## The coordinates

The mesh point `c(i, x) = centeredVertex J S 0 (a₀ ∸ i) 0` (`RealSegmentMesh.meshPoint`) is the
CHART point of the real point `(a₀ − i)/S`: the chart is `z = s + r0`, `r0 = chartOrigin J =
−anchor J`. The model of the continued transform (`WeightedContourNode.chartModel`,
`PoleSumAlgebra.polarModel`, `LastCentreModel`) takes its root sums `Σ 1/(z − r)` at the chart
point `z` as well, over the lists of the splits of the Taylor tables, which are lists of chart
points (`FarRightPrincipalClosed.far_right_point_closed`: the model with `r0 = chartOrigin J`, the
lists `append (untwistedRoots q J k) (principalRoots q J u)` and `twistedRoots q d J k`, evaluated
at `centeredVertex J b H a j`); only its explicit part is evaluated at `s = z − r0`. The one-sided
bound `PositivityBoundHeaded.headed_centre_upper` is stated for the root sums of `Ru(x)`, `Rt(x)`
at the chart centre `ctr(T(x), x)`. Hence NO translation by `r0` is needed between the two: the
identification consists of two equations of terms,

    `Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,     `z ≐ c(i, x)`

(`Ru` the untwisted list and `z` the last centre of the continuation that ends at the mesh point),
which are hypotheses `eRu`, `ez` of `stage_of_model`. For the model's list
`append (untwistedRoots q J k) (FarRightPrincipalClosed.principalRoots q J u)` the first equation
holds by reflexivity at `kp = reportSplitStage q J (reportLength u)` (the definition of
`principalRoots`).

## Results (arbitrary terms, arbitrary context)

With `stepNum = (Num·Btd + Btn·Den)·A`, `stepDen = Den·Btd·E` (`PositivityBoundStep`), that is
`stepNum/stepDen = (A/E)·G₀` for the row constant `G₀ = Btn/Btd + Num/Den`:

* `stage_of_bounds`: `re Σ_u(c(i, x)) ≤ re St + Num/Den`, `|St| ≤ Btn/Btd` (for ANY Gaussian
  rational `St`; in the application the twisted root sum at the mesh point), `h` a nonnegative
  real with `|h| ≤ A/E` give `positivityStage c q J k kp h stepNum stepDen i x`;
* `stage_weaken`: `positivityStage` is monotone in the bound, `Gn/Gd ≤ Gn′/Gd′`;
* `stage_of_model`: the same from the conclusion format of `headed_centre_upper`
  (`upper (re rootSum Ru z) (re rootSum Rt z) Num Den`), the bound of `rootSum Rt z` and the two
  equations `eRu`, `ez`;
* `mesh_step_positive`: the step `radiusPoint 1 S` of the mesh is a nonnegative real;
* `rowCeiling Num Den Btn Btd = ⌊(Num·Btd + Btn·Den)/(Den·Btd)⌋ + 1` with `row_ceiling_bound`:
  `G₀ ≤ rowCeiling`;
* `stage_on_mesh`: for the step `h = radiusPoint 1 S` of the mesh (`A/E = 1/S`) and any `Gn` with
  `G₀ ≤ Gn`, i.e. `Num·Btd + Btn·Den ≤ Gn·(Den·Btd)`:
  `positivityStage c q J k kp (radiusPoint 1 S) Gn S i x`, the form `Gn/S` of the bound asked by
  `RealSegmentCut.real_segment_margin_explicit`;
* `stage_on_mesh_model`: `stage_on_mesh` from the conclusion format of `headed_centre_upper`.

Not proved here (explicit hypotheses): the one-sided bound `up` and the bound `twisted` of the
comparison value at the mesh point, the two equations `eRu`, `ez`, positivity of the
denominators, and `1 ≤ S`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open RationalValueBounds (upper upper_congr upper_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents)
open GaussianRationalHorner (qzero qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (positive positive_from_representation)
open FarRightConcat (root_sum_congr)
open FarRightSums (untwistedRoots)
open RealSegmentMargin (positivityStage)
open PositivityBoundAbstract (step_upper)
open PositivityBoundStep (stepNum stepDen)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### One mesh point, a general step -/

/-- **The positivity stage from the two bounds at the mesh point**:
`re Σ_u(c(i, x)) ≤ re St + Num/Den` and `|St| ≤ Btn/Btd` give
`Re (h·Σ_u(c(i, x))) ≤ (A/E)·(Btn/Btd + Num/Den)` for a nonnegative real `h`, `|h| ≤ A/E`. -/
theorem stage_of_bounds (c : PTm 2) (q J k kp h St Num Den Btn Btd A E i x : PTm n)
    (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (up : Γ ⊢[PRAAx] upper
      (fstT (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
        (inst2 c i x)))
      (fstT St) Num Den)
    (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] positivityStage c q J k kp h (stepNum Num Den Btn Btd A) (stepDen Den Btd E) i x :=
  step_upper h _ St Num Den Btn Btd A E hBt hE hpos hh up twisted

/-- **The positivity stage is monotone in the bound.** -/
theorem stage_weaken (c : PTm 2) (q J k kp h Gn Gd Gn' Gd' i x : PTm n)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le (Gn*Gd') (Gn'*Gd))
    (st : Γ ⊢[PRAAx] positivityStage c q J k kp h Gn Gd i x) :
    Γ ⊢[PRAAx] positivityStage c q J k kp h Gn' Gd' i x :=
  upper_mono _ _ Gn Gd Gn' Gd' hGd st hG

/-- **The positivity stage from the one-sided bound of the model at the last centre of a
continuation that ends at the mesh point.** `up` is the conclusion format of
`PositivityBoundHeaded.headed_centre_upper` (`Ru`, `Rt` the two lists of the model, `z` the last
centre); the two are in the same chart coordinate, and the identification is the two equations
`eRu`, `ez`. -/
theorem stage_of_model (c : PTm 2) (q J k kp h Ru Rt z Num Den Btn Btd A E i x : PTm n)
    (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 c i x)
    (up : Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) z)) (fstT (rootSum Rt (length Rt) z))
      Num Den)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Btn Btd) :
    Γ ⊢[PRAAx] positivityStage c q J k kp h (stepNum Num Den Btn Btd A) (stepDen Den Btd E) i x :=
  stage_of_bounds c q J k kp h (rootSum Rt (length Rt) z) Num Den Btn Btd A E i x hBt hE hpos hh
    (upper_congr (congrFst (root_sum_congr eRu (congrFst eRu) ez)) (.eqRefl _) (.eqRefl _)
      (.eqRefl _) up)
    twisted

/-! ### The step of the mesh -/

/-- **The step `1/S` of the mesh is a nonnegative real.** -/
theorem mesh_step_positive (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] positive (radiusPoint one S) :=
  positive_from_representation _ one S (ofGaussian_canonical _ _ hS) hS (radius_represents one S hS)

/-- `⌊(Num·Btd + Btn·Den)/(Den·Btd)⌋ + 1`: an integer above the row constant
`G₀ = Btn/Btd + Num/Den`. -/
def rowCeiling (Num Den Btn Btd : PTm n) : PTm n := succ (quo (Num*Btd+Btn*Den) (Den*Btd))

ipra_subst rowCeiling

/-- `G₀ ≤ rowCeiling`, cleared: `Num·Btd + Btn·Den ≤ rowCeiling·(Den·Btd)`. -/
theorem row_ceiling_bound (Num Den Btn Btd : PTm n) (hDen : Γ ⊢[PRAAx] le one Den)
    (hBt : Γ ⊢[PRAAx] le one Btd) :
    Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (rowCeiling Num Den Btn Btd*(Den*Btd)) :=
  le_congr (.eqRefl _) (mul_comm _ _)
    (le_of_lt (Division.lt_mul_succ_quo (x := Num*Btd+Btn*Den)
      (Common.pos_of_one_le (Common.one_le_mul _ _ hDen hBt))))

/-- **The positivity stage on the mesh, in the form `Gn/S`**: for the step `radiusPoint 1 S` and
any natural `Gn ≥ G₀ = Btn/Btd + Num/Den`. -/
theorem stage_on_mesh (c : PTm 2) (q J k kp St Num Den Btn Btd S Gn i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (Gn*(Den*Btd)))
    (up : Γ ⊢[PRAAx] upper
      (fstT (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
        (inst2 c i x)))
      (fstT St) Num Den)
    (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] positivityStage c q J k kp (radiusPoint one S) Gn S i x :=
  stage_weaken c q J k kp (radiusPoint one S) (stepNum Num Den Btn Btd one) (stepDen Den Btd S)
    Gn S i x (Common.one_le_mul _ _ (Common.one_le_mul _ _ hDen hBt) hS)
    (by ipra_le 𝔞 S * sl hG)
    (stage_of_bounds c q J k kp (radiusPoint one S) St Num Den Btn Btd one S i x hBt hS
      (mesh_step_positive S hS) (radius_bounded one S hS) up twisted)

/-- **The positivity stage on the mesh from the one-sided bound of the model** at the last centre
`z ≐ c(i, x)` of a continuation that ends at the mesh point. -/
theorem stage_on_mesh_model (c : PTm 2) (q J k kp Ru Rt z Num Den Btn Btd S Gn i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (Gn*(Den*Btd)))
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 c i x)
    (up : Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) z)) (fstT (rootSum Rt (length Rt) z))
      Num Den)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Btn Btd) :
    Γ ⊢[PRAAx] positivityStage c q J k kp (radiusPoint one S) Gn S i x :=
  stage_on_mesh c q J k kp (rootSum Rt (length Rt) z) Num Den Btn Btd S Gn i x hS hDen hBt hG
    (upper_congr (congrFst (root_sum_congr eRu (congrFst eRu) ez)) (.eqRefl _) (.eqRefl _)
      (.eqRefl _) up)
    twisted

#print axioms stage_of_bounds
#print axioms stage_weaken
#print axioms stage_of_model
#print axioms mesh_step_positive
#print axioms row_ceiling_bound
#print axioms stage_on_mesh
#print axioms stage_on_mesh_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityStage
