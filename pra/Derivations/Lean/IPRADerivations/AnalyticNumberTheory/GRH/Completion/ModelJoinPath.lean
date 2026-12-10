import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinStage
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The stage path of the continuation in the chart of the rational model

The stage `t` of the continuation on a base grid `g` (kernel exponent `j_k/w`, shift `u/v'`) reads
its germ in the chart variable `ζ` with

  `s = σ_t − (u/v')·ζ`,   `σ_t = a_t/b`,   `a_t = j_k·2v' ∸ t·u·w`,   `b = w·2v'`

(`ActualScheduleFamily.stageGrid`, `ChartDictionaryStages.familyNumerator`, `familyDenominator`):
the centres move to the left along the real axis, by `u/(2v')` per stage, and a positive real `ζ`
lies to the left of the centre. The rational model lives in the coordinate `z = s + r0`
(`WeightedContourTables`). The model chart `ModelGermChart.modelChart … c m d` has the chart
variable `ζ` at `z = c + m·ζ`, for an arbitrary Gaussian rational step vector `m`; the reflection
and the dilation of the stage chart are therefore the choice

  `c(t,x) = σ_t + r0` (`joinCentre g r0`),   `m(x) = −(u/v')` (`joinScale g`),

and no further change of chart is needed. Proved here, for arbitrary terms:

* `join_centre_at`, `join_scale_at`: the two programs at `(t,x)`;
* `join_scale_bound`: `|m| ≤ u/v'` from `1 ≤ v'`;
* `join_step`: `c(t,x) + m/2 ≐ c(t+1,x)` while the kernel exponent of the stage `t+1` is not
  truncated, `(t+1)·u·w ≤ j_k·2v'` (`ChartDictionaryStages.family_step`);
* `joinStageBody`: the hypotheses on the path at one stage, i.e. `ModelJoinStage.wideStageBody`
  without the step; `model_body_of_join`: with the step it is `wideStageBody` for the path
  `(joinCentre g r0, joinScale g)`;
* `joinPathInputs`, `wide_path_of_join`: at every stage `0 < t < T` of the backward schedule, from
  `kernelRoom g T x` (`T·u·w ≤ j_k·2v'`), the path hypotheses `ModelJoinStage.widePathInputs`.

Not proved here (named hypotheses): `1 ≤ w`, `1 ≤ v'`, the room `T·u·w ≤ j_k·2v'`; everything in
`joinStageBody`: the separations `e/F` of `σ_t + r0` and `σ_(t+1) + r0` from every entry of `Ru`,
`Rt` and from `rb`, the cap `L` of the polynomial part about `σ_t + r0`, `N ≤ cap(t,x)`, and for
the degrees `d` of the stage `t` and `d'` of the stage `t+1`: `1 ≤ d`, `A·2^(k+3) ≤ e·2^(d+1)`,
`1 ≤ d'`, `A·2^(k+3) ≤ e·J^(d'+1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul subst_qadd)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleClock (degreeProgram)
open ChartDictionaryAffine (centreCap stageCentre stageScale subst_stageCentre subst_stageScale
  stage_scale_bound)
open ChartDictionaryStages (familyNumerator familyDenominator family_step)
open WeightedContourTables (polyTable)
open AgreementChainModel (centreApart modelCap modelRadius)
open ModelJoinStage (wideStageBody widePathInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The path -/

/-- The centre of the stage `t` in the chart of the model: `σ_t + r0`, in the variables
`(stage, datum)`. -/
def joinCentre (g : Grid) (r0 : PTm 1) : PTm 2 :=
  qadd (stageCentre (familyNumerator g (var 0) (var 1)) (familyDenominator g (var 1)) zero)
    (inst1 r0 (var 1))

/-- The step vector `−(u/v')` of the stage charts, as a program of the datum. -/
def joinScale (g : Grid) : PTm 1 :=
  stageScale (scalarAt g.shiftNumerator (var 0)) (scalarAt g.shiftDenominator (var 0))

theorem join_centre_at (g : Grid) (r0 : PTm 1) (t x : PTm n) :
    inst2 (joinCentre g r0) t x =
      qadd (stageCentre (familyNumerator g t x) (familyDenominator g x) zero) (inst1 r0 x) := by
  simp [joinCentre, inst2, subst_qadd, subst_stageCentre, familyNumerator, familyDenominator,
    subst_scalarAt]

theorem join_scale_at (g : Grid) (x : PTm n) :
    inst1 (joinScale g) x =
      stageScale (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x) := by
  simp [joinScale, inst1, subst_stageScale, subst_scalarAt]

/-- `|m| ≤ u/v'`. -/
theorem join_scale_bound (g : Grid) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] bounded (inst1 (joinScale g) x) (scalarAt g.shiftNumerator x)
      (scalarAt g.shiftDenominator x) := by
  rw [join_scale_at]
  exact stage_scale_bound _ _ hv

private theorem shift_core (A r X : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd A r) X ≐ qadd (qadd A X) r := by ipra_gauss_eq

/-- **One step of the path**: `c(t,x) + m/2 ≐ c(t+1,x)`, while `(t+1)·u·w ≤ j_k·2v'`. -/
theorem join_step (g : Grid) (r0 : PTm 1) (t x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx] qadd (inst2 (joinCentre g r0) t x) (qmul (inst1 (joinScale g) x) LogDerivGermOverlap.half) ≐
      inst2 (joinCentre g r0) (succ t) x := by
  rw [join_centre_at, join_centre_at, join_scale_at]
  exact (shift_core _ _ _).eqTrans (qadd_congr (family_step g t x zero hw hv room) (.eqRefl _))

/-! ### One stage -/

/-- The hypotheses on the path `σ_t + r0` at the stage `t`, for the demand `k` of the stage `t+1`
and `p = D(t,k,x)`: the separations of the two centres, the cap of the polynomial part, the cap
program, and the two degrees. -/
def joinStageBody (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J t k x : PTm n) : Fm PTm n :=
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 (joinCentre g r0) t x) e F ⋏
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 (joinCentre g r0) (succ t) x) e F ⋏
  centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
    (inst2 (joinCentre g r0) t x) e (two*F) L one ⋏
  le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (inst2 cap t x) ⋏
  (le one (inst3 degreeProgram t (ap3 D t k x) x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))) ⋏
  (le one (inst3 degreeProgram (succ t) k x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*pw J (succ (inst3 degreeProgram (succ t) k x))))

/-- With the step of the path, `joinStageBody` is the stage body of the model germs. -/
theorem model_body_of_join (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J t k x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x)))
    (body : Γ ⊢[PRAAx] joinStageBody g K rb κ f r0 Ru Rt cap D e F M L J t k x) :
    Γ ⊢[PRAAx] wideStageBody K rb κ f r0 Ru Rt (joinScale g) (joinCentre g r0) cap D e F M L J t k x := by
  unfold wideStageBody
  exact .andI body.andE₁ (.andI body.andE₂.andE₁ (.andI (join_step g r0 t x hw hv room) body.andE₂.andE₂))

/-! ### The positive stages of the schedule -/

/-- The hypotheses on the path `σ_t + r0` at every stage `0 < t < T` of the backward schedule. -/
def joinPathInputs (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    joinStageBody g K rb κ f r0 Ru Rt cap D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift L)
      (Syn.shift J) (var 0) (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The path of the continuation supplies the path hypotheses of the model germs**, from the
room `T·u·w ≤ j_k·2v'` of the kernel exponent. -/
theorem wide_path_of_join (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J T P x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (room : Γ ⊢[PRAAx] le (T*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x)))
    (path : Γ ⊢[PRAAx] joinPathInputs g K rb κ f r0 Ru Rt cap D e F M L J T P x) :
    Γ ⊢[PRAAx] widePathInputs K rb κ f r0 Ru Rt (joinScale g) (joinCentre g r0) cap D e F M L J T P x := by
  unfold widePathInputs
  ipra_enter [hlt, hpos] with [hw, hv, room] using [subst_scalarAt]
  have hle : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift T) := hlt
  exact model_body_of_join g K rb κ f r0 Ru Rt cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift L) (Syn.shift J) (var 0) _ (Syn.shift x) hw hv
    (le_trans (mul_le_mul_right _ hle) room) ((path.allOpen.wk.wk.impE hlt).impE hpos)

#print axioms join_step
#print axioms model_body_of_join
#print axioms wide_path_of_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinPath
