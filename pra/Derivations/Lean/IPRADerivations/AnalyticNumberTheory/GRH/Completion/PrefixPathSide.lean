import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrefixPathOverlap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapCircle

/-!
# The prefix charts as a base germ program: the base inputs of one stage

Notation of `UniformCapPrefix`, `PrefixPathOverlap`: `prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d` is
the low prefix of the degree `d` of the chart of the long degree `D` of the model without partial
fractions at `s = 0`. Notation of `HeadGermStage`: a base germ program `G` of
`(stage, demand, datum)` enters the headed model through `baseSide G D Ag b t k x`: the lengths of
`G(t,p,x)`, `G(t+1,k,x)` (`p = D(t,k,x)`), the caps `Ag` on `|ζ| ≤ 64`, and the change of centre
with the error `2^-(k+4+b)`.

* `prefixProgram K rb κ r0 Ru Wu Rt Wt μ c Dl Dg`, with `prefix_program_at`: the prefix charts
  along a path of centres `c(t,x)` with the step vector `μ(x)`; the long degree is the program
  `Dl` and the degree of the continuation is the program `Dg`, both of `(stage, demand, datum)`;
* `prefixSide`: the hypotheses at one stage (table below);
* `prefix_base_side`: **`baseSide (prefixProgram … Dl degreeProgram) D Ag b t k x`** from
  `prefixSide`, the step and the global hypotheses;
* `prefix_side_of_data`: `prefixSide` with `Bn/Bd = pointNum/pointDen` (`UniformCapPoint`) from
  `UniformCapCircle.circleData` at the two centres in the place of the two `modelCircle`.

## The conjuncts of `prefixSide`

`d = degree(t,p,x)`, `d' = degree(t+1,k,x)`, `D = Dl(t,p,x)`, `D' = Dl(t+1,k,x)`, `E = k + 4 + b`,
`N = chartErrNum Ru Rt · e F e₀ F₀ M` (`UniformCapChart`: it contains the lengths `N_t`, `N_u` of
the root lists, the bound `M` of the weights and its degree argument linearly).

| # | conjunct | direction | list length |
|---|----------|-----------|-------------|
| 1 | `polarApart` of `c(t,x)`: distance `e/F` from the roots, `rb`, `r0` | separation (lower bound of distances) | quantified over the entries, no length in a constant |
| 2 | `polarApart` of `c(t+1,x)` | the same | the same |
| 3 | `|c(t,x) − r0| ≥ e₀/F₀` | lower bound of a distance | no |
| 4 | `|c(t+1,x) − r0| ≥ e₀/F₀` | lower bound of a distance | no |
| 5 | `modelCircle … c(t,x) μ r Bn Bd`: `|model| ≤ Bn/Bd` on `|ζ| = r` | upper bound of the model | no (given `Bn`, `Bd`) |
| 6 | `modelCircle … c(t+1,x) μ r Bn Bd` | upper bound of the model | no |
| 7 | `Bn + Bd ≤ A·Bd` | lower bound on `A` | no |
| 8 | `d ≤ D` | lower bound on `D` | no |
| 9 | `d' ≤ D'` | lower bound on `D'` | no |
| 10 | `N(D)·2^(d+1) ≤ e·e₀·2^(D+1)` | lower bound on `D` | **yes** |
| 11 | `N(D')·J^(d'+1) ≤ e·e₀·2^(D'+1)` | lower bound on `D'` | **yes** |
| 12 | `(1 + 2·A)·2^(E+1) ≤ 2^(d+1)` | lower bound on `d` (upper bound on `A·2^E`) | no |
| 13 | `(1 + 2·A)·2^(E+1) ≤ J^(d'+1)` | lower bound on `J^(d'+1)` (upper bound on `A·2^E`) | no |

Against `ZeroFreeModelStage.zeroFreeSide`: `polarCap ≤ AR`, `2(A0 + AR) ≤ 2^kb`, the four precision
relations (`polarRadius·2^(E+kb+3) ≤ e·2^(d+1)`, `… ≤ e·J^(d'+1)`, `M·2F₀·2^(E+kb+3) ≤ e₀·2^(d+1)`,
`… ≤ e₀·J^(d'+1)`) and the two truncation guards are absent; 5–13 are new. The lengths of the root
lists occur in 10, 11 only.

## Global hypotheses of `prefix_base_side` (none proved here)

`1 ≤ e, F, e₀, F₀, V, Bd`; `2 ≤ J`; `128 ≤ r`; `J ≤ 8·r`;
`bnd : zeroFreeBounds K κ Ru Wu Rt Wt M`; `|μ| ≤ U/V`;
`(U/V)·2r ≤ e/(2F)`, `(U/V)·2r ≤ e₀/(2F₀)` (the two reaches: with `r = 128` they are
`(U/V)·256 ≤ e/(2F)`, `(U/V)·256 ≤ e₀/(2F₀)`, twice the reaches of `zero_free_base_side`);
`4·A ≤ Ag`; the step `c(t+1,x) = c(t,x) + μ/2`.

Upper bounds on parameters: `J ≤ 8·r`; `r` through the two reaches; `A·2^E` through 12, 13. None
contains a list length. The radius `r ≥ 128` is forced by the caps on `|ζ| ≤ 64` of `baseSide`
(the Cauchy estimate caps the prefix on `|ζ| ≤ r/2`); the change of centre alone needs `r ≥ 2`
(`PrefixPathOverlap.prefix_overlap`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open ActualScheduleClock (degreeProgram)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (onStage on_stage)
open PoleSumChart (polarApart)
open HeadGermStage (baseSide)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds)
open UniformCapPoint (pointNum pointDen)
open UniformCapChart (modelCircle chartErrNum)
open UniformCapCircle (circleData model_circle_of_data)
open UniformCapPrefix (prefixChart subst_prefixChart prefix_chart_length)
open PrefixPathOverlap (prefix_disk_cap prefix_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The program -/

/-- **The prefix charts along a path**, in the variables `(stage, demand, datum)`: the model data
are read at the datum, the centre at the stage and the datum; the long degree is the program `Dl`,
the degree of the prefix is the program `Dg`. -/
def prefixProgram (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dl Dg : PTm 3) : PTm 3 :=
  prefixChart (onDatum K) (onDatum rb) (onDatum κ) (onDatum r0) (onDatum Ru) (onDatum Wu)
    (onDatum Rt) (onDatum Wt) (onStage c) (onDatum μ) Dl Dg

theorem prefix_program_at (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dl Dg : PTm 3)
    (t p x : PTm n) :
    inst3 (prefixProgram K rb κ r0 Ru Wu Rt Wt μ c Dl Dg) t p x =
      prefixChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 c t x) (inst1 μ x) (inst3 Dl t p x) (inst3 Dg t p x) := by
  simp only [prefixProgram, inst3, subst_prefixChart]
  simp only [← inst3.eq_1, on_datum, on_stage]

/-! ### One stage -/

/-- The hypotheses on the path at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: the separations of the two centres, the model on the circles `|ζ| = r` of the two
charts, the cap relation, the lower bounds on the two long degrees (the only conjuncts that contain
the lengths of the root lists) and the two precision relations at the precision `k + 4 + b`. -/
def prefixSide (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3) (D : PR 3)
    (e F e₀ F₀ M r Bn Bd A J b t k x : PTm n) : Fm PTm n :=
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F ⋏
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (succ t) x) e F ⋏
  lower (qsub (inst2 ctr t x) (inst1 r0 x)) e₀ F₀ ⋏
  lower (qsub (inst2 ctr (succ t) x) (inst1 r0 x)) e₀ F₀ ⋏
  modelCircle (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
    (inst1 Rt x) (inst1 Wt x) (inst2 ctr t x) (inst1 μ x) r Bn Bd ⋏
  modelCircle (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
    (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ t) x) (inst1 μ x) r Bn Bd ⋏
  le (Bn+Bd) (A*Bd) ⋏
  le (inst3 degreeProgram t (ap3 D t k x) x) (inst3 Dl t (ap3 D t k x) x) ⋏
  le (inst3 degreeProgram (succ t) k x) (inst3 Dl (succ t) k x) ⋏
  le (chartErrNum (inst1 Ru x) (inst1 Rt x) (inst3 Dl t (ap3 D t k x) x) e F e₀ F₀ M*
      unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))
    ((e*e₀)*unit (succ (inst3 Dl t (ap3 D t k x) x))) ⋏
  le (chartErrNum (inst1 Ru x) (inst1 Rt x) (inst3 Dl (succ t) k x) e F e₀ F₀ M*
      pw J (succ (inst3 degreeProgram (succ t) k x)))
    ((e*e₀)*unit (succ (inst3 Dl (succ t) k x))) ⋏
  le ((one+A*succ one)*unit (succ (succ (succ (k+two)+b))))
    (unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le ((one+A*succ one)*unit (succ (succ (succ (k+two)+b))))
    (pw J (succ (inst3 degreeProgram (succ t) k x)))

/-- A guard with a factor at least one gives the guard without the factor. -/
theorem guard_plain (X Y Z : PTm n) (hY : Γ ⊢[PRAAx] le one Y) (h : Γ ⊢[PRAAx] le (X*Y) Z) :
    Γ ⊢[PRAAx] le X Z :=
  le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left X hY)) h

/-- **The base inputs of the prefix charts at one stage.** The lengths of the root lists occur in
the two guards of `prefixSide` only (lower bounds on the two long degrees); the cap `Ag ≥ 4·A`
contains none. -/
theorem prefix_base_side (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3) (D : PR 3)
    (e F e₀ F₀ M U V r Bn Bd A J Ag b t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] le (num 128) r) (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (hAg : Γ ⊢[PRAAx] le (A*succ one+A*succ one) Ag)
    (hstep : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x)
    (mdl : Γ ⊢[PRAAx] prefixSide K rb κ r0 Ru Wu Rt Wt μ ctr Dl D e F e₀ F₀ M r Bn Bd A J b t k x) :
    Γ ⊢[PRAAx] baseSide (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) D Ag b t k x := by
  have far := mdl.andE₁
  have far' := mdl.andE₂.andE₁
  have far0 := mdl.andE₂.andE₂.andE₁
  have far0' := mdl.andE₂.andE₂.andE₂.andE₁
  have model := mdl.andE₂.andE₂.andE₂.andE₂.andE₁
  have model' := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have rest := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hA := rest.andE₁
  have hd := rest.andE₂.andE₁
  have hd' := rest.andE₂.andE₂.andE₁
  have guard := rest.andE₂.andE₂.andE₂.andE₁
  have guard' := rest.andE₂.andE₂.andE₂.andE₂.andE₁
  have prec := rest.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have prec' := rest.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hr2 : Γ ⊢[PRAAx] le two r := le_trans (by ipra_le 126) hr
  have hr1 : Γ ⊢[PRAAx] le one r := le_trans Common.one_le_two hr2
  have hρ : Γ ⊢[PRAAx] le (two*num 64) (r*one) :=
    le_trans (by ipra_le 0 : Γ ⊢[PRAAx] le (two*num 64) (num 128))
      (le_congr (.eqRefl _) (Common.mul_one_right r).eqSymm hr)
  unfold baseSide
  simp only [prefix_program_at]
  exact .andI (prefix_chart_length _ _ _ _ _ _ _ _ _ _ _ _)
    (.andI (prefix_chart_length _ _ _ _ _ _ _ _ _ _ _ _)
      (.andI
        (prefix_disk_cap _ _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V r Bn Bd A (num 64) one Ag he hF
          he₀ hF₀ hV hr1 hBd hd far far0 bnd hμ reach reach₀
          (guard_plain _ _ _ (unit_positive _) guard) hA model (le_refl one) hρ hAg)
        (.andI
          (prefix_disk_cap _ _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V r Bn Bd A (num 64) one Ag he hF
            he₀ hF₀ hV hr1 hBd hd' far' far0' bnd hμ reach reach₀
            (guard_plain _ _ _ (pw_one_le (le_trans Common.one_le_two hJ) _) guard') hA model'
            (le_refl one) hρ hAg)
          (prefix_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V r Bn Bd A J
            (succ (succ (k+two)+b)) he hF he₀ hF₀ hV hBd hJ hr2 hJr hd hd' far far' far0 far0' bnd
            hstep hμ reach reach₀ guard guard' hA model model' prec prec'))))

/-! ### The side from the data of the circles -/

/-- **`prefixSide` with the bound `pointNum/pointDen` of `UniformCapPoint`**, from
`UniformCapCircle.circleData` at the two centres (the separations and the bounds of the two root
sums at every point of the two circles) in the place of the two `modelCircle`. The constants
`pointNum`, `pointDen` contain no list length. -/
theorem prefix_side_of_data (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3) (D : PR 3)
    (e F e₀ F₀ M r A J b t k x : PTm n)
    (f Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hUd : Γ ⊢[PRAAx] le one Ud) (hTd : Γ ⊢[PRAAx] le one Td)
    (hκ : Γ ⊢[PRAAx] inst1 κ x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] reducedFrom (inst1 Wu x) (inst1 Ru x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] reducedFrom (inst1 Wt x) (inst1 Rt x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hK : Γ ⊢[PRAAx] bounded (inst1 K x) Kn Kd) (hκb : Γ ⊢[PRAAx] bounded (inst1 κ x) kn kd)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr t x) e F)
    (far' : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ t) x) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr t x) (inst1 r0 x)) e₀ F₀)
    (far0' : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (succ t) x) (inst1 r0 x)) e₀ F₀)
    (data : Γ ⊢[PRAAx] circleData (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr t x) (inst1 μ x) r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td)
    (data' : Γ ⊢[PRAAx] circleData (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ t) x) (inst1 μ x) r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td)
    (hA : Γ ⊢[PRAAx] le (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td+
        pointDen Kd kd fl e0 e1 eb Ud Td) (A*pointDen Kd kd fl e0 e1 eb Ud Td))
    (hd : Γ ⊢[PRAAx] le (inst3 degreeProgram t (ap3 D t k x) x) (inst3 Dl t (ap3 D t k x) x))
    (hd' : Γ ⊢[PRAAx] le (inst3 degreeProgram (succ t) k x) (inst3 Dl (succ t) k x))
    (guard : Γ ⊢[PRAAx] le
      (chartErrNum (inst1 Ru x) (inst1 Rt x) (inst3 Dl t (ap3 D t k x) x) e F e₀ F₀ M*
        unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))
      ((e*e₀)*unit (succ (inst3 Dl t (ap3 D t k x) x))))
    (guard' : Γ ⊢[PRAAx] le
      (chartErrNum (inst1 Ru x) (inst1 Rt x) (inst3 Dl (succ t) k x) e F e₀ F₀ M*
        pw J (succ (inst3 degreeProgram (succ t) k x)))
      ((e*e₀)*unit (succ (inst3 Dl (succ t) k x))))
    (prec : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ (succ (succ (k+two)+b))))
      (unit (succ (inst3 degreeProgram t (ap3 D t k x) x))))
    (prec' : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ (succ (succ (k+two)+b))))
      (pw J (succ (inst3 degreeProgram (succ t) k x)))) :
    Γ ⊢[PRAAx] prefixSide K rb κ r0 Ru Wu Rt Wt μ ctr Dl D e F e₀ F₀ M r
      (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td) (pointDen Kd kd fl e0 e1 eb Ud Td)
      A J b t k x := by
  unfold prefixSide
  exact .andI far (.andI far' (.andI far0 (.andI far0'
    (.andI
      (model_circle_of_data _ _ _ f _ _ _ _ _ _ _ r e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud
        Tn Td he hF hKd hkd hfl hfv he0 hF0 he1 hF1 heb hFb hUd hTd hκ hWu hWt farU1 farT1 lf hK
        hκb data)
      (.andI
        (model_circle_of_data _ _ _ f _ _ _ _ _ _ _ r e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un
          Ud Tn Td he hF hKd hkd hfl hfv he0 hF0 he1 hF1 heb hFb hUd hTd hκ hWu hWt farU1 farT1 lf
          hK hκb data')
        (.andI hA (.andI hd (.andI hd' (.andI guard (.andI guard' (.andI prec prec')))))))))))

#print axioms prefix_base_side
#print axioms prefix_side_of_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathSide
