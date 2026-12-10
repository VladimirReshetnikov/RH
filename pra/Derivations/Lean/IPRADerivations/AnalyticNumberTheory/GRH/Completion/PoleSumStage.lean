import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinPath

/-!
# The germs of the model with its poles displayed, in the format of the germ inputs of the continuation

Notation of `PoleSumChart`: `polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` is the Taylor table of degree
`d` of `polarModel` (the reference model `Ψ` as a weighted pole sum, with poles at the roots, at
`β` and at `s = 0`, and none at `s = 1`) about the centre `c`, in the chart variable `ζ` with
`z = c + μ·ζ`; `A = (N_t + N_u + 2)·M·2F` (`polarRadius`), `C = (N_t + N_u + 2)·M·3F` (`polarCap`).

* `polarProgram K rb q0 r0 Ru Wu Rt Wt μ c Dg`, with `polar_program_at`: the family of the charts
  along a path of centres `c(t,x)` with the step vector `μ(x)`, in the variables
  `(stage, demand, datum)`;
* `polar_radius_cap`: the cap of a chart on `|ζ| ≤ ρ` with denominator one, for every `Aq ≥ C`, if
  `(U/V)·ρ ≤ e/(2F)`, `|μ| ≤ U/V`;
* `pathSteps μ c T x`: the step `c(t,x) + μ/2 ≐ c(t+1,x)` at every stage `t < T`; `join_steps`: it
  holds for the stage path of the continuation, `c = ModelJoinPath.joinCentre g r0`,
  `μ = joinScale g`, from the room `T·u·w ≤ j_k·2v'` of the kernel exponent;
* `polarStageBody`: the hypotheses on the path at one stage `t`, for the demand `k` of the stage
  `t+1` and `p = D(t,k,x)`: the separations (`polarApart`) of `c(t,x)` and `c(t+1,x)`,
  `C ≤ cap(t,x)`, and for the degrees `d` of `(t,p)` and `d'` of `(t+1,k)`:
  `A·2^(k+3) ≤ e·2^(d+1)`, `A·2^(k+3) ≤ e·J^(d'+1)`. There is no condition `1 ≤ d` and no cap of a
  polynomial part: the model has none;
* `polar_wide_stage`: `polarStageBody`, the step and the global hypotheses give
  `WideCapAssembly.wideGermInputs (polarProgram …) cap D t k x`;
* `polarPathInputs`, `polar_wide_on_schedule`: the same at every stage `0 < t < T` of the backward
  schedule, in the form of the hypothesis `germsPos` of the continuation;
* `polar_final_germ`: at a last centre `c(T,x)` with the separations, the length, the canonical
  coefficients and the cap `B` on `|ζ| ≤ 4` of the chart, if `C ≤ B·e`.

Nothing forbids a centre near `s = 1`: `polarApart` asks the separation from the roots, from `β` and
from `s = 0` only.

Not proved here (named hypotheses): `1 ≤ e, F, V`, the bounds `polarBounds` (`|Wt_i|, |Wu_i|, |K|,
|q0| ≤ M`), `|μ| ≤ U/V`, `(U/V)·32 ≤ e/(2F)`, `2 ≤ J`, `(U/V)·(1/8) ≤ e/(J·F)`; the steps
`pathSteps` (discharged by `join_steps` on the stage path); at every stage, everything listed in
`polarStageBody`; at the last centre the separations and `C ≤ B·e`. The germs are those of
`polarModel`, without the anchor factor `2^(−ν)·2^(rs)` of the continuation: see `PoleSumFactor`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (onStage on_stage disk_cap_mono)
open ModelJoinStage (reach_chain reach_final)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ModelJoinPath (joinCentre joinScale join_step)
open WideCapAssembly (wideGermInputs)
open PoleSumChart (polarApart polarBounds subst_polarBounds polarRadius polarCap polarChart
  subst_polarChart polar_chart_length polar_chart_canonical polar_chart_cap polar_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The program -/

/-- **The charts along a path**, in the variables `(stage, demand, datum)`: the model data are read
at the datum, the centre at the stage and the datum, the degree is the program `Dg`. -/
def polarProgram (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dg : PTm 3) : PTm 3 :=
  polarChart (onDatum K) (onDatum rb) (onDatum q0) (onDatum r0) (onDatum Ru) (onDatum Wu)
    (onDatum Rt) (onDatum Wt) (onStage c) (onDatum μ) Dg

theorem polar_program_at (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dg : PTm 3)
    (t p x : PTm n) :
    inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c Dg) t p x =
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 c t x) (inst1 μ x) (inst3 Dg t p x) := by
  simp only [polarProgram, inst3, subst_polarChart]
  simp only [← inst3.eq_1, on_datum, on_stage]

/-! ### Caps with denominator one -/

/-- **The cap of a chart on `|ζ| ≤ ρ`, with denominator one.** -/
theorem polar_radius_cap (K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*one)))
    (hA : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) Aq) :
    Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ρ one Aq one :=
  disk_cap_mono _ _ _ (polarCap Ru Rt F M) e Aq one he (le_refl one)
    (le_trans (mul_le_mul_right one hA) (mul_le_mul_left Aq he))
    (polar_chart_cap K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ one he hF hV (le_refl one) far bnd hμ
      reach)

/-- **The cap `B` of a chart on `|ζ| ≤ ρ`, with denominator one**, if `C ≤ B·e`. -/
theorem polar_final_cap (K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ B : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*one)))
    (hB : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) (B*e)) :
    Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ρ one B one :=
  disk_cap_mono _ _ _ (polarCap Ru Rt F M) e B one he (le_refl one)
    (le_congr (Common.mul_one_right' _) (.eqRefl _) hB)
    (polar_chart_cap K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ one he hF hV (le_refl one) far bnd hμ
      reach)

/-! ### The steps of the path -/

/-- `c(t,x) + μ/2 ≐ c(t+1,x)` at every stage `t < T`. -/
def pathSteps (μ : PTm 1) (c : PTm 2) (T x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    (qadd (inst2 c (var 0) (Syn.shift x)) (qmul (inst1 μ (Syn.shift x)) LogDerivGermOverlap.half) ≐
      inst2 c (succ (var 0)) (Syn.shift x)))

/-- **The stage path of the continuation has the steps**, from the room `T·u·w ≤ j_k·2v'` of the
kernel exponent (`SlackScheduleStage.kernelRoom g T x`). -/
theorem join_steps (g : Grid) (r0 : PTm 1) (T x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (room : Γ ⊢[PRAAx] le (T*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx] pathSteps (joinScale g) (joinCentre g r0) T x := by
  unfold pathSteps
  ipra_enter [hlt] with [hw, hv, room] using [subst_scalarAt]
  have hle : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift T) := hlt
  exact join_step g r0 (var 0) (Syn.shift x) hw hv (le_trans (mul_le_mul_right _ hle) room)

/-! ### One stage -/

/-- The hypotheses on the path at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: separations of the two centres, the cap program, the degree of the stage `t` with
the factor `1/2` per degree, and the degree of the stage `t+1` with the factor `1/J`. -/
def polarStageBody (rb r0 Ru Rt : PTm 1) (c cap : PTm 2) (D : PR 3) (e F M J t k x : PTm n) :
    Fm PTm n :=
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 c t x) e F ⋏
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 c (succ t) x) e F ⋏
  le (polarCap (inst1 Ru x) (inst1 Rt x) F M) (inst2 cap t x) ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
    (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
    (e*pw J (succ (inst3 degreeProgram (succ t) k x)))

/-- **The wide germ inputs of the charts at one stage.** -/
theorem polar_wide_stage (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (c cap : PTm 2) (D : PR 3)
    (e F M U V J t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hstep : Γ ⊢[PRAAx] qadd (inst2 c t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 c (succ t) x)
    (body : Γ ⊢[PRAAx] polarStageBody rb r0 Ru Rt c cap D e F M J t k x) :
    Γ ⊢[PRAAx] wideGermInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) cap D t k x := by
  have far := body.andE₁
  have far' := body.andE₂.andE₁
  have hA := body.andE₂.andE₂.andE₁
  have prec := body.andE₂.andE₂.andE₂.andE₁
  have prec' := body.andE₂.andE₂.andE₂.andE₂
  have lC : Γ ⊢[PRAAx] length
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) t (ap3 D t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 D t k x) x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have lC' : Γ ⊢[PRAAx] length
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) (succ t) k x) ≐
      succ (inst3 degreeProgram (succ t) k x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have hcan : Γ ⊢[PRAAx] canonicalCoefficients
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) t (ap3 D t k x) x)
      (inst3 degreeProgram t (ap3 D t k x) x) (succ (inst3 degreeProgram t (ap3 D t k x) x)) := by
    rw [polar_program_at]
    exact polar_chart_canonical _ _ _ _ _ _ _ _ _ _ _ _
  have hcap : Γ ⊢[PRAAx] diskCap
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) t (ap3 D t k x) x)
      (num 32) one (inst2 cap t x) one := by
    rw [polar_program_at]
    exact polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V (num 32) _ he hF hV far bnd hμ reach hA
  have hov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) (succ t) k x)
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) t (ap3 D t k x) x) (k+two) := by
    rw [polar_program_at, polar_program_at]
    exact polar_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ e F M U V J (k+two) he hF hJ hV far far' bnd hstep
      hμ (reach_chain U V e F reach) reachJ prec prec'
  simp only [wideGermInputs]
  exact .andI lC (.andI hcan (.andI hcap (.andI lC' hov)))

/-! ### The positive stages of the schedule -/

/-- The hypotheses on the path at every stage `0 < t < T` of the backward schedule. -/
def polarPathInputs (rb r0 Ru Rt : PTm 1) (c cap : PTm 2) (D : PR 3) (e F M J T P x : PTm n) :
    Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    polarStageBody rb r0 Ru Rt c cap D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift J)
      (var 0) (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The wide germ inputs of the charts at the positive stages of the schedule.** -/
theorem polar_wide_on_schedule (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (c cap : PTm 2) (D : PR 3)
    (T P x e F M U V J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ c T x)
    (path : Γ ⊢[PRAAx] polarPathInputs rb r0 Ru Rt c cap D e F M J T P x) :
    Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶
      wideGermInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) cap D (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) := by
  unfold onSchedule
  ipra_enter [hlt, hpos] with [he, hF, hV, bnd, hμ, reach, hJ, reachJ] using [subst_bounded,
    subst_polarBounds, subst_inst1, PTm.subst_num]
  exact polar_wide_stage K rb q0 r0 Ru Wu Rt Wt μ c cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift U) (Syn.shift V) (Syn.shift J) (var 0) _ (Syn.shift x) he hF hV bnd hμ reach hJ reachJ
    (steps.allOpen.wk.wk.impE hlt) ((path.allOpen.wk.wk.impE hlt).impE hpos)

/-! ### The last stage -/

/-- **The germ of the last stage**: length, canonical coefficients and the cap `B` on `|ζ| ≤ 4`
of the chart at the centre `c(T,x)`. -/
theorem polar_final_germ (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (e F M U V B T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 c T x) e F)
    (hB : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) (B*e)) :
    Γ ⊢[PRAAx]
      (length (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) T P x) ≐
        succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) T P x)
        (inst3 degreeProgram T P x) (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ c degreeProgram) T P x) (num 4) one B one := by
  rw [polar_program_at]
  exact .andI (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (polar_chart_canonical _ _ _ _ _ _ _ _ _ _ _ _)
      (polar_final_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V (num 4) B he hF hV far bnd hμ
        (reach_final U V e F reach) hB))

#print axioms polar_wide_stage
#print axioms polar_wide_on_schedule
#print axioms polar_final_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumStage
