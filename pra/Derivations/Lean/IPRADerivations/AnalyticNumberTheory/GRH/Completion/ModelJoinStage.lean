import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinSharp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapAssembly

/-!
# The germs of the rational model in the format of the germ inputs of the continuation

Notation of `AgreementChainModel`: `modelProgram K rb κ f r0 Ru Rt m c Dg` is the family of the
model charts `ModelGermChart.modelChart` along a path of centres `c(t,x)`, with the step vector
`m(x)`, in the variables `(stage, demand, datum)`; `A = (N_u + N_t + M)·2F` (`modelRadius`) and
`N = (N_u + N_t + M)·3F + L·e` (`modelCap`); every centre is at distance at least `δ = e/F` from
every pole of the model.

The continuation asks more of a germ than the agreement chain does
(`WideCapAssembly.wideGermInputs`): the degree is the program `degreeProgram` (`d = ⌊p/5⌋ ∸ 1` at
the demand `p`), the coefficients are canonical, and the cap holds on the disk `|ζ| ≤ 32` of the
chart, with denominator one, against a cap program of `(stage, datum)`. In the plane this is the
disk of radius `32·|m|` about the centre, so the separation must satisfy `32·|m| ≤ δ/2`. The germ
of the stage `t+1` is read at the demand `k`, with the low degree `d' = ⌊k/5⌋ ∸ 1`, and must agree
within `2^(−(k+2))`: `AgreementChainModel.mixed_overlap` cannot give this (it needs
`A·2^(k+3) ≤ e·2^(d'+1)`); the change of centre is `ModelJoinSharp.sharp_overlap`, with the factor
`1/J` per degree on the inner disk.

* `reach_chain`, `reach_final`: `(U/V)·32 ≤ e/(2F)` gives `(U/V)·(3/4) ≤ e/(2F)` and
  `(U/V)·4 ≤ e/(2F)`; `reach_small`, `two_le_small`: it gives `(U/V)·(1/8) ≤ e/(J·F)` for
  `J = 512`, and `2 ≤ 512`;
* `model_wide_cap`: the cap of a model chart on `|ζ| ≤ 32` with denominator one, for every
  `Aq ≥ N`, if `(U/V)·32 ≤ e/(2F)`, `|m| ≤ U/V`;
* `wideStageBody`: the hypotheses on the path at one stage `t`, for the demand `k` of the stage
  `t+1` and `p = D(t,k,x)`: the separations of `c(t,x)` and `c(t+1,x)`, the step
  `c(t,x) + m/2 ≐ c(t+1,x)`, the cap `L` of the polynomial part about `c(t,x)`, `N ≤ cap(t,x)`,
  and for the degrees `d` of `(t,p)` and `d'` of `(t+1,k)`: `1 ≤ d`, `A·2^(k+3) ≤ e·2^(d+1)`,
  `1 ≤ d'`, `A·2^(k+3) ≤ e·J^(d'+1)`;
* `model_wide_stage`: `wideStageBody` and the global hypotheses give
  `wideGermInputs (modelProgram …) cap D t k x`;
* `widePathInputs`, `model_wide_on_schedule`: the same at every stage `0 < t < T` of the backward
  schedule, in the form of the hypothesis `germsPos` of the continuation;
* `model_final_germ`: at a last centre `c(T,x)` with the separations, the length, the canonical
  coefficients and the cap `B` on `|ζ| ≤ 4` of the model chart, if `N ≤ B·e`.

Not proved here (named hypotheses): `1 ≤ e, F, V`, `|residue| ≤ M`, `|m| ≤ U/V`,
`(U/V)·32 ≤ e/(2F)`, `2 ≤ J`, `(U/V)·(1/8) ≤ e/(J·F)`; at every stage, everything listed in
`wideStageBody`; at the last centre the separations, the cap of the polynomial part, `1 ≤ d` and
`N ≤ B·e`. The germs are those of `ModelGermWeighted.weightedSum`, i.e. of `φ·s(s − 1)·Ψ(s)`:
nothing here relates them to a window.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded subst_bounded)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ChartDictionaryAffine (centreCap)
open WeightedContourTables (polyTable)
open WeightedContourNode (residue subst_residue)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open ModelGermChart (modelChart model_chart_length model_chart_canonical model_chart_cap)
open AgreementChainModel (centreApart modelCap modelRadius modelProgram model_program_at disk_cap_mono)
open ModelJoinSharp (sharp_overlap)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The reach -/

/-- `(U/V)·32 ≤ e/(2F)` gives the reach `(U/V)·(3/4) ≤ e/(2F)` of the agreement chain. -/
theorem reach_chain (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)) :=
  le_trans (le_of_eq_add (d := U*num 29*(two*F)) (by ipra_ring))
    (le_trans reach (le_of_eq_add (d := e*(V*num 3)) (by ipra_ring)))

/-- `(U/V)·32 ≤ e/(2F)` gives the reach `(U/V)·4 ≤ e/(2F)` of the last germ. -/
theorem reach_final (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 4*(two*F)) (e*(V*one)) :=
  le_trans (le_of_eq_add (d := U*num 28*(two*F)) (by ipra_ring)) reach

/-- `(U/V)·32 ≤ e/(2F)` gives the reach `(U/V)·(1/8) ≤ e/(J·F)` of the inner disk for `J = 512`. -/
theorem reach_small (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*(num 512*F)) (e*(V*num 8)) :=
  le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 8) reach)

/-- `2 ≤ 512`. -/
theorem two_le_small : Γ ⊢[PRAAx] le two (num 512 : PTm n) :=
  le_of_eq_add (d := num 510) (by ipra_ring)

/-! ### Caps -/

/-- **The cap of a model chart on `|ζ| ≤ 32`, with denominator one.** -/
theorem model_wide_cap (K rb κ f r0 Ru Rt c m d e F M L U V Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq) :
    Γ ⊢[PRAAx] diskCap (modelChart K rb κ f r0 Ru Rt c m d) (num 32) one Aq one :=
  disk_cap_mono _ _ _ (modelCap Ru Rt e F M L) e Aq one he (le_refl one)
    (le_trans (mul_le_mul_right one hA) (mul_le_mul_left Aq he))
    (model_chart_cap K rb κ f r0 Ru Rt c m d e F M L U V (num 32) one he hF hd hV (le_refl one)
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ hres capP hm reach)

/-- **The cap `B` of a model chart on `|ζ| ≤ 4`, with denominator one**, if `N ≤ B·e`. -/
theorem model_final_cap (K rb κ f r0 Ru Rt c m d e F M L U V B : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hB : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) (B*e)) :
    Γ ⊢[PRAAx] diskCap (modelChart K rb κ f r0 Ru Rt c m d) (num 4) one B one :=
  disk_cap_mono _ _ _ (modelCap Ru Rt e F M L) e B one he (le_refl one)
    (le_congr (Common.mul_one_right' _) (.eqRefl _) hB)
    (model_chart_cap K rb κ f r0 Ru Rt c m d e F M L U V (num 4) one he hF hd hV (le_refl one)
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ hres capP hm (reach_final U V e F reach))

/-! ### One stage -/

/-- The hypotheses on the path at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: separations of the two centres, the step, the cap of the polynomial part, the cap
program, the degree of the stage `t` with the factor `1/2` per degree, and the degree of the stage
`t+1` with the factor `1/J`. -/
def wideStageBody (K rb κ f r0 Ru Rt m : PTm 1) (c cap : PTm 2) (D : PR 3)
    (e F M L J t k x : PTm n) : Fm PTm n :=
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c t x) e F ⋏
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c (succ t) x) e F ⋏
  (qadd (inst2 c t x) (qmul (inst1 m x) LogDerivGermOverlap.half) ≐ inst2 c (succ t) x) ⋏
  centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x)) (inst2 c t x)
    e (two*F) L one ⋏
  le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (inst2 cap t x) ⋏
  (le one (inst3 degreeProgram t (ap3 D t k x) x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))) ⋏
  (le one (inst3 degreeProgram (succ t) k x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*pw J (succ (inst3 degreeProgram (succ t) k x))))

/-- **The wide germ inputs of the model charts at one stage.** -/
theorem model_wide_stage (K rb κ f r0 Ru Rt m : PTm 1) (c cap : PTm 2) (D : PR 3)
    (e F M L U V J t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (body : Γ ⊢[PRAAx] wideStageBody K rb κ f r0 Ru Rt m c cap D e F M L J t k x) :
    Γ ⊢[PRAAx] wideGermInputs (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) cap D t k x := by
  have far := body.andE₁
  have far' := body.andE₂.andE₁
  have hstep := body.andE₂.andE₂.andE₁
  have capP := body.andE₂.andE₂.andE₂.andE₁
  have hA := body.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg := body.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg' := body.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have lC : Γ ⊢[PRAAx] length
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) t (ap3 D t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 D t k x) x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have lC' : Γ ⊢[PRAAx] length
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) (succ t) k x) ≐
      succ (inst3 degreeProgram (succ t) k x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have hcan : Γ ⊢[PRAAx] canonicalCoefficients
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) t (ap3 D t k x) x)
      (inst3 degreeProgram t (ap3 D t k x) x) (succ (inst3 degreeProgram t (ap3 D t k x) x)) := by
    rw [model_program_at]
    exact model_chart_canonical _ _ _ _ _ _ _ _ _ _ _
  have hcap : Γ ⊢[PRAAx] diskCap
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) t (ap3 D t k x) x)
      (num 32) one (inst2 cap t x) one := by
    rw [model_program_at]
    exact model_wide_cap _ _ _ _ _ _ _ _ _ _ e F M L U V _ he hF deg.andE₁ hV far hres capP hm reach hA
  have hov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) (succ t) k x)
      (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) t (ap3 D t k x) x) (k+two) := by
    rw [model_program_at, model_program_at]
    exact sharp_overlap _ _ _ _ _ _ _ _ _ _ _ _ e F M U V J (k+two) he hF hJ deg.andE₁ deg'.andE₁ hV
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ far'.andE₁ far'.andE₂.andE₁ far'.andE₂.andE₂ hres hstep
      hm (reach_chain U V e F reach) reachJ deg.andE₂ deg'.andE₂
  simp only [wideGermInputs]
  exact .andI lC (.andI hcan (.andI hcap (.andI lC' hov)))

/-! ### The positive stages of the schedule -/

/-- The hypotheses on the path at every stage `0 < t < T` of the backward schedule. -/
def widePathInputs (K rb κ f r0 Ru Rt m : PTm 1) (c cap : PTm 2) (D : PR 3)
    (e F M L J T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    wideStageBody K rb κ f r0 Ru Rt m c cap D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift L)
      (Syn.shift J) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The wide germ inputs of the model charts at the positive stages of the schedule.** -/
theorem model_wide_on_schedule (K rb κ f r0 Ru Rt m : PTm 1) (c cap : PTm 2) (D : PR 3)
    (T P x e F M L U V J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (path : Γ ⊢[PRAAx] widePathInputs K rb κ f r0 Ru Rt m c cap D e F M L J T P x) :
    Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶
      wideGermInputs (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) cap D (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) := by
  unfold onSchedule
  ipra_enter [hlt, hpos] with [he, hF, hV, hres, hm, reach, hJ, reachJ] using [subst_bounded,
    subst_residue, subst_inst1, PTm.subst_num]
  exact model_wide_stage K rb κ f r0 Ru Rt m c cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift L) (Syn.shift U) (Syn.shift V) (Syn.shift J) (var 0) _ (Syn.shift x) he hF hV hres hm
    reach hJ reachJ ((path.allOpen.wk.wk.impE hlt).impE hpos)

/-! ### The last stage -/

/-- **The germ of the last stage**: length, canonical coefficients and the cap `B` on `|ζ| ≤ 4`
of the model chart at the centre `c(T,x)`. -/
theorem model_final_germ (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (e F M L U V B T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (far : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c T x) e F)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 c T x) e (two*F) L one)
    (hd : Γ ⊢[PRAAx] le one (inst3 degreeProgram T P x))
    (hB : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (B*e)) :
    Γ ⊢[PRAAx]
      (length (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) T P x) ≐
        succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) T P x)
        (inst3 degreeProgram T P x) (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (modelProgram K rb κ f r0 Ru Rt m c degreeProgram) T P x) (num 4) one B one := by
  rw [model_program_at]
  exact .andI (model_chart_length _ _ _ _ _ _ _ _ _ _)
    (.andI (model_chart_canonical _ _ _ _ _ _ _ _ _ _ _)
      (model_final_cap _ _ _ _ _ _ _ _ _ _ e F M L U V B he hF hd hV far hres capP hm reach hB))

#print axioms model_wide_stage
#print axioms model_wide_on_schedule
#print axioms model_final_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinStage
