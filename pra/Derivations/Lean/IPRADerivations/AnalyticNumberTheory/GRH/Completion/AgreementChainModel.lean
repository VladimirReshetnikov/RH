import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCharts
import IPRADerivations.Foundations.PowerTactics

/-!
# The model side of the agreement chain: germs of the rational model along a path of centres

Notation of `ModelGermChart`: `modelChart K rb κ f r0 Ru Rt c m d` is the Taylor table of degree
`d` of the weighted reference model `weightedSum` about the centre `c`, in the chart variable `ζ`
with `z = c + m·ζ` (`m` the step vector; the next centre is `c + m/2`). Write
`A = (N_u + N_t + M)·2F` (`modelRadius`) and `N = (N_u + N_t + M)·3F + L·e` (`modelCap`), where
`N_u`, `N_t` are the lengths of the root lists, `|residue| ≤ M`, `|polyTable| ≤ L` near the centre
and `δ = e/F` is the separation of the centre from the poles.

The chain of `WideTransformChain` reads its charts as programs in the variables
`(stage, demand, datum)`. Here the model data `K, rb, κ, f, r0, Ru, Rt, m` are programs of the
datum, the centre is a program `c` of the stage and the datum, and the degree is a program `Dg` of
`(stage, demand, datum)` shared with the other family of the chain:

* `modelProgram K rb κ f r0 Ru Rt m c Dg`, with `model_program_at`: at `(t, p, x)` it is
  `modelChart K(x) … (c(t,x)) (m(x)) (Dg(t,p,x))`;
* `disk_cap_mono`: a cap `A/D` on a disk is a cap `A'/D'` when `A·D' ≤ A'·D`;
* `model_cap_unit`: the cap of a model chart on `|ζ| ≤ 3/4` with denominator one, for every
  `Aq ≥ N`, if `(U/V)·(3/4) ≤ e/(2F)`, `|m| ≤ U/V`;
* `mixed_overlap`: the change of centre between model charts of different degrees `d'` (new
  centre) and `d` (old centre): `chartOverlap (modelChart … c' m d') (modelChart … c m d) k` if
  `c' = c + m/2`, both centres are separated, `(U/V)·(3/4) ≤ e/(2F)` and
  `A·2^(k+1) ≤ e·2^(d+1)`, `A·2^(k+1) ≤ e·2^(d'+1)`;
* `chartSide Q Dg Aq D t k x`: the inputs that one stage of the chain asks of one family `Q`, for
  the demand `k` of the stage `t+1` and `p = D(t,k,x)`: the lengths of `Q(t,p,x)` and
  `Q(t+1,k,x)`, the cap `|Q(t,p,x)| ≤ Aq(t,p,x)` on `|ζ| ≤ 3/4`, and
  `chartOverlap Q(t+1,k,x) Q(t,p,x) (k+2)`;
* `modelStageBody`: the hypotheses on the path at one stage: the separations `e/F` of the centres
  `c(t,x)` and `c(t+1,x)` from every entry of `Ru`, `Rt` and from `rb` (`centreApart`), the step
  `c(t,x) + m/2 ≐ c(t+1,x)`, the cap `L` of `polyTable` about `c(t,x)`, `N ≤ Aq(t,p,x)`, and for
  each of the two degrees `d = Dg(t,p,x)`, `d' = Dg(t+1,k,x)`: `1 ≤ d` and
  `A·2^(k+3) ≤ e·2^(d+1)`;
* `model_side_stage`: `modelStageBody` and the global hypotheses `1 ≤ e, F, V`, `|residue| ≤ M`,
  `|m| ≤ U/V`, `(U/V)·(3/4) ≤ e/(2F)` give `chartSide (modelProgram …) Dg Aq D t k x`;
* `pair_stage_of_sides`: the sides of two families and the clock
  `stepDemand (Aw + Aq) d k ≤ p` (`clockBody`) are the stage inputs
  `WideTransformChain.pairStageBody`.

Not proved here: everything listed in `modelStageBody` and the global hypotheses are hypotheses
(named arguments). The side of the other family (the window) and the clock are hypotheses of
`pair_stage_of_sides`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul subst_qadd subst_qmul)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open LogDerivGermOverlap (new_point_bound old_point_bound)
open ChartDictionaryAffine (chart_point_shift centreCap subst_centreCap)
open WeightedContourTables (polyTable subst_polyTable)
open WeightedContourNode (residue subst_residue)
open TubeMarksNodes (factorsApart subst_factorsApart)
open ModelGermPole (unit_succ)
open ModelGermWeighted (weightedSum)
open ModelGermChart (modelChart subst_modelChart model_chart_length model_chart_error
  model_chart_cap weighted_sum_congr)
open WideTransformPair (stepDemand)
open WideTransformChain (pairStageBody)
open WideTransformCharts (onDatum on_datum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Caps and chart points -/

/-- A cap `A/D` on a disk is a cap `A'/D'` when `A·D' ≤ A'·D`. -/
theorem disk_cap_mono (P R S A D A' D' : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hD' : Γ ⊢[PRAAx] le one D') (hle : Γ ⊢[PRAAx] le (A*D') (A'*D))
    (h : Γ ⊢[PRAAx] diskCap P R S A D) : Γ ⊢[PRAAx] diskCap P R S A' D' := by
  unfold diskCap
  ipra_enter [hz] with [hD, hD', hle, h] using [subst_diskCap]
  exact bounded_radius_mono _ _ _ _ _ hD hD' hle (disk_cap_at _ _ _ _ _ (var 0) h hz)

theorem four_positive : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_pos

private theorem sixteen_positive : Γ ⊢[PRAAx] le one (num 16 : PTm n) := by ipra_pos

/-- A point of the disk `|ζ| ≤ 10/16` is in the disk `|ζ| ≤ 3/4`. -/
theorem wide_of_overlap (ζ : PTm n) (h : Γ ⊢[PRAAx] bounded ζ (num 10) (num 16)) :
    Γ ⊢[PRAAx] bounded ζ (num 3) (num 4) :=
  bounded_radius_mono _ _ _ _ _ sixteen_positive four_positive (by ipra_le 8) h

/-- `(N_u + N_t + M)·2F`: the numerator of the error `A/(e·2^(d+1))` of a model germ of degree `d`. -/
abbrev modelRadius (Ru Rt F M : PTm n) : PTm n := (length Ru*(two*F)+length Rt*(two*F))+M*(two*F)

/-- `(N_u + N_t + M)·3F + L·e`: the numerator of the cap `N/e` of a model germ. -/
abbrev modelCap (Ru Rt e F M L : PTm n) : PTm n :=
  ((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)

/-- The centre `c` is at distance at least `e/F` from every entry of `Ru`, of `Rt` and from `rb`. -/
def centreApart (rb Ru Rt c e F : PTm n) : Fm PTm n :=
  factorsApart Ru c e F ⋏ factorsApart Rt c e F ⋏ lower (qsub c rb) e F

/-- **The cap of a model chart on `|ζ| ≤ 3/4`, with denominator one.** -/
theorem model_cap_unit (K rb κ f r0 Ru Rt c m d e F M L U V Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq) :
    Γ ⊢[PRAAx] diskCap (modelChart K rb κ f r0 Ru Rt c m d) (num 3) (num 4) Aq one :=
  disk_cap_mono _ _ _ (modelCap Ru Rt e F M L) e Aq one he (le_refl one)
    (le_trans (mul_le_mul_right one hA) (mul_le_mul_left Aq he))
    (model_chart_cap K rb κ f r0 Ru Rt c m d e F M L U V (num 3) (num 4) he hF hd hV four_positive
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ hres capP hm reach)

/-! ### The change of centre between charts of different degrees -/

/-- The change of centre at one chart point, for the degrees `d'` (new centre) and `d`. -/
theorem mixed_overlap_point (K rb κ f r0 Ru Rt c c' m d d' e F M U V k v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hd' : Γ ⊢[PRAAx] le one d') (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (prec : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d')))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (modelChart K rb κ f r0 Ru Rt c' m d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have hden' : Γ ⊢[PRAAx] le one (e*unit (succ d')) := positive_product _ _ he (unit_positive _)
  have hk := unit_positive (Γ := Γ) (succ k)
  have hz : Γ ⊢[PRAAx] qadd c' (qmul m (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c m v).eqSymm
  have new := model_chart_error K rb κ f r0 Ru Rt c' m d' e F M U V (num 3) (num 4) _ he hF hd' hV
    four_positive farU' farT' farB' hres hm reach (wide_of_overlap _ (new_point_bound v hv))
  have old := model_chart_error K rb κ f r0 Ru Rt c m d e F M U V (num 3) (num 4) _ he hF hd hV
    four_positive farU farT farB hres hm reach (wide_of_overlap _ (old_point_bound v hv))
  have new1 := distance_radius_mono _ _ _ _ one (unit (succ k)) hden' hk
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec') new
  have old1 := distance_radius_mono _ _ _ _ one (unit (succ k)) hden hk
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec) old
  have halves : Γ ⊢[PRAAx] le ((one+one)*unit k) (one*unit (succ k)) :=
    le_congr (show Γ ⊢[PRAAx] two*unit k ≐ (one+one)*unit k by ipra_ring)
      ((one_mul _).eqTrans (unit_succ k)).eqSymm (le_refl (two*unit k))
  exact distance_radius_mono _ _ (one+one) (unit (succ k)) one (unit k) hk (unit_positive k) halves
    (distance_triangle_same _ _ _ one one (unit (succ k)) hk
      (distance_symmetric _ _ _ _ hk new1)
      (distance_congr (weighted_sum_congr hz).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) old1))

/-- **The change of centre of the germs of the weighted model, for two degrees.** With
`A = (N_u + N_t + M)·2F`: if the next centre is `c' = c + m/2`, both centres are at distance at
least `e/F` from every pole, `|m| ≤ U/V` with `(U/V)·(3/4) ≤ e/(2F)`, and
`A·2^(k+1) ≤ e·2^(d+1)`, `A·2^(k+1) ≤ e·2^(d'+1)`, the model chart of degree `d'` at `c'` and the
model chart of degree `d` at `c` satisfy the change of centre with error `2^-k`. -/
theorem mixed_overlap (K rb κ f r0 Ru Rt c c' m d d' e F M U V k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hd' : Γ ⊢[PRAAx] le one d') (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (prec : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (modelChart K rb κ f r0 Ru Rt c' m d')
      (modelChart K rb κ f r0 Ru Rt c m d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hd, hd', hV, farU, farT, farB, farU', farT', farB', hres, hstep,
    hm, reach, prec, prec'] using [subst_length, subst_factorsApart, subst_lower, subst_qsub,
    subst_bounded, subst_residue, subst_modelChart, subst_qadd, subst_qmul,
    LogDerivGermOverlap.subst_half, PTm.subst_num, subst_unit, subst_radiusPoint]
  exact mixed_overlap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hd hd' hV farU farT
    farB farU' farT' farB' hres hstep hm reach prec prec' hv

/-! ### The model charts as a program of `(stage, demand, datum)` -/

/-- A program of the stage and the datum read in the variables `(stage, demand, datum)`. -/
def onStage (c : PTm 2) : PTm 3 := Syn.subst ![var 0, var 2] c

theorem on_stage (c : PTm 2) (t p x : PTm n) : inst3 (onStage c) t p x = inst2 c t x := by
  simp only [onStage,inst3,inst2,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k <;> simp

/-- **The model charts along a path**, in the variables `(stage, demand, datum)`: the model data
are read at the datum, the centre at the stage and the datum, the degree is the program `Dg`. -/
def modelProgram (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg : PTm 3) : PTm 3 :=
  modelChart (onDatum K) (onDatum rb) (onDatum κ) (onDatum f) (onDatum r0) (onDatum Ru) (onDatum Rt)
    (onStage c) (onDatum m) Dg

theorem model_program_at (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg : PTm 3) (t p x : PTm n) :
    inst3 (modelProgram K rb κ f r0 Ru Rt m c Dg) t p x =
      modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c t x) (inst1 m x) (inst3 Dg t p x) := by
  have e1 : ∀ g : PTm 1, Syn.subst ![t,p,x] (onDatum g) = inst1 g x := fun g => on_datum g t p x
  have e2 : Syn.subst ![t,p,x] (onStage c) = inst2 c t x := on_stage c t p x
  simp only [modelProgram, inst3, subst_modelChart, e1, e2]

/-! ### One stage of the chain -/

/-- The inputs that one stage of the chain asks of one family `Q` with the cap program `Aq`, for
the demand `k` of the stage `t+1` and `p = D(t,k,x)`: the two lengths, the cap on `|ζ| ≤ 3/4`,
and the change of centre at `k+2`. -/
def chartSide (Q Dg Aq : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  (length (inst3 Q t (ap3 D t k x) x) ≐ succ (inst3 Dg t (ap3 D t k x) x)) ⋏
  (length (inst3 Q (succ t) k x) ≐ succ (inst3 Dg (succ t) k x)) ⋏
  diskCap (inst3 Q t (ap3 D t k x) x) (num 3) (num 4) (inst3 Aq t (ap3 D t k x) x) one ⋏
  chartOverlap (inst3 Q (succ t) k x) (inst3 Q t (ap3 D t k x) x) (k+two)

/-- The clock of one stage: `stepDemand (Aw + Aq) d k ≤ p`, `p = D(t,k,x)`. -/
def clockBody (Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  le (stepDemand (inst3 Aw t (ap3 D t k x) x+inst3 Aq t (ap3 D t k x) x)
    (inst3 Dg t (ap3 D t k x) x) k) (ap3 D t k x)

/-- The sides of the two families and the clock are the stage inputs of the chain. -/
theorem pair_stage_of_sides (W Q Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n)
    (window : Γ ⊢[PRAAx] chartSide W Dg Aw D t k x) (model : Γ ⊢[PRAAx] chartSide Q Dg Aq D t k x)
    (clock : Γ ⊢[PRAAx] clockBody Dg Aw Aq D t k x) :
    Γ ⊢[PRAAx] pairStageBody W Q Dg Aw Aq D t k x :=
  .andI window.andE₁ (.andI model.andE₁ (.andI window.andE₂.andE₁ (.andI model.andE₂.andE₁
    (.andI window.andE₂.andE₂.andE₁ (.andI model.andE₂.andE₂.andE₁
      (.andI window.andE₂.andE₂.andE₂ (.andI model.andE₂.andE₂.andE₂ clock)))))))

/-- The hypotheses on the path at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: separations of the two centres, the step, the cap of the polynomial part, the cap
program, and the two degrees. -/
def modelStageBody (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aq : PTm 3) (D : PR 3)
    (e F M L t k x : PTm n) : Fm PTm n :=
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c t x) e F ⋏
  centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c (succ t) x) e F ⋏
  (qadd (inst2 c t x) (qmul (inst1 m x) LogDerivGermOverlap.half) ≐ inst2 c (succ t) x) ⋏
  centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x)) (inst2 c t x)
    e (two*F) L one ⋏
  le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (inst3 Aq t (ap3 D t k x) x) ⋏
  (le one (inst3 Dg t (ap3 D t k x) x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*unit (succ (inst3 Dg t (ap3 D t k x) x)))) ⋏
  (le one (inst3 Dg (succ t) k x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*unit (succ (inst3 Dg (succ t) k x))))

/-- **The model side of one stage.** The hypotheses on the path at the stage `t` give the lengths,
the cap and the change of centre of the model charts. -/
theorem model_side_stage (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aq : PTm 3) (D : PR 3)
    (e F M L U V t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (body : Γ ⊢[PRAAx] modelStageBody K rb κ f r0 Ru Rt m c Dg Aq D e F M L t k x) :
    Γ ⊢[PRAAx] chartSide (modelProgram K rb κ f r0 Ru Rt m c Dg) Dg Aq D t k x := by
  have far := body.andE₁
  have far' := body.andE₂.andE₁
  have hstep := body.andE₂.andE₂.andE₁
  have capP := body.andE₂.andE₂.andE₂.andE₁
  have hA := body.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg := body.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg' := body.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  unfold chartSide
  rw [model_program_at, model_program_at]
  exact .andI (model_chart_length _ _ _ _ _ _ _ _ _ _) (.andI (model_chart_length _ _ _ _ _ _ _ _ _ _)
    (.andI
      (model_cap_unit _ _ _ _ _ _ _ _ _ _ e F M L U V _ he hF deg.andE₁ hV far hres capP hm reach hA)
      (mixed_overlap _ _ _ _ _ _ _ _ _ _ _ _ e F M U V (k+two) he hF deg.andE₁ deg'.andE₁ hV
        far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ far'.andE₁ far'.andE₂.andE₁ far'.andE₂.andE₂ hres
        hstep hm reach deg.andE₂ deg'.andE₂)))

#print axioms mixed_overlap
#print axioms model_side_stage
#print axioms pair_stage_of_sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainModel
