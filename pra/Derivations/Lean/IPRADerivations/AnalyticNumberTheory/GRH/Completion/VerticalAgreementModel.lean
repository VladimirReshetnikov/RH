import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedSchedule

/-!
# The headed model along a path with a complex step vector, as a germ family of the agreement chain

## Why the existing stage formats are not used

The model side of the real continuation is stated in the formats `PoleSumFactor.polarSide`,
`factorSide`, `productSide`, `PoleSumAnchor.anchorSide`, `HeadGermStage.halfSide`, `baseSide`. All of
them hard-wire the degree program `ActualScheduleClock.degreeProgram` of the node-source
continuation (the degree `⌊k/5⌋ ∸ 1` of the demand `k`) and caps on `|ζ| ≤ 64`, and they feed
`WideCapAssembly.wideGermInputs`. The window along a complex step vector,
`VerticalWindowFamily.vertWindow W a Nw Kp`, has the degree `Kp(x)` at every stage and every demand
(`Kp(x) ≐ anchorDegree R q`: the degree of the addition law of the truncated exponential) and is a
family of `WideTransformChain.pair_chain` (`AgreementChainModel.chartSide`: lengths, a cap on
`|ζ| ≤ 3/4`, `chartOverlap` at `k+2`). `halfSide` moreover asks nonnegative real weights and
arguments (`positiveTerms`) and the kernel recentring, which do not hold for a complex step.

The lemmas behind those formats are stated for arbitrary degrees, an arbitrary Gaussian rational
centre and an arbitrary step vector (`PoleSumChart.polar_overlap`, `PoleSumStage.polar_radius_cap`,
`AnchorMixedOverlap.anchor_mixed_overlap_exact`, `AnchorGermProduct.product_overlap`,
`HeadGermFactor.headed_overlap`, `VerticalWindowHalf.vertical_half_overlap`). This module restates
the stage inputs at the constant degree `Kp(x)` and assembles them.

## Notation

`d = Kp(x)`. For a germ family `Q` of `(stage, demand, datum)`, at the stage `t`, for the demand
`k` of the stage `t+1` and `p = D(t,k,x)`:

* `germSide Q Kp D A E t k x`: the lengths `d+1` of `Q(t,p,x)` and `Q(t+1,k,x)`, the caps `A` of
  both on `|ζ| ≤ 2`, and `chartOverlap Q(t+1,k,x) Q(t,p,x) E`;
* `headedModel G Hp Hm H Kp (t,p,x) = truncatedProduct (headedTable G Hp Hm d) H d d d` at
  `(t,p,x)`: the truncated product of `G − Hp + Hm` with a factor family (`headed_model_at`);
* `vertAnchor κ Kp lam (t,p,x) = lam(t,p,x)·anchorGerm κ(x) d`;
* `vertModel … = headedModel (polarProgram … ctr (onDatum Kp)) (vertWindow wp ap Nh Kp)
  (vertWindow wm am Nh Kp) (vertAnchor κ Kp lam) Kp`: the charts of the pole sum along the path
  `ctr` with the step `μ`, minus the head `Hp − Hm` carried along the path as two families of
  `vertWindow` (weights `w_i·E_{d+1}(a_i/2)^t`), times the anchor germ.

## Results (arbitrary terms, arbitrary context; no reality or sign hypothesis anywhere)

* `anchor_same_overlap`: the change of centre of the scaled anchor germs at ONE degree
  `K ≐ anchorDegree R q`, for `lam' ≐ lam·E_K(κ/2)`, `|κ| ≤ R`, `Λ·2^(e+2) ≤ 2^q`
  (`anchor_mixed_overlap_exact` with trivial truncations);
* `half_wide_cap`: `|buffer w a d N y| ≤ Aw` on `|ζ| ≤ ρ` if `N·Wn·3^(ρ·A) ≤ Aw·Wd`;
* `headed_model_side`: **four `germSide` (of `G` at `k+4+b`, of the two halves at `k+5+b`, of `H`
  at `k+3+b`), `2·(Ag + Am + Ap + Ah) ≤ 2^b`, the truncation guard
  `d·(Ag + Am + Ap)·Ah·2^(k+4) ≤ 2^(d+1)` and `(Ag + Am + Ap)·Ah + 1 ≤ Aq(t,p,x)` give
  `chartSide (headedModel G Hp Hm H Kp) (onDatum Kp) Aq D t k x`**;
* `polar_germ_side`, `half_germ_side`, `anchor_germ_side`: `germSide` of the three kinds of factor
  from the separations of the two centres and the step equation; from the bounds of the weights at
  the two stages and the payment; from the bounds of the two scalars and their compatibility;
* `schedule_compat`: the compatibility of the scalars holds for
  `AnchorMixedScalars.scheduleScalar κ lam0 Rk pk` with `Kp(x) ≐ anchorDegree Rk(x) pk(x)`;
* `vertModelStageBody`, `vert_model_side_stage`: one formula for what is assumed at a stage, and
  `chartSide (vertModel …) (onDatum Kp) Aq D t k x`;
* `vertModelInputs`, `vert_model_side_of_inputs`: **the model side of the chain on the backward
  schedule**, `AgreementChain.sideInputs (vertModel …) (onDatum Kp) Aq D T P x`.

Not proved here (named hypotheses): the global ones (`1 ≤ e, F, V, R, Wd, Λ`, `polarBounds`,
`|μ| ≤ U/V`, `(U/V)·2 ≤ e/(2F)`, `2 ≤ J`, `(U/V)·(1/8) ≤ e/(J·F)`, `polarCap ≤ Ag`,
`Kp(x) ≐ anchorDegree R q`, `|κ| ≤ R`, the bounds `R` of the arguments of the two halves, the cap
constants, `2·(Ag + Am + Ap + Ah) ≤ 2^b`) and at every stage everything in `vertModelStageBody`:
the separations `polarApart` of the centres `ctr(t,x)`, `ctr(t+1,x)`, the step equation, the two
precision relations of the pole sum, the bounds of the weights of the two halves at the stages `t`
and `t+1` and their payments, the bounds and the compatibility of the anchor scalars and their
payment, the truncation guard and the cap program.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono
  bounded_radius_mono_one)
open GaussianRationalCoefficientScaling (scaled subst_scaled)
open GaussianRationalHorner (evaluate qadd qmul positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (power)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length subst_buffer)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (chartSide)
open AgreementChain (sideInputs)
open AnchorGermTable (anchorGerm subst_anchorGerm)
open AnchorGermOverlap (anchorDegree subst_anchorDegree stepConstant subst_stepConstant
  anchor_overlap)
open AnchorGermProduct (truncatedProduct product_length product_overlap)
open AnchorMixedOverlap (germClose anchor_mixed_overlap_exact)
open AnchorMixedScalars (scheduleScalar schedule_scalar_at schedule_scalar_step)
open ModelJoinProduct (subst_truncatedProduct product_radius_cap)
open PoleSumChart (polarApart polarBounds subst_polarBounds polarRadius polarCap polarChart
  polar_chart_length polar_overlap)
open PoleSumStage (polarProgram polar_program_at polar_radius_cap)
open PoleSumAnchor (anchor_scaled_length anchor_scaled_cap)
open HeadGermHalf (half_cap_point)
open HeadGermFactor (headedTable subst_headedTable headed_length headed_cap headed_overlap)
open VerticalWindowHalf (vertical_half_overlap)
open VerticalWindowFamily (verticalWeight vertWindow vert_window_at vertical_step_holds lift_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The anchor germs at one degree -/

/-- A germ is within any error of itself. -/
theorem germ_close_refl (κ K ρ S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] germClose κ K K ρ S E := by
  unfold germClose
  ipra_enter [_hw] with [hE] using [subst_anchorGerm]
  exact MetricTactics.distance_refl hE

theorem step_constant_congr {κ K K' : PTm n} (h : Γ ⊢[PRAAx] K ≐ K') :
    Γ ⊢[PRAAx] stepConstant κ K ≐ stepConstant κ K' := by
  ipra_congr (stepConstant (var 0) (var 1) : PTm 2) with [.eqRefl κ, h]

/-- **The change of centre of the scaled anchor germs at one degree** `K ≐ anchorDegree R q`:
`chartOverlap (lam'·anchorGerm κ K) (lam·anchorGerm κ K) e` for `lam' ≐ lam·E_K(κ/2)`. -/
theorem anchor_same_overlap (κ K lam' lam Λ R e q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R q) (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hlam' : Γ ⊢[PRAAx] bounded lam' Λ one) (hlam : Γ ⊢[PRAAx] bounded lam Λ one)
    (compat : Γ ⊢[PRAAx] lam' ≐ qmul lam (stepConstant κ K))
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ e))) (unit q)) :
    Γ ⊢[PRAAx] chartOverlap (scaled (anchorGerm κ K) lam') (scaled (anchorGerm κ K) lam) e := by
  have hE := positive_product _ _ hΛ (unit_positive (Γ := Γ) (succ (succ e)))
  have h0 := anchor_mixed_overlap_exact κ (anchorDegree R q) (anchorDegree R q) (anchorDegree R q)
    lam' lam Λ R e q hΛ hκ hlam' hlam
    (compat.eqTrans (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl lam) (step_constant_congr hK)))
    (anchor_overlap κ R q hR hκ) hq (germ_close_refl κ _ one (num 8) _ hE)
    (germ_close_refl κ _ (num 10) (num 16) _ hE)
  ipra_rw [hK] using [subst_chartOverlap, subst_scaled, subst_anchorGerm]
  exact h0

/-! ### Caps -/

/-- **The cap of a quadrature on `|ζ| ≤ ρ`**, with denominator one. No sign condition. -/
theorem half_wide_cap (weight argument : PTm 2) (N d y ρ A Wn Wd Aw : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hA : Γ ⊢[PRAAx] le (N*(Wn*pw (num 3) (ρ*A))) (Aw*Wd)) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) ρ one Aw one := by
  unfold diskCap
  ipra_enter [hz] with [hWd, rowsW, rowsA, hA] using [subst_summandsBounded, subst_buffer,
    LeanProofs.IPRA.PTm.subst_num]
  exact bounded_radius_mono _ _ _ _ _ hWd (le_refl one) (by ipra_le!)
    (half_cap_point weight argument _ _ _ (var 0) _ _ _ _ hWd rowsW rowsA hz)

/-- A cap on `|ζ| ≤ ρ`, `1 ≤ ρ`, is a cap on the unit disk, with any larger bound. -/
theorem cap_shrink (C ρ A A' : PTm n) (hρ : Γ ⊢[PRAAx] le one ρ) (hA : Γ ⊢[PRAAx] le A A')
    (h : Γ ⊢[PRAAx] diskCap C ρ one A one) : Γ ⊢[PRAAx] diskCap C one one A' one := by
  unfold diskCap
  ipra_enter [hw] with [hρ, hA, h]
  exact bounded_radius_mono_one hA (disk_cap_at _ _ _ _ _ (var 0) h (bounded_radius_mono_one hρ hw))

/-- A cap on the unit disk is a cap on `|ζ| ≤ 3/4`. -/
theorem cap_three_quarters (C A : PTm n) (h : Γ ⊢[PRAAx] diskCap C one one A one) :
    Γ ⊢[PRAAx] diskCap C (num 3) (num 4) A one := by
  unfold diskCap
  ipra_enter [hw] with [h]
  exact disk_cap_at _ _ _ _ _ (var 0) h
    (bounded_radius_mono _ (num 3) (num 4) one one (by ipra_pos) (le_refl one) (by ipra_le!) hw)

/-! ### The programs -/

/-- **The headed model at the constant degree `Kp(x)`**: the truncated product of `G − Hp + Hm` and
a factor family `H`. -/
def headedModel (G Hp Hm H : PTm 3) (Kp : PTm 1) : PTm 3 :=
  truncatedProduct (headedTable G Hp Hm (onDatum Kp)) H (onDatum Kp) (onDatum Kp) (onDatum Kp)

theorem headed_model_at (G Hp Hm H : PTm 3) (Kp : PTm 1) (t p x : PTm n) :
    inst3 (headedModel G Hp Hm H Kp) t p x =
      truncatedProduct
        (headedTable (inst3 G t p x) (inst3 Hp t p x) (inst3 Hm t p x) (inst1 Kp x))
        (inst3 H t p x) (inst1 Kp x) (inst1 Kp x) (inst1 Kp x) := by
  simp only [headedModel, inst3, subst_truncatedProduct, subst_headedTable]
  simp only [← inst3.eq_1, on_datum]

/-- **The anchor family at the constant degree `Kp(x)`**: `lam(t,p,x)·anchorGerm κ(x) Kp(x)`. -/
def vertAnchor (κ Kp : PTm 1) (lam : PTm 3) : PTm 3 :=
  scaled (anchorGerm (onDatum κ) (onDatum Kp)) lam

theorem vert_anchor_at (κ Kp : PTm 1) (lam : PTm 3) (t p x : PTm n) :
    inst3 (vertAnchor κ Kp lam) t p x =
      scaled (anchorGerm (inst1 κ x) (inst1 Kp x)) (inst3 lam t p x) := by
  simp only [vertAnchor, inst3, subst_scaled, subst_anchorGerm]
  simp only [← inst3.eq_1, on_datum]

/-- **The headed pole-sum model along a path**: the charts of the pole sum along `ctr` with the step
`μ`, minus the head carried along the path, times the anchor germ. -/
abbrev vertModel (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam : PTm 3) : PTm 3 :=
  headedModel (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr (onDatum Kp)) (vertWindow wp ap Nh Kp)
    (vertWindow wm am Nh Kp) (vertAnchor κ Kp lam) Kp

/-! ### The side of one factor at the constant degree -/

/-- The inputs of one germ family at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: the two lengths `Kp(x)+1`, the caps `A` on `|ζ| ≤ 2`, the change of centre at the
precision `E`. -/
def germSide (Q : PTm 3) (Kp : PTm 1) (D : PR 3) (A E t k x : PTm n) : Fm PTm n :=
  (length (inst3 Q t (ap3 D t k x) x) ≐ succ (inst1 Kp x)) ⋏
  (length (inst3 Q (succ t) k x) ≐ succ (inst1 Kp x)) ⋏
  diskCap (inst3 Q t (ap3 D t k x) x) two one A one ⋏
  diskCap (inst3 Q (succ t) k x) two one A one ⋏
  chartOverlap (inst3 Q (succ t) k x) (inst3 Q t (ap3 D t k x) x) E

/-- **The side of the headed model from the sides of its four factors.** -/
theorem headed_model_side (G Hp Hm H : PTm 3) (Kp : PTm 1) (Aq : PTm 3) (D : PR 3)
    (Ag Ap Am Ah b t k x : PTm n)
    (base : Γ ⊢[PRAAx] germSide G Kp D Ag (succ (succ (k+two)+b)) t k x)
    (pos : Γ ⊢[PRAAx] germSide Hp Kp D Ap (succ (succ (succ (k+two)+b))) t k x)
    (neg : Γ ⊢[PRAAx] germSide Hm Kp D Am (succ (succ (succ (k+two)+b))) t k x)
    (fac : Γ ⊢[PRAAx] germSide H Kp D Ah (succ (k+two)+b) t k x)
    (hb : Γ ⊢[PRAAx] le (two*((Ag+(Am+Ap))+Ah)) (unit b))
    (guard : Γ ⊢[PRAAx] le
      (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*((Ag+(Am+Ap))*Ah)*unit (succ (succ (k+two))))
      ((one*one)*unit (succ (inst1 Kp x))))
    (hAq : Γ ⊢[PRAAx] le ((Ag+(Am+Ap))*Ah+one) (inst3 Aq t (ap3 D t k x) x)) :
    Γ ⊢[PRAAx] chartSide (headedModel G Hp Hm H Kp) (onDatum Kp) Aq D t k x := by
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  have h2 : Γ ⊢[PRAAx] le (two*one) (two : PTm n) := by ipra_le!
  have h12 : Γ ⊢[PRAAx] le one (two : PTm n) := by ipra_le!
  have capF := headed_cap (inst3 G t (ap3 D t k x) x) (inst3 Hp t (ap3 D t k x) x)
    (inst3 Hm t (ap3 D t k x) x) (inst1 Kp x) two one Ag Ap Am one base.andE₁ pos.andE₁ neg.andE₁ h1
    base.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₁ neg.andE₂.andE₂.andE₁
  have capF' := headed_cap (inst3 G (succ t) k x) (inst3 Hp (succ t) k x) (inst3 Hm (succ t) k x)
    (inst1 Kp x) two one Ag Ap Am one base.andE₂.andE₁ pos.andE₂.andE₁ neg.andE₂.andE₁ h1
    base.andE₂.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂.andE₁ neg.andE₂.andE₂.andE₂.andE₁
  have ovF := headed_overlap (inst3 G (succ t) k x) (inst3 Hp (succ t) k x) (inst3 Hm (succ t) k x)
    (inst1 Kp x) (inst3 G t (ap3 D t k x) x) (inst3 Hp t (ap3 D t k x) x)
    (inst3 Hm t (ap3 D t k x) x) (inst1 Kp x) (succ (k+two)+b)
    base.andE₂.andE₁ pos.andE₂.andE₁ neg.andE₂.andE₁ base.andE₁ pos.andE₁ neg.andE₁
    base.andE₂.andE₂.andE₂.andE₂ pos.andE₂.andE₂.andE₂.andE₂ neg.andE₂.andE₂.andE₂.andE₂
  unfold chartSide; simp only [headed_model_at, on_datum]
  exact .andI (product_length _ _ _ _ _) (.andI (product_length _ _ _ _ _)
    (.andI
      (cap_three_quarters _ _
        (product_radius_cap _ _ (inst1 Kp x) (succ (succ (k+two))) (Ag+(Am+Ap)) Ah _ one two
          (headed_length _ _ _ _) fac.andE₁ h1 h2 capF fac.andE₂.andE₂.andE₁ guard hAq))
      (product_overlap _ _ (inst1 Kp x) (inst1 Kp x) (inst1 Kp x) _ _ (inst1 Kp x) (inst1 Kp x)
        (inst1 Kp x) ((Ag+(Am+Ap))+Ah) b (k+two) two (Ag+(Am+Ap)) Ah one one (Ag+(Am+Ap)) Ah one one
        (headed_length _ _ _ _) fac.andE₂.andE₁ (headed_length _ _ _ _) fac.andE₁
        (cap_shrink _ two _ _ h12 (le_add_right _ _) capF')
        (cap_shrink _ two _ _ h12 (by ipra_le!) fac.andE₂.andE₂.andE₁)
        hb ovF fac.andE₂.andE₂.andE₂.andE₂ (le_add_right _ _) (le_add_right _ _) h2 h1 h1 capF'
        fac.andE₂.andE₂.andE₂.andE₁ h1 h1 capF fac.andE₂.andE₂.andE₁ guard guard)))

/-! ### The three kinds of factor -/

/-- **The charts of the pole sum along the path**, at the constant degree: `germSide` from the
separations of the two centres and the step equation. -/
theorem polar_germ_side (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Kp : PTm 1) (D : PR 3)
    (e F M U V J Ag E t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*two*(two*F)) (e*(V*one)))
    (reach34 : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F)
    (far' : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ t) x) e F)
    (hstep : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x)
    (prec : Γ ⊢[PRAAx] le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ E))
      (e*unit (succ (inst1 Kp x))))
    (prec' : Γ ⊢[PRAAx] le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ E))
      (e*pw J (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] germSide (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr (onDatum Kp)) Kp D Ag E t k x := by
  unfold germSide; simp only [polar_program_at, on_datum]
  exact .andI (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (.andI (polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V two Ag he hF hV far bnd hμ reach hAg)
        (.andI
          (polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V two Ag he hF hV far' bnd hμ reach hAg)
          (polar_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ e F M U V J E he hF hJ hV far far' bnd hstep hμ
            reach34 reachJ prec prec'))))

/-- **A half of the head carried along the path** (a family `vertWindow w a Nh Kp`): `germSide` from
the bounds of the weights at the two stages and the payment. No sign condition. -/
theorem half_germ_side (w a : PTm 2) (Nh Kp : PTm 1) (D : PR 3) (R q Wn Wd A E t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nh x) x R one)
    (hA : Γ ⊢[PRAAx] le (inst1 Nh x*(Wn*pw (num 3) (two*R))) (A*Wd))
    (rowsW : Γ ⊢[PRAAx] summandsBounded (verticalWeight w a Kp) (inst1 Nh x) (pairT t x) Wn Wd)
    (rowsW' : Γ ⊢[PRAAx] summandsBounded (verticalWeight w a Kp) (inst1 Nh x) (pairT (succ t) x)
      Wn Wd)
    (pay : Γ ⊢[PRAAx] le (inst1 Nh x*Wn*unit E) (Wd*unit q)) :
    Γ ⊢[PRAAx] germSide (vertWindow w a Nh Kp) Kp D A E t k x := by
  unfold germSide; simp only [vert_window_at]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI
      (half_wide_cap _ _ _ _ _ two R Wn Wd A hWd rowsW (lift_bounded a _ t x R one rowsA) hA)
      (.andI
        (half_wide_cap _ _ _ _ _ two R Wn Wd A hWd rowsW' (lift_bounded a _ (succ t) x R one rowsA) hA)
        (vertical_half_overlap _ _ _ _ _ _ R q Wn Wd E hR hWd hK rowsW
          (lift_bounded a _ t x R one rowsA) (vertical_step_holds w a Kp _ t x _ (.eqRefl _)) pay))))

/-- **The anchor family**: `germSide` from the bounds of the two scalars and their compatibility
`lam(t+1,k,x) ≐ lam(t,p,x)·E_d(κ/2)`. -/
theorem anchor_germ_side (κ Kp : PTm 1) (lam : PTm 3) (D : PR 3) (R q Λ Ah E t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) R one)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (R*two)) Ah)
    (hlam : Γ ⊢[PRAAx] bounded (inst3 lam t (ap3 D t k x) x) Λ one)
    (hlam' : Γ ⊢[PRAAx] bounded (inst3 lam (succ t) k x) Λ one)
    (compat : Γ ⊢[PRAAx] inst3 lam (succ t) k x ≐
      qmul (inst3 lam t (ap3 D t k x) x) (stepConstant (inst1 κ x) (inst1 Kp x)))
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ E))) (unit q)) :
    Γ ⊢[PRAAx] germSide (vertAnchor κ Kp lam) Kp D Ah E t k x := by
  have reach : Γ ⊢[PRAAx] le (R*two) ((R*two)*(one*one)) := by ipra_le!
  unfold germSide; simp only [vert_anchor_at]
  exact .andI (anchor_scaled_length _ _ _) (.andI (anchor_scaled_length _ _ _)
    (.andI (anchor_scaled_cap _ _ _ two R one (R*two) Λ Ah (le_refl one) hκ reach hlam hAh)
      (.andI (anchor_scaled_cap _ _ _ two R one (R*two) Λ Ah (le_refl one) hκ reach hlam' hAh)
        (anchor_same_overlap _ _ _ _ Λ R E q hR hκ hK hΛ hlam' hlam compat hq))))

/-- **The compatibility of the scalars of `scheduleScalar`**: `lam0·st^(t+1) ≐ (lam0·st^t)·st` with
`st = E_d(κ/2)`, `d = Kp(x) ≐ anchorDegree Rk(x) pk(x)`. -/
theorem schedule_compat (κ lam0 Rk pk Kp : PTm 1) (t p k x : PTm n)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree (inst1 Rk x) (inst1 pk x)) :
    Γ ⊢[PRAAx] inst3 (scheduleScalar κ lam0 Rk pk) (succ t) k x ≐
      qmul (inst3 (scheduleScalar κ lam0 Rk pk) t p x) (stepConstant (inst1 κ x) (inst1 Kp x)) := by
  rw [schedule_scalar_at, schedule_scalar_at]
  exact (schedule_scalar_step _ _ t).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (step_constant_congr hK).eqSymm)

/-! ### One stage of the headed pole-sum model -/

/-- What is assumed at the stage `t`, for the demand `k` of the stage `t+1` and `p = D(t,k,x)`:
(pole sum) the separations of the two centres, the step equation, the two precision relations at
`k+4+b`; (halves) the bounds of the weights at the stages `t`, `t+1` and the payment at `k+5+b`;
(anchor) the bounds and the compatibility of the two scalars and the payment at `k+3+b`;
(product) the truncation guard and the cap program. -/
def vertModelStageBody (rb r0 Ru Rt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b t k x : PTm n) : Fm PTm n :=
  (polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F ⋏
    polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (succ t) x) e F ⋏
    (qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐ inst2 ctr (succ t) x) ⋏
    le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (k+two)+b))))
      (e*unit (succ (inst1 Kp x))) ⋏
    le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (k+two)+b))))
      (e*pw J (succ (inst1 Kp x)))) ⋏
  (summandsBounded (verticalWeight wp ap Kp) (inst1 Nh x) (pairT t x) Wp Wd ⋏
    summandsBounded (verticalWeight wp ap Kp) (inst1 Nh x) (pairT (succ t) x) Wp Wd ⋏
    le (inst1 Nh x*Wp*unit (succ (succ (succ (k+two)+b)))) (Wd*unit q)) ⋏
  (summandsBounded (verticalWeight wm am Kp) (inst1 Nh x) (pairT t x) Wm Wd ⋏
    summandsBounded (verticalWeight wm am Kp) (inst1 Nh x) (pairT (succ t) x) Wm Wd ⋏
    le (inst1 Nh x*Wm*unit (succ (succ (succ (k+two)+b)))) (Wd*unit q)) ⋏
  (bounded (inst3 lam t (ap3 D t k x) x) Λ one ⋏
    bounded (inst3 lam (succ t) k x) Λ one ⋏
    (inst3 lam (succ t) k x ≐
      qmul (inst3 lam t (ap3 D t k x) x) (stepConstant (inst1 κ x) (inst1 Kp x))) ⋏
    le (Λ*unit (succ (succ (succ (k+two)+b)))) (unit q)) ⋏
  (le (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*((Ag+(Am+Ap))*Ah)*unit (succ (succ (k+two))))
      ((one*one)*unit (succ (inst1 Kp x))) ⋏
    le ((Ag+(Am+Ap))*Ah+one) (inst3 Aq t (ap3 D t k x) x))

/-- **The model side of one stage of the chain**, for the headed pole-sum model along a path with an
arbitrary step vector. -/
theorem vert_model_side_stage (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2)
    (wp ap wm am : PTm 2) (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M U V J R q Wp Wm Wd Λ Ag Ap Am Ah b t k x : PTm n)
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
    (body : Γ ⊢[PRAAx] vertModelStageBody rb r0 Ru Rt μ κ ctr wp ap wm am Nh Kp lam Aq D e F M J q
      Wp Wm Wd Λ Ag Ap Am Ah b t k x) :
    Γ ⊢[PRAAx] chartSide (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam)
      (onDatum Kp) Aq D t k x := by
  have pol := body.andE₁
  have hp := body.andE₂.andE₁
  have hm := body.andE₂.andE₂.andE₁
  have anc := body.andE₂.andE₂.andE₂.andE₁
  have prd := body.andE₂.andE₂.andE₂.andE₂
  exact headed_model_side _ _ _ _ Kp Aq D Ag Ap Am Ah b t k x
    (polar_germ_side K rb q0 r0 Ru Wu Rt Wt μ ctr Kp D e F M U V J Ag _ t k x he hF hV bnd hμ reach
      reach34 hJ reachJ hAg pol.andE₁ pol.andE₂.andE₁ pol.andE₂.andE₂.andE₁ pol.andE₂.andE₂.andE₂.andE₁
      pol.andE₂.andE₂.andE₂.andE₂)
    (half_germ_side wp ap Nh Kp D R q Wp Wd Ap _ t k x hR hWd hK rowsAp hAp hp.andE₁ hp.andE₂.andE₁
      hp.andE₂.andE₂)
    (half_germ_side wm am Nh Kp D R q Wm Wd Am _ t k x hR hWd hK rowsAm hAm hm.andE₁ hm.andE₂.andE₁
      hm.andE₂.andE₂)
    (anchor_germ_side κ Kp lam D R q Λ Ah _ t k x hR hκ hK hΛ hAh anc.andE₁ anc.andE₂.andE₁
      anc.andE₂.andE₂.andE₁ anc.andE₂.andE₂.andE₂)
    hb prd.andE₁ prd.andE₂

/-! ### The backward schedule -/

/-- The stage inputs of the headed pole-sum model at every stage `t < T` of the backward
schedule. -/
def vertModelInputs (rb r0 Ru Rt μ κ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    vertModelStageBody rb r0 Ru Rt μ κ ctr wp ap wm am Nh Kp lam Aq D (Syn.shift e) (Syn.shift F)
      (Syn.shift M) (Syn.shift J) (Syn.shift q) (Syn.shift Wp) (Syn.shift Wm) (Syn.shift Wd)
      (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift Ah) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The model side of the agreement chain** for the headed pole-sum model along a path with an
arbitrary step vector. -/
theorem vert_model_side_of_inputs (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2)
    (wp ap wm am : PTm 2) (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M U V J R q Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*two*(two*F)) (e*(V*one)))
    (reach34 : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsAp : Γ ⊢[PRAAx] summandsBounded ap (inst1 Nh x) x R one)
    (rowsAm : Γ ⊢[PRAAx] summandsBounded am (inst1 Nh x) x R one)
    (hAp : Γ ⊢[PRAAx] le (inst1 Nh x*(Wp*pw (num 3) (two*R))) (Ap*Wd))
    (hAm : Γ ⊢[PRAAx] le (inst1 Nh x*(Wm*pw (num 3) (two*R))) (Am*Wd))
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) R one) (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (R*two)) Ah)
    (hb : Γ ⊢[PRAAx] le (two*((Ag+(Am+Ap))+Ah)) (unit b))
    (inputs : Γ ⊢[PRAAx] vertModelInputs rb r0 Ru Rt μ κ ctr wp ap wm am Nh Kp lam Aq D e F M J q
      Wp Wm Wd Λ Ag Ap Am Ah b T P x) :
    Γ ⊢[PRAAx] sideInputs (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam)
      (onDatum Kp) Aq D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [he, hF, hV, bnd, hμ, reach, reach34, hJ, reachJ, hAg, hR, hWd, hK, rowsAp,
    rowsAm, hAp, hAm, hκ, hΛ, hAh, hb] using [subst_bounded, subst_polarBounds, subst_inst1,
    PTm.subst_num, subst_summandsBounded, subst_anchorDegree, subst_unit]
  exact vert_model_side_stage K rb q0 r0 Ru Wu Rt Wt μ κ ctr wp ap wm am Nh Kp lam Aq D (Syn.shift e)
    (Syn.shift F) (Syn.shift M) (Syn.shift U) (Syn.shift V) (Syn.shift J) (Syn.shift R) (Syn.shift q)
    (Syn.shift Wp) (Syn.shift Wm) (Syn.shift Wd) (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap)
    (Syn.shift Am) (Syn.shift Ah) (Syn.shift b) (var 0) _ (Syn.shift x) he hF hV bnd hμ reach reach34
    hJ reachJ hAg hR hWd hK rowsAp rowsAm hAp hAm hκ hΛ hAh hb (inputs.allOpen.wk.impE hlt)

#print axioms anchor_same_overlap
#print axioms half_wide_cap
#print axioms headed_model_side
#print axioms polar_germ_side
#print axioms half_germ_side
#print axioms anchor_germ_side
#print axioms schedule_compat
#print axioms vert_model_side_stage
#print axioms vert_model_side_of_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementModel
