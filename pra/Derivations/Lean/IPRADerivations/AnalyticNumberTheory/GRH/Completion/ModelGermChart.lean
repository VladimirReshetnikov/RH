import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermWeighted

/-!
# The germs of the weighted reference model in the chart format of the continuation

Notation of `ModelGermWeighted`: `weightedSum K rb κ f r0 Ru Rt z` is the weighted model with its
poles displayed and `modelGerm K rb κ f r0 Ru Rt c d` its Taylor table of degree `d ≥ 1` about a
centre `c`, valid on `|w| ≤ δ/2`, `δ = e/F`, when `c` is at distance at least `δ` from every entry
of `Ru`, of `Rt` and from `rb`. Write `A = (N_u + N_t + M)·2F` (`N_u = length Ru`,
`N_t = length Rt`, `|residue| ≤ M`): the error of the germ is `A/(e·2^(d+1))`.

* `model_germ_weighted`: if moreover `f·(1/f) ≐ 1` and `c` is at distance at least `δ` from `r0`
  and from `r0 + 1` (the points `s = 0`, `s = 1`), then for `|w| ≤ δ/2`

      `|weightTable(z)·chartModel(z) − modelGerm(w)| ≤ A/(e·2^(d+1))`,   `z = c + w`:

  the germ approximates `φ·s(s − 1)·Ψ(s)` (`WeightedContourNode.chart_weighted_model`; the three
  non-vanishing conditions at `z` follow from the separations by `ModelGermPole.pole_guard`).
* `model_overlap_point`: two centres `c`, `c'` with the separations, and two chart points of one
  point of the plane in the two disks: the germs differ by at most `2A/(e·2^(d+1))`.
* `modelChart K rb κ f r0 Ru Rt c m d (ζ) = modelGerm(m·ζ)`: the dilation by the step vector `m`
  (the chart variable `ζ` sits at `z = c + m·ζ`; the next centre is `c + m/2`), with
  `model_chart_length`, `model_chart_canonical`, `model_chart_error`, `model_chart_cap` on a disk
  `|ζ| ≤ ρ/S` with `(U/V)·(ρ/S) ≤ e/(2F)`, `|m| ≤ U/V`;
* `model_overlap`: if `c + m/2 ≐ c'`, `(U/V)·(10/16) ≤ e/(2F)` and `2A·2^k ≤ e·2^(d+1)`, then

      `chartOverlap (modelChart … c' m d) (modelChart … c m d) k`

  (`FinitePolePilotTransfer.chartOverlap`: `|New(v/8) − Old((4+v)/8)| ≤ 2^-k` for `|v| ≤ 1`);
* `model_overlap_of_bits`: the same for the degree `d = k + b` when `A ≤ e·2^b`.

Not proved here: the separations at both centres, the bound of the residue, the cap of the
polynomial of degree one, `f·(1/f) ≐ 1`, the step equation, the bound of `m`, the reach and the
precision relation are hypotheses (named arguments). Nothing is proved about the agreement of a
window with the model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul subst_qadd subst_qmul)
open GaussianRationalLowerBounds (lower subst_lower norm_positive)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded subst_qsub)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_canonical
  dilation_evaluation subst_dilated)
open GaussianRationalReciprocal (reciprocal qone bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open LogDerivGermOverlap (new_point_bound old_point_bound)
open ChartDictionaryGerms (canonical_of_all)
open ChartDictionaryAffine (chart_point_shift centreCap subst_centreCap)
open WeightedContourTables (chartOne subst_chartOne weightTable polyTable subst_polyTable)
open WeightedContourNode (residue subst_residue chartModel chart_weighted_model)
open TubeMarksNodes (factorsApart subst_factorsApart)
open ModelGermPole (unit_succ pole_guard)
open ModelGermOverlap (chart_point_inner)
open ModelGermWeighted (weightedSum subst_weightedSum modelGerm subst_modelGerm model_germ_length
  model_germ_error model_germ_cap_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The germ against the weighted model `φ·s(s − 1)·Ψ(s)` -/

/-- **The model germ approximates the weighted reference model.** -/
theorem model_germ_weighted (K rb κ f r0 Ru Rt c d e F M w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (evaluate (weightTable f r0) (qadd c w)) (chartModel K rb κ f r0 Ru Rt (qadd c w)))
      (evaluate (modelGerm K rb κ f r0 Ru Rt c d) w)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit (succ d)) := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have split : Γ ⊢[PRAAx]
      qmul (evaluate (weightTable f r0) (qadd c w)) (chartModel K rb κ f r0 Ru Rt (qadd c w)) ≐
        weightedSum K rb κ f r0 Ru Rt (qadd c w) :=
    chart_weighted_model K rb κ f r0 Ru Rt (qadd c w) hf
      (norm_positive _ e (two*F) he h2F (pole_guard r0 c e F w hF far0 hw))
      (norm_positive _ e (two*F) he h2F (pole_guard (chartOne r0) c e F w hF far1 hw))
      (norm_positive _ e (two*F) he h2F (pole_guard rb c e F w hF farB hw))
  exact distance_congr split.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (model_germ_error K rb κ f r0 Ru Rt c d e F M w he hF hd farU farT farB hres hw)

/-! ### Natural coordinates -/

theorem weighted_sum_congr {K rb κ f r0 Ru Rt z z' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] weightedSum K rb κ f r0 Ru Rt z ≐ weightedSum K rb κ f r0 Ru Rt z' := by
  ipra_congr (weightedSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl K, .eqRefl rb, .eqRefl κ, .eqRefl f, .eqRefl r0, .eqRefl Ru, .eqRefl Rt, hz]

/-- **The overlap of two model germs at one point of the plane.** -/
theorem model_overlap_point (K rb κ f r0 Ru Rt c c' d e F M w w' : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) (hw' : Γ ⊢[PRAAx] bounded w' e (two*F))
    (hz : Γ ⊢[PRAAx] qadd c' w' ≐ qadd c w) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (modelGerm K rb κ f r0 Ru Rt c' d) w')
      (evaluate (modelGerm K rb κ f r0 Ru Rt c d) w)
      (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))+
        ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))) (e*unit (succ d)) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  exact distance_triangle_same _ _ _ _ _ _ hden
    (distance_symmetric _ _ _ _ hden
      (model_germ_error K rb κ f r0 Ru Rt c' d e F M w' he hF hd farU' farT' farB' hres hw'))
    (distance_congr (weighted_sum_congr hz).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (model_germ_error K rb κ f r0 Ru Rt c d e F M w he hF hd farU farT farB hres hw))

/-! ### The dilated chart -/

/-- The model germ about `c` in the chart with the step vector `m`: `ζ ↦ modelGerm(m·ζ)`. -/
def modelChart (K rb κ f r0 Ru Rt c m d : PTm n) : PTm n :=
  dilated (modelGerm K rb κ f r0 Ru Rt c d) d m

ipra_subst modelChart

theorem model_chart_length (K rb κ f r0 Ru Rt c m d : PTm n) :
    Γ ⊢[PRAAx] length (modelChart K rb κ f r0 Ru Rt c m d) ≐ succ d :=
  dilated_length _ _ _

/-- `modelChart(ζ) = modelGerm(m·ζ)`. -/
theorem model_chart_evaluation (K rb κ f r0 Ru Rt c m d ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (modelChart K rb κ f r0 Ru Rt c m d) ζ ≐
      evaluate (modelGerm K rb κ f r0 Ru Rt c d) (qmul m ζ) :=
  dilation_evaluation _ d m ζ (model_germ_length K rb κ f r0 Ru Rt c d)

theorem model_chart_canonical (K rb κ f r0 Ru Rt c m d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (modelChart K rb κ f r0 Ru Rt c m d) d J :=
  canonical_of_all _ d J (model_chart_length K rb κ f r0 Ru Rt c m d) (dilated_canonical _ _ _)

/-- **The error of the model chart at a point** of `|ζ| ≤ ρ/S`, `(U/V)·(ρ/S) ≤ e/(2F)`. -/
theorem model_chart_error (K rb κ f r0 Ru Rt c m d e F M U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c (qmul m ζ)))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d) ζ)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit (succ d)) :=
  distance_congr (.eqRefl _) (model_chart_evaluation K rb κ f r0 Ru Rt c m d ζ).eqSymm (.eqRefl _)
    (.eqRefl _)
    (model_germ_error K rb κ f r0 Ru Rt c d e F M (qmul m ζ) he hF hd farU farT farB hres
      (chart_point_inner m e F U V ρ S ζ hF hV hS hm reach hζ))

theorem model_chart_cap_point (K rb κ f r0 Ru Rt c m d e F M L U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (modelChart K rb κ f r0 Ru Rt c m d) ζ)
      (((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)) e :=
  bound_congr (model_chart_evaluation K rb κ f r0 Ru Rt c m d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (model_germ_cap_point K rb κ f r0 Ru Rt c d e F M L (qmul m ζ) he hF hd farU farT farB hres
      capP (chart_point_inner m e F U V ρ S ζ hF hV hS hm reach hζ))

/-- **The cap of the model chart** on `|ζ| ≤ ρ/S`, if `(U/V)·(ρ/S) ≤ e/(2F)`. -/
theorem model_chart_cap (K rb κ f r0 Ru Rt c m d e F M L U V ρ S : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S))) :
    Γ ⊢[PRAAx] diskCap (modelChart K rb κ f r0 Ru Rt c m d) ρ S
      (((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)) e := by
  unfold diskCap
  ipra_enter [hz] with [he, hF, hd, hV, hS, farU, farT, farB, hres, capP, hm, reach] using
    [subst_length, subst_factorsApart, subst_lower, subst_qsub, subst_bounded, subst_residue,
      subst_centreCap, subst_polyTable, subst_modelChart, PTm.subst_num]
  exact model_chart_cap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hd hV hS farU farT
    farB hres capP hm reach hz

/-! ### The change of centre -/

private theorem sixteen_positive : Γ ⊢[PRAAx] le one (num 16 : PTm n) :=
  le_of_eq_add (d := num 15) (by ipra_ring)

/-- The change of centre at one chart point. -/
theorem model_overlap_chart_point (K rb κ f r0 Ru Rt c c' m d e F M U V k v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (prec : Γ ⊢[PRAAx] le ((((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))+
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)))*unit k) (e*unit (succ d)))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (modelChart K rb κ f r0 Ru Rt c' m d) (qmul (radiusPoint one (num 8)) v))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have hw' := chart_point_inner m e F U V (num 10) (num 16) _ hF hV sixteen_positive hm reach
    (new_point_bound v hv)
  have hw := chart_point_inner m e F U V (num 10) (num 16) _ hF hV sixteen_positive hm reach
    (old_point_bound v hv)
  have hz : Γ ⊢[PRAAx] qadd c' (qmul m (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c m v).eqSymm
  exact distance_congr (model_chart_evaluation K rb κ f r0 Ru Rt c' m d _).eqSymm
    (model_chart_evaluation K rb κ f r0 Ru Rt c m d _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one (unit k) hden (unit_positive k)
      (le_congr (.eqRefl _) (one_mul _).eqSymm prec)
      (model_overlap_point K rb κ f r0 Ru Rt c c' d e F M _ _ he hF hd farU farT farB farU' farT'
        farB' hres hw hw' hz))

/-- **The change of centre of the germs of the weighted model.** With `A = (N_u + N_t + M)·2F`: if
the next centre is `c' = c + m/2`, both centres are at distance at least `e/F` from every entry of
`Ru`, of `Rt` and from `rb`, `|m| ≤ U/V` with `(U/V)·(10/16) ≤ e/(2F)`, and
`2A·2^k ≤ e·2^(d+1)`, the model charts at `c'` and `c` satisfy the change of centre of the
continuation with error `2^-k`. -/
theorem model_overlap (K rb κ f r0 Ru Rt c c' m d e F M U V k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (prec : Γ ⊢[PRAAx] le ((((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))+
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)))*unit k) (e*unit (succ d))) :
    Γ ⊢[PRAAx] chartOverlap (modelChart K rb κ f r0 Ru Rt c' m d)
      (modelChart K rb κ f r0 Ru Rt c m d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hd, hV, farU, farT, farB, farU', farT', farB', hres, hstep, hm,
    reach, prec] using [subst_length, subst_factorsApart, subst_lower, subst_qsub, subst_bounded,
    subst_residue, subst_modelChart, subst_qadd, subst_qmul, LogDerivGermOverlap.subst_half,
    PTm.subst_num, subst_unit, subst_radiusPoint]
  exact model_overlap_chart_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hd hV farU farT
    farB farU' farT' farB' hres hstep hm reach prec hv

/-- The precision relation for the degree `k + b`, when `A ≤ e·2^b`. -/
theorem model_bits_precision (A e k b : PTm n) (hb : Γ ⊢[PRAAx] le A (e*unit b)) :
    Γ ⊢[PRAAx] le ((A+A)*unit k) (e*unit (succ (k+b))) := by
  have h : Γ ⊢[PRAAx] le ((two*unit k)*A) ((two*unit k)*(e*unit b)) :=
    mul_le_mul_left (two*unit k) hb
  have e1 : Γ ⊢[PRAAx] (two*unit k)*A ≐ (A+A)*unit k := by ipra_ring
  have e2 : Γ ⊢[PRAAx] unit (succ (k+b)) ≐ two*(unit k*unit b) :=
    (unit_succ (k+b)).eqTrans (congrMul (.eqRefl two) (pw_add two k b))
  have e3 : Γ ⊢[PRAAx] (two*unit k)*(e*unit b) ≐ e*(two*(unit k*unit b)) := by ipra_ring
  exact le_congr e1 (e3.eqTrans (congrMul (.eqRefl e) e2.eqSymm)) h

/-- **The change of centre with an explicit degree.** With `(N_u + N_t + M)·2F ≤ e·2^b`, the model
charts of degree `k + b` satisfy the change of centre with error `2^-k`. -/
theorem model_overlap_of_bits (K rb κ f r0 Ru Rt c c' m e F M U V k b : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one (k+b))
    (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (hb : Γ ⊢[PRAAx] le ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit b)) :
    Γ ⊢[PRAAx] chartOverlap (modelChart K rb κ f r0 Ru Rt c' m (k+b))
      (modelChart K rb κ f r0 Ru Rt c m (k+b)) k :=
  model_overlap K rb κ f r0 Ru Rt c c' m (k+b) e F M U V k he hF hd hV farU farT farB farU' farT'
    farB' hres hstep hm reach (model_bits_precision _ e k b hb)

#print axioms model_germ_weighted
#print axioms model_chart_cap
#print axioms model_overlap
#print axioms model_overlap_of_bits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermChart
