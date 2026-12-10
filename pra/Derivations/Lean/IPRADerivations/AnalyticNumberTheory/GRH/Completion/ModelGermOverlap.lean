import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermRootSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryAffine

/-!
# Change of centre of the germs of a root sum, in the chart format of the continuation

Notation of `ModelGermRootSum`: `R` a root list, `N ≤ length R`, and `rootSumGerm R N c d` the
Taylor table of degree `d` of `Σ_{i<N} 1/(z − R_i)` about a centre `c`, in the variable `w = z − c`;
it is valid on the disk `|w| ≤ δ/2` when every entry of `R` is at distance at least `δ = e/F` from
`c` (`TubeMarksNodes.factorsApart R c e F`).

## Natural coordinates

`root_sum_overlap_point`: for two centres `c`, `c'`, both at distance at least `e/F` from every
entry, and two chart points `w`, `w'` of one point of the plane (`c' + w' ≐ c + w`) with
`|w| ≤ e/(2F)`, `|w'| ≤ e/(2F)`,

    `|rootSumGerm R N c' d (w') − rootSumGerm R N c d (w)| ≤ 2·N·2F/(e·2^(d+1))`:

both germs approximate the same rational function at the same point.

## The dilation of the chart

The charts of the continuation (`FinitePolePilotTransfer`, `WideTransformPair`) are measured in
units of the step: the next centre is the point `1/2` of the current chart, the inner disk is
`|ζ| ≤ 1/8` and `chartOverlap New Old k` reads `|New(v/8) − Old((4+v)/8)| ≤ 2^-k` for `|v| ≤ 1`.
The germs here live on `|w| ≤ δ/2`. For a Gaussian rational `m` (the step vector: `c' = c + m/2`)

    `chartGerm R N c m d (ζ) = rootSumGerm R N c d (m·ζ)`   (`chart_germ_evaluation`),

the exact dilation `GaussianRationalPolynomialDilation.dilated` of the germ: the chart variable `ζ`
sits at `z = c + m·ζ`. With `|m| ≤ U/V`:

* `chart_germ_length`, `chart_germ_canonical`: length `d + 1`, canonical coefficients;
* `chart_germ_error`, `chart_germ_cap`: on a disk `|ζ| ≤ ρ/S` with `(U/V)·(ρ/S) ≤ e/(2F)`
  (`reach`: `U·ρ·2F ≤ e·V·S`) the chart germ is within `N·2F/(e·2^(d+1))` of the root sum at
  `c + m·ζ` and is capped by `N·3F/e`;
* `root_sum_overlap`: if `c + m/2 ≐ c'`, both centres are at distance at least `e/F` from every
  entry, `(U/V)·(10/16) ≤ e/(2F)` (both chart points `v/8` and `(4+v)/8` lie in the disks of
  validity: `|c' − c| = |m|/2 ≤ 2δ/5`), and `2·N·2F·2^k ≤ e·2^(d+1)`, then

      `chartOverlap (chartGerm R N c' m d) (chartGerm R N c m d) k`;

* `bits_precision`, `root_sum_overlap_of_bits`: the precision relation holds for the degree
  `d = k + b` whenever `N·2F ≤ e·2^b`.

Not proved here: the separations (`far`, `far'`), the step equation `c + m/2 ≐ c'`, the bound of
`m`, the reach and the precision relation are hypotheses (named arguments).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_canonical
  dilation_evaluation subst_dilated)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GaussianRationalSyntheticDivision (qadd_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open LogDerivGermOverlap (new_point_bound old_point_bound)
open ChartDictionaryGerms (canonical_of_all)
open ChartDictionaryAffine (chart_point_shift)
open TubeMarksNodes (factorsApart subst_factorsApart)
open ModelGermPole (unit_succ)
open ModelGermRootSum (rootSumGerm subst_rootSumGerm root_sum_germ_length root_sum_germ_error
  root_sum_germ_cap_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Natural coordinates -/

theorem root_sum_congr {R N z z' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] rootSum R N z ≐ rootSum R N z' := by
  ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl R, .eqRefl N, hz]

/-- **The overlap of two germs of the root sum at one point of the plane.** -/
theorem root_sum_overlap_point (R N c c' d e F w w' : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (far' : Γ ⊢[PRAAx] factorsApart R c' e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) (hw' : Γ ⊢[PRAAx] bounded w' e (two*F))
    (hz : Γ ⊢[PRAAx] qadd c' w' ≐ qadd c w) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (rootSumGerm R N c' d) w')
      (evaluate (rootSumGerm R N c d) w) (N*(two*F)+N*(two*F)) (e*unit (succ d)) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  exact distance_triangle_same _ _ _ _ _ _ hden
    (distance_symmetric _ _ _ _ hden (root_sum_germ_error R N c' d e F w' he hF hN far' hw'))
    (distance_congr (root_sum_congr hz).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (root_sum_germ_error R N c d e F w he hF hN far hw))

/-! ### The dilated chart -/

/-- The germ of the root sum about `c` in the chart with the step vector `m`: `ζ ↦ G(m·ζ)`. -/
def chartGerm (R N c m d : PTm n) : PTm n := dilated (rootSumGerm R N c d) d m

ipra_subst chartGerm

theorem chart_germ_length (R N c m d : PTm n) :
    Γ ⊢[PRAAx] length (chartGerm R N c m d) ≐ succ d :=
  dilated_length _ _ _

/-- `chartGerm R N c m d (ζ) = rootSumGerm R N c d (m·ζ)`. -/
theorem chart_germ_evaluation (R N c m d ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (chartGerm R N c m d) ζ ≐ evaluate (rootSumGerm R N c d) (qmul m ζ) :=
  dilation_evaluation _ d m ζ (root_sum_germ_length R N c d)

theorem chart_germ_canonical (R N c m d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (chartGerm R N c m d) d J :=
  canonical_of_all _ d J (chart_germ_length R N c m d) (dilated_canonical _ _ _)

/-- A chart point of the disk `|ζ| ≤ ρ/S` lies in the disk of validity of the germ. -/
theorem chart_point_inner (m e F U V ρ S ζ : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S))) (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (qmul m ζ) e (two*F) :=
  bounded_radius_mono _ (U*ρ) (V*S) e (two*F) (positive_product _ _ hV hS)
    (positive_product two F Common.one_le_two hF) reach (bounded_product m ζ U V ρ S hV hS hm hζ)

/-- **The error of the chart germ at a point.** -/
theorem chart_germ_error (R N c m d e F U V ρ S ζ : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] factorsApart R c e F)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R N (qadd c (qmul m ζ)))
      (evaluate (chartGerm R N c m d) ζ) (N*(two*F)) (e*unit (succ d)) :=
  distance_congr (.eqRefl _) (chart_germ_evaluation R N c m d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sum_germ_error R N c d e F (qmul m ζ) he hF hN far
      (chart_point_inner m e F U V ρ S ζ hF hV hS hm reach hζ))

theorem chart_germ_cap_point (R N c m d e F U V ρ S ζ : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] factorsApart R c e F)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (chartGerm R N c m d) ζ) (N*(num 3*F)) e :=
  bound_congr (chart_germ_evaluation R N c m d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sum_germ_cap_point R N c d e F (qmul m ζ) he hF hN far
      (chart_point_inner m e F U V ρ S ζ hF hV hS hm reach hζ))

/-- **The cap of the chart germ**: at most `N·3F/e` on `|ζ| ≤ ρ/S`, if `(U/V)·(ρ/S) ≤ e/(2F)`. -/
theorem chart_germ_cap (R N c m d e F U V ρ S : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] factorsApart R c e F)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S))) :
    Γ ⊢[PRAAx] diskCap (chartGerm R N c m d) ρ S (N*(num 3*F)) e := by
  unfold diskCap
  ipra_enter [hz] with [he, hF, hN, hV, hS, far, hm, reach] using [subst_length,
    subst_factorsApart, subst_chartGerm, subst_bounded, PTm.subst_num]
  exact chart_germ_cap_point _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hN hV hS far hm reach hz

/-! ### The change of centre -/

private theorem sixteen_positive : Γ ⊢[PRAAx] le one (num 16 : PTm n) :=
  le_of_eq_add (d := num 15) (by ipra_ring)

/-- The change of centre at one chart point. -/
theorem overlap_chart_point (R N c c' m d e F U V k v : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (far' : Γ ⊢[PRAAx] factorsApart R c' e F)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (prec : Γ ⊢[PRAAx] le ((N*(two*F)+N*(two*F))*unit k) (e*unit (succ d)))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (chartGerm R N c' m d) (qmul (radiusPoint one (num 8)) v))
      (evaluate (chartGerm R N c m d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have hw' := chart_point_inner m e F U V (num 10) (num 16) _ hF hV sixteen_positive hm reach
    (new_point_bound v hv)
  have hw := chart_point_inner m e F U V (num 10) (num 16) _ hF hV sixteen_positive hm reach
    (old_point_bound v hv)
  have hz : Γ ⊢[PRAAx] qadd c' (qmul m (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c m v).eqSymm
  exact distance_congr (chart_germ_evaluation R N c' m d _).eqSymm
    (chart_germ_evaluation R N c m d _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one (unit k) hden (unit_positive k)
      (le_congr (.eqRefl _) (one_mul _).eqSymm prec)
      (root_sum_overlap_point R N c c' d e F _ _ he hF hN far far' hw hw' hz))

/-- **The change of centre of the germs of the root sum.** If the next centre is `c' = c + m/2`,
both centres are at distance at least `e/F` from every entry of `R`, `|m| ≤ U/V` with
`(U/V)·(10/16) ≤ e/(2F)`, and `2·N·2F·2^k ≤ e·2^(d+1)`, the chart germs at `c'` and `c` satisfy the
change of centre of the continuation with error `2^-k`. -/
theorem root_sum_overlap (R N c c' m d e F U V k : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (far' : Γ ⊢[PRAAx] factorsApart R c' e F)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (prec : Γ ⊢[PRAAx] le ((N*(two*F)+N*(two*F))*unit k) (e*unit (succ d))) :
    Γ ⊢[PRAAx] chartOverlap (chartGerm R N c' m d) (chartGerm R N c m d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hN, hV, far, far', hstep, hm, reach, prec] using [subst_length,
    subst_factorsApart, subst_chartGerm, subst_qadd, subst_qmul, LogDerivGermOverlap.subst_half,
    PTm.subst_num, subst_bounded, subst_unit, subst_radiusPoint]
  exact overlap_chart_point _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hN hV far far' hstep hm reach prec hv

/-- The precision relation for the degree `k + b`, when `N·2F ≤ e·2^b`. -/
theorem bits_precision (N F e k b : PTm n) (hb : Γ ⊢[PRAAx] le (N*(two*F)) (e*unit b)) :
    Γ ⊢[PRAAx] le ((N*(two*F)+N*(two*F))*unit k) (e*unit (succ (k+b))) := by
  have h : Γ ⊢[PRAAx] le ((two*unit k)*(N*(two*F))) ((two*unit k)*(e*unit b)) :=
    mul_le_mul_left (two*unit k) hb
  have e1 : Γ ⊢[PRAAx] (two*unit k)*(N*(two*F)) ≐ (N*(two*F)+N*(two*F))*unit k := by ipra_ring
  have e2 : Γ ⊢[PRAAx] unit (succ (k+b)) ≐ two*(unit k*unit b) :=
    (unit_succ (k+b)).eqTrans (congrMul (.eqRefl two) (pw_add two k b))
  have e3 : Γ ⊢[PRAAx] (two*unit k)*(e*unit b) ≐ e*(two*(unit k*unit b)) := by ipra_ring
  exact le_congr e1 (e3.eqTrans (congrMul (.eqRefl e) e2.eqSymm)) h

/-- **The change of centre with an explicit degree.** With `N·2F ≤ e·2^b`, the chart germs of
degree `k + b` satisfy the change of centre with error `2^-k`. -/
theorem root_sum_overlap_of_bits (R N c c' m e F U V k b : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (far' : Γ ⊢[PRAAx] factorsApart R c' e F)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 10*(two*F)) (e*(V*num 16)))
    (hb : Γ ⊢[PRAAx] le (N*(two*F)) (e*unit b)) :
    Γ ⊢[PRAAx] chartOverlap (chartGerm R N c' m (k+b)) (chartGerm R N c m (k+b)) k :=
  root_sum_overlap R N c c' m (k+b) e F U V k he hF hN hV far far' hstep hm reach
    (bits_precision N F e k b hb)

#print axioms root_sum_overlap_point
#print axioms chart_germ_cap
#print axioms root_sum_overlap
#print axioms root_sum_overlap_of_bits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermOverlap
