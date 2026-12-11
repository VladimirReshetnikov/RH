import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChart
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The chart of one scaled simple pole

For a scalar `a`, a pole `r`, a centre `c` at distance at least `e/F` from `r`, a step vector `μ`
and a degree `d`,

  `poleChart a r c μ d (ζ) = a·poleGerm r c d (μ·ζ)`:

the Taylor table of degree `d` of `z ↦ a/(z − r)` about `c` in the chart variable `ζ`, `z = c + μ·ζ`
(`ModelGermPole.poleGerm`, scaled and dilated). With `|a| ≤ M`:

* `pole_chart_length`, `pole_chart_evaluation`;
* `pole_chart_error`: `|a/((c + μζ) − r) − poleChart(ζ)| ≤ M·2F/(e·J^(d+1))` on `|ζ| ≤ ρ/S`, if
  `J ≥ 2`, `|μ| ≤ U/V`, `(U/V)·(ρ/S) ≤ e/(J·F)`;
* `pole_chart_cap`, `pole_radius_cap`: `|poleChart(ζ)| ≤ M·3F/e` on `|ζ| ≤ ρ/S`, if
  `(U/V)·(ρ/S) ≤ e/(2F)`;
* `overlap_of_model`: two values within `A/B'` and `A/B` of one model value, with
  `A·2^(k+1) ≤ B'` and `A·2^(k+1) ≤ B`, are within `2^-k` of each other;
* `pole_overlap`: **the change of centre.** If `c' = c + μ/2`, both centres are at distance at
  least `e/F` from `r`, `(U/V)·(3/4) ≤ e/(2F)`, `(U/V)·(1/8) ≤ e/(J·F)`, and
  `M·2F·2^(k+1) ≤ e·2^(d+1)`, `M·2F·2^(k+1) ≤ e·J^(d'+1)`, then
  `chartOverlap (poleChart a r c' μ d') (poleChart a r c μ d) k`;
* `pole_chart_zero`: `|a/(c − r) − poleChart(0)| ≤ M·2F/(e·J^(d+1))` for a canonical centre.

The constants `e`, `F` are those of the one pole `r`: for the pole `r0` of `1/s` on a path in
`Re s ≥ 1/2` they are `e/F = 1/2`, whatever the separation of the path from the roots.

Not proved here: the separations, the bound `|a| ≤ M`, the step equation, the bound of `μ`, the
reaches, `2 ≤ J` and the precision relations are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr qmul_zero_right)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open LogDerivGermOverlap (old_point_bound)
open ChartDictionaryAffine (chart_point_shift)
open ModelGermPole (poleGerm pole_germ_length pole_germ_cap_point unit_succ reciprocal_congr)
open ModelGermOverlap (chart_point_inner)
open ModelJoinSharp (pole_germ_error_sharp chart_point_small)
open AgreementChainModel (wide_of_overlap four_positive disk_cap_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart -/

/-- The Taylor table of degree `d` of `z ↦ a/(z − r)` about `c`, in the chart variable `ζ` with
`z = c + μ·ζ`. -/
def poleChart (a r c μ d : PTm n) : PTm n := dilated (scaled (poleGerm r c d) a) d μ

ipra_subst poleChart

theorem pole_chart_length (a r c μ d : PTm n) :
    Γ ⊢[PRAAx] length (poleChart a r c μ d) ≐ succ d :=
  dilated_length _ _ _

/-- `poleChart(ζ) = a·poleGerm(μ·ζ)`. -/
theorem pole_chart_evaluation (a r c μ d ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (poleChart a r c μ d) ζ ≐ qmul a (evaluate (poleGerm r c d) (qmul μ ζ)) :=
  (dilation_evaluation _ d μ ζ ((scaled_length _ _).eqTrans (pole_germ_length r c d))).eqTrans
    (evaluation_linearity _ _ _)

/-- **The error of the chart at a point** of `|ζ| ≤ ρ/S`, `(U/V)·(ρ/S) ≤ e/(J·F)`. -/
theorem pole_chart_error (a r c μ d e F M J U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (ha : Γ ⊢[PRAAx] bounded a M one)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(J*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (qmul a (reciprocal (qsub (qadd c (qmul μ ζ)) r)))
      (evaluate (poleChart a r c μ d) ζ) (M*(two*F)) (e*pw J (succ d)) :=
  distance_congr (.eqRefl _) (pole_chart_evaluation a r c μ d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one
      (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) ha
      (pole_germ_error_sharp r c d e F J (qmul μ ζ) he hF hJ far
        (chart_point_small μ e F J U V ρ S ζ hF (le_trans Common.one_le_two hJ) hV hS hμ reach hζ)))

theorem pole_chart_cap_point (a r c μ d e F M U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (ha : Γ ⊢[PRAAx] bounded a M one)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (poleChart a r c μ d) ζ) (M*(num 3*F)) e :=
  bound_congr (pole_chart_evaluation a r c μ d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left he ha
      (pole_germ_cap_point r c d e F (qmul μ ζ) he hF far
        (chart_point_inner μ e F U V ρ S ζ hF hV hS hμ reach hζ)))

/-- **The cap of the chart** on `|ζ| ≤ ρ/S`, if `(U/V)·(ρ/S) ≤ e/(2F)`. -/
theorem pole_chart_cap (a r c μ d e F M U V ρ S : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (ha : Γ ⊢[PRAAx] bounded a M one)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S))) :
    Γ ⊢[PRAAx] diskCap (poleChart a r c μ d) ρ S (M*(num 3*F)) e := by
  unfold diskCap
  ipra_enter [hz] with [he, hF, hV, hS, far, ha, hμ, reach]
  exact pole_chart_cap_point _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hV hS far ha hμ reach hz

/-- **The cap of the chart on `|ζ| ≤ ρ`, with denominator one**: every `Aq ≥ M·3F`. -/
theorem pole_radius_cap (a r c μ d e F M U V ρ Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (ha : Γ ⊢[PRAAx] bounded a M one)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*one)))
    (hA : Γ ⊢[PRAAx] le (M*(num 3*F)) Aq) :
    Γ ⊢[PRAAx] diskCap (poleChart a r c μ d) ρ one Aq one :=
  disk_cap_mono _ _ _ (M*(num 3*F)) e Aq one he (le_refl one)
    (le_trans (mul_le_mul_right one hA) (mul_le_mul_left Aq he))
    (pole_chart_cap a r c μ d e F M U V ρ one he hF hV (le_refl one) far ha hμ reach)

/-! ### Two values near one model value -/

/-- Two values within `A/B'` and `A/B` of two equal model values, with `A·2^(k+1) ≤ B'` and
`A·2^(k+1) ≤ B`, are within `2^-k` of each other. -/
theorem overlap_of_model (m' m x y A B' B k : PTm n) (hB' : Γ ⊢[PRAAx] le one B')
    (hB : Γ ⊢[PRAAx] le one B) (hm : Γ ⊢[PRAAx] m' ≐ m)
    (h' : Γ ⊢[PRAAx] distanceBounded m' x A B') (h : Γ ⊢[PRAAx] distanceBounded m y A B)
    (prec' : Γ ⊢[PRAAx] le (A*unit (succ k)) B') (prec : Γ ⊢[PRAAx] le (A*unit (succ k)) B) :
    Γ ⊢[PRAAx] distanceBounded x y one (unit k) :=
  let hk := unit_positive (Γ := Γ) (succ k)
  distance_radius_mono _ _ (one+one) (unit (succ k)) one (unit k) hk (unit_positive k)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit k ≐ (one+one)*unit k)
      ((one_mul _).eqTrans (unit_succ k)).eqSymm (le_refl (two*unit k)))
    (distance_triangle_same _ _ _ one one (unit (succ k)) hk
      (distance_symmetric _ _ _ _ hk
        (distance_radius_mono _ _ _ _ one (unit (succ k)) hB' hk
          (le_congr (.eqRefl _) (one_mul _).eqSymm prec') h'))
      (distance_congr hm.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono _ _ _ _ one (unit (succ k)) hB hk
          (le_congr (.eqRefl _) (one_mul _).eqSymm prec) h)))

/-! ### The change of centre -/

/-- The change of centre at one chart point, the new chart read on `|ζ| ≤ 1/8`. -/
theorem pole_overlap_point (a r c c' μ d d' e F M U V J k v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (far' : Γ ⊢[PRAAx] lower (qsub c' r) e F)
    (ha : Γ ⊢[PRAAx] bounded a M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le ((M*(two*F))*unit (succ k)) (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le ((M*(two*F))*unit (succ k)) (e*pw J (succ d')))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (poleChart a r c' μ d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (poleChart a r c μ d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) :=
  let h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  let hz : Γ ⊢[PRAAx] qadd c' (qmul μ (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul μ (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c μ v).eqSymm
  overlap_of_model _ _ _ _ (M*(two*F)) (e*pw J (succ d')) (e*unit (succ d)) k
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _))
    (positive_product _ _ he (unit_positive _))
    (qmul_congr (.eqRefl a) (reciprocal_congr (qsub_congr hz (.eqRefl r))))
    (pole_chart_error a r c' μ d' e F M J U V (one*one) (num 8*one) _ he hF hJ hV
      (positive_product _ _ h8 (le_refl one)) far' ha hμ
      (le_congr (by ipra_ring) (by ipra_ring) reachJ)
      (bounded_product _ v one (num 8) one one h8 (le_refl one) (radius_bounded one (num 8) h8) hv))
    (pole_chart_error a r c μ d e F M two U V (num 3) (num 4) _ he hF (le_refl two) hV
      four_positive far ha hμ reach (wide_of_overlap _ (old_point_bound v hv)))
    prec' prec

/-- **The change of centre of the charts of one scaled pole, with a low degree at the new centre.**
If `c' = c + μ/2`, both centres are at distance at least `e/F` from `r`, `|a| ≤ M`, `|μ| ≤ U/V`
with `(U/V)·(3/4) ≤ e/(2F)` and `(U/V)·(1/8) ≤ e/(J·F)`, `J ≥ 2`, and
`M·2F·2^(k+1) ≤ e·2^(d+1)`, `M·2F·2^(k+1) ≤ e·J^(d'+1)`, the chart of degree `d'` at `c'` and the
chart of degree `d` at `c` satisfy the change of centre with error `2^-k`. -/
theorem pole_overlap (a r c c' μ d d' e F M U V J k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (far' : Γ ⊢[PRAAx] lower (qsub c' r) e F)
    (ha : Γ ⊢[PRAAx] bounded a M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le ((M*(two*F))*unit (succ k)) (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le ((M*(two*F))*unit (succ k)) (e*pw J (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (poleChart a r c' μ d') (poleChart a r c μ d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hJ, hV, far, far', ha, hstep, hμ, reach, reachJ, prec, prec']
  exact pole_overlap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hJ hV far far' ha hstep hμ
    reach reachJ prec prec' hv

/-! ### The chart at zero -/

/-- **The chart at zero against the pole at the centre**: `|a/(c − r) − poleChart(0)| ≤
M·2F/(e·J^(d+1))` for every `J ≥ 2`. -/
theorem pole_chart_zero (a r c μ d e F M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (ha : Γ ⊢[PRAAx] bounded a M one) :
    Γ ⊢[PRAAx] distanceBounded (qmul a (reciprocal (qsub c r)))
      (evaluate (poleChart a r c μ d) qzero) (M*(two*F)) (e*pw J (succ d)) :=
  have hz : Γ ⊢[PRAAx] qadd c (qmul μ qzero) ≐ c := by ipra_gauss_eq with [hc]
  distance_congr (qmul_congr (.eqRefl a) (reciprocal_congr (qsub_congr hz (.eqRefl r))))
    (pole_chart_evaluation a r c μ d qzero).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one
      (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) ha
      (pole_germ_error_sharp r c d e F J (qmul μ qzero) he hF hJ far
        (bound_congr (qmul_zero_right μ).eqSymm (.eqRefl _) (.eqRefl _)
          (GaussianMonicResidualRadius.zero_bounded e (J*F) (by ipra_pos [hJ, hF])))))

#print axioms pole_chart_error
#print axioms pole_chart_cap
#print axioms overlap_of_model
#print axioms pole_overlap
#print axioms pole_chart_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelPole
