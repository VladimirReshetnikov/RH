import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainModel
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The germ of the rational model on a small disk, and the change of centre at a low degree

`ModelGermWeighted.model_germ_error` bounds the error of the model germ of degree `d` by
`A/(e·2^(d+1))` on the whole disk `|w| ≤ δ/2` (`δ = e/F` the separation, `A = (N_u + N_t + M)·2F`):
the ratio `|w|/δ ≤ 1/2` gives the factor `1/2` per degree. The continuation reads the germ of the
stage `t+1`, at the demand `k`, only on the inner disk `|ζ| ≤ 1/8` of its chart, with the degree
`d' = ⌊k/5⌋ ∸ 1`, and asks the error `2^(−(k+2))`: `1/2` per degree is not enough
(`A·2^(k+3) ≤ e·2^(d'+1)` fails for every separation that the path can have). On a small disk the
ratio is small. For a natural number `J ≥ 2` and `|w| ≤ δ/J`:

* `pole_small_sharp`: `|w|/|c − r| ≤ 1/J`;
* `pole_germ_error_sharp`: `|1/((c + w) − r) − poleGerm r c d (w)| ≤ 2F/(e·J^(d+1))`;
* `root_sum_germ_error_sharp`, `model_germ_error_sharp`, `model_chart_error_sharp`: the same for
  the germ of a root sum, of the weighted model, and for the model chart at a chart point `ζ` with
  `|m·ζ| ≤ δ/J`: the error is `A/(e·J^(d+1))`;
* `sharp_overlap`: **the change of centre between model charts, with a low degree at the new
  centre.** If `c' = c + m/2`, both centres are separated, `(U/V)·(3/4) ≤ e/(2F)`,
  `(U/V)·(1/8) ≤ e/(J·F)`, and

      `A·2^(k+1) ≤ e·2^(d+1)`,   `A·2^(k+1) ≤ e·J^(d'+1)`,

  then `chartOverlap (modelChart … c' m d') (modelChart … c m d) k`. The old chart is read on
  `|ζ| ≤ 3/4`, where only the factor `1/2` per degree is available; the new chart is read on
  `|ζ| ≤ 1/8`, where the factor is `1/J`.

With `(U/V)·32 ≤ e/(2F)` (the reach of the cap on `|ζ| ≤ 32`) one may take `J = 512`.

Not proved here: the separations, the residue bound, the step, the bound of `m`, the two reaches,
`2 ≤ J` and the two precision relations are hypotheses (named arguments).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinSharp

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul subst_qadd subst_qmul)
open GaussianRationalLowerBounds (lower lower_congr subst_lower inverse_bound
  reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative subst_bounded subst_qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_negative bounded_power
  bounded_product)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalTranslation (evaluate_congr)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open LogDerivGermOverlap (old_point_bound)
open ChartDictionaryAffine (chart_point_shift)
open PrimeWindowTowerModelTableSum (table_sum_distance)
open PrimeWindowTowerModelReciprocal (reciprocal_table_identity)
open WeightedContourTables (polyTable)
open WeightedContourNode (residue subst_residue)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open ModelGermPole (poleGerm poleFactor pole_factor_length pole_factor_evaluation pole_guard
  against_model reciprocal_congr unit_succ)
open ModelGermRootSum (rootSumGerm poleRowF row_lengths row_at germData)
open ModelGermWeighted (weightedSum modelGerm model_germ_evaluation)
open ModelGermChart (modelChart subst_modelChart model_chart_evaluation model_chart_error
  weighted_sum_congr)
open AgreementChainModel (wide_of_overlap four_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One pole -/

/-- **The defect on a small disk.** `|1 − ((c + w) − r)/(c − r)| = |w|/|c − r| ≤ 1/J` on
`|w| ≤ e/(J·F)`. -/
theorem pole_small_sharp (r c e F J w : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hJ : Γ ⊢[PRAAx] le one J) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate (poleFactor r c) w) (reciprocal (qsub c r))))
      one J := by
  have hJF := positive_product J F hJ hF
  have hid := reciprocal_identity_of_lower (qsub c r) e F he hF far
  have hval := pole_factor_evaluation (Γ := Γ) r c w
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
    (bounded_negative _ one J hJ
      (bounded_radius_mono _ (e*F) (J*F*e) one J (positive_product _ _ hJF he) hJ
        (le_of_eq_add (d := zero) (by ipra_ring))
        (bounded_product w _ e (J*F) F e hJF he hw (inverse_bound (qsub c r) e F he hF far))))

/-- A point of `|w| ≤ e/(J·F)`, `J ≥ 2`, is a point of `|w| ≤ e/(2F)`. -/
theorem small_inner (e F J w : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hw : Γ ⊢[PRAAx] bounded w e (J*F)) : Γ ⊢[PRAAx] bounded w e (two*F) :=
  bounded_radius_mono _ e (J*F) e (two*F)
    (positive_product J F (le_trans Common.one_le_two hJ) hF)
    (positive_product two F Common.one_le_two hF)
    (mul_le_mul_left e (mul_le_mul_right F hJ)) hw

/-- **The error of the pole germ on a small disk.** For `|c − r| ≥ e/F` and `|w| ≤ e/(J·F)`,
`|1/((c + w) − r) − poleGerm r c d (w)| ≤ 2F/(e·J^(d+1))`. -/
theorem pole_germ_error_sharp (r c d e F J w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (qadd c w) r)) (evaluate (poleGerm r c d) w)
      (two*F) (e*pw J (succ d)) :=
  let hJ1 := le_trans Common.one_le_two hJ
  let h2F := positive_product two F Common.one_le_two hF
  let value := pole_factor_evaluation (Γ := Γ) r c w
  distance_congr (reciprocal_congr value) (.eqRefl _) (one_mul _) (mul_comm _ _)
    (against_model _ _ _ e (two*F) one (pw J (succ d)) he h2F (pw_one_le hJ1 _)
      (lower_congr value.eqSymm (.eqRefl _) (.eqRefl _)
        (pole_guard r c e F w hF far (small_inner e F J w hF hJ hw)))
      (reciprocal_table_identity (poleFactor r c) one d (reciprocal (qsub c r)) w
        (pole_factor_length r c))
      (bound_congr (.eqRefl _) (pw_base_one (succ d)) (.eqRefl _)
        (bounded_power _ one J (succ d) hJ1 (pole_small_sharp r c e F J w he hF hJ1 far hw))))

/-! ### The root sum and the weighted model -/

/-- **The error of the germ of the root sum on a small disk.** -/
theorem root_sum_germ_error_sharp (R N c d e F J w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R N (qadd c w)) (evaluate (rootSumGerm R N c d) w)
      (N*(two*F)) (e*pw J (succ d)) :=
  table_sum_distance poleRowF row_lengths rootBody N (pairT R (qadd c w)) (germData R c d) w
    (two*F) (e*pw J (succ d))
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _))
    (distance_congr (term_at R (qadd c w) _).eqSymm
      (evaluate_congr (row_at R c d _) (.eqRefl w)).eqSymm (.eqRefl _) (.eqRefl _)
      (pole_germ_error_sharp (entry R _) c d e F J w he.wk hF.wk hJ.wk
        (factor_at R c e F _ far.wk (le_trans Prf.hyp0 hN.wk)) hw.wk))

private theorem error_core (Su St P gu gt a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qsub Su gu) (qsub gt St)) (qsub a b) ≐
      qsub (qadd (qadd (qsub Su St) P) a)
        (qadd (qadd (qadd gu (qmul (qnegative qone) gt)) P) b) := by
  ipra_gauss_eq

/-- **The error of the model germ on a small disk**: `A/(e·J^(d+1))` for `|w| ≤ e/(J·F)`. -/
theorem model_germ_error_sharp (K rb κ f r0 Ru Rt c d e F M J w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c w))
      (evaluate (modelGerm K rb κ f r0 Ru Rt c d) w)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*pw J (succ d)) := by
  have hden : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)
  have eu := root_sum_germ_error_sharp Ru (length Ru) c d e F J w he hF hJ (le_refl _) farU hw
  have et := distance_symmetric _ _ _ _ hden
    (root_sum_germ_error_sharp Rt (length Rt) c d e F J w he hF hJ (le_refl _) farT hw)
  have eb : Γ ⊢[PRAAx] distanceBounded
      (qmul (residue K rb f r0) (reciprocal (qsub (qadd c w) rb)))
      (qmul (residue K rb f r0) (evaluate (poleGerm rb c d) w)) (M*(two*F)) (e*pw J (succ d)) :=
    distance_mul_left_one hden hres (pole_germ_error_sharp rb c d e F J w he hF hJ farB hw)
  exact distance_congr (.eqRefl _) (model_germ_evaluation K rb κ f r0 Ru Rt c d w hd).eqSymm
    (.eqRefl _) (.eqRefl _)
    (bound_congr
      (error_core (rootSum Ru (length Ru) (qadd c w)) (rootSum Rt (length Rt) (qadd c w))
        (evaluate (polyTable K rb κ f r0) (qadd c w)) (evaluate (rootSumGerm Ru (length Ru) c d) w)
        (evaluate (rootSumGerm Rt (length Rt) c d) w)
        (qmul (residue K rb f r0) (reciprocal (qsub (qadd c w) rb)))
        (qmul (residue K rb f r0) (evaluate (poleGerm rb c d) w)))
      (.eqRefl _) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hden (bounded_sum_same _ _ _ _ _ hden eu et) eb))

/-! ### The chart -/

/-- A chart point of `|ζ| ≤ ρ/S` lies in `|w| ≤ e/(J·F)` if `(U/V)·(ρ/S) ≤ e/(J·F)`. -/
theorem chart_point_small (m e F J U V ρ S ζ : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hJ : Γ ⊢[PRAAx] le one J) (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(J*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) : Γ ⊢[PRAAx] bounded (qmul m ζ) e (J*F) :=
  bounded_radius_mono _ (U*ρ) (V*S) e (J*F) (positive_product _ _ hV hS)
    (positive_product J F hJ hF) reach (bounded_product m ζ U V ρ S hV hS hm hζ)

/-- **The error of the model chart at a point of a small disk.** -/
theorem model_chart_error_sharp (K rb κ f r0 Ru Rt c m d e F M J U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le one d) (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(J*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c (qmul m ζ)))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d) ζ)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*pw J (succ d)) :=
  distance_congr (.eqRefl _) (model_chart_evaluation K rb κ f r0 Ru Rt c m d ζ).eqSymm (.eqRefl _)
    (.eqRefl _)
    (model_germ_error_sharp K rb κ f r0 Ru Rt c d e F M J (qmul m ζ) he hF hJ hd farU farT farB hres
      (chart_point_small m e F J U V ρ S ζ hF (le_trans Common.one_le_two hJ) hV hS hm reach hζ))

/-! ### The change of centre -/

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_pos

/-- The change of centre at one chart point, the new chart read on `|ζ| ≤ 1/8`. -/
theorem sharp_overlap_point (K rb κ f r0 Ru Rt c c' m d d' e F M U V J k v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le one d) (hd' : Γ ⊢[PRAAx] le one d') (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*pw J (succ d')))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (modelChart K rb κ f r0 Ru Rt c' m d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have hJ1 := le_trans Common.one_le_two hJ
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have hden' : Γ ⊢[PRAAx] le one (e*pw J (succ d')) := positive_product _ _ he (pw_one_le hJ1 _)
  have hk := unit_positive (Γ := Γ) (succ k)
  have hz : Γ ⊢[PRAAx] qadd c' (qmul m (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c m v).eqSymm
  have hnew : Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) (one*one) (num 8*one) :=
    bounded_product _ v one (num 8) one one eight_positive (le_refl one)
      (radius_bounded one (num 8) eight_positive) hv
  have new := model_chart_error_sharp K rb κ f r0 Ru Rt c' m d' e F M J U V (one*one) (num 8*one) _
    he hF hJ hd' hV (positive_product _ _ eight_positive (le_refl one)) farU' farT' farB' hres hm
    (le_congr (by ipra_ring) (by ipra_ring) reachJ) hnew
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

/-- **The change of centre of the germs of the weighted model, with a low degree at the new
centre.** With `A = (N_u + N_t + M)·2F`: if `c' = c + m/2`, both centres are at distance at least
`e/F` from every pole, `|m| ≤ U/V` with `(U/V)·(3/4) ≤ e/(2F)` and `(U/V)·(1/8) ≤ e/(J·F)`,
`J ≥ 2`, and `A·2^(k+1) ≤ e·2^(d+1)`, `A·2^(k+1) ≤ e·J^(d'+1)`, the model chart of degree `d'` at
`c'` and the model chart of degree `d` at `c` satisfy the change of centre with error `2^-k`. -/
theorem sharp_overlap (K rb κ f r0 Ru Rt c c' m d d' e F M U V J k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le one d) (hd' : Γ ⊢[PRAAx] le one d') (hV : Γ ⊢[PRAAx] le one V)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (farU' : Γ ⊢[PRAAx] factorsApart Ru c' e F) (farT' : Γ ⊢[PRAAx] factorsApart Rt c' e F)
    (farB' : Γ ⊢[PRAAx] lower (qsub c' rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hm : Γ ⊢[PRAAx] bounded m U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (((length Ru*(two*F)+length Rt*(two*F))+M*(two*F))*unit (succ k))
      (e*pw J (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (modelChart K rb κ f r0 Ru Rt c' m d')
      (modelChart K rb κ f r0 Ru Rt c m d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hJ, hd, hd', hV, farU, farT, farB, farU', farT', farB', hres, hstep,
    hm, reach, reachJ, prec, prec'] using [subst_length, subst_factorsApart, subst_lower, subst_qsub,
    subst_bounded, subst_residue, subst_modelChart, subst_qadd, subst_qmul,
    LogDerivGermOverlap.subst_half, PTm.subst_num, subst_unit, subst_radiusPoint]
  exact sharp_overlap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hJ hd hd' hV farU farT
    farB farU' farT' farB' hres hstep hm reach reachJ prec prec' hv

#print axioms pole_germ_error_sharp
#print axioms model_chart_error_sharp
#print axioms sharp_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinSharp
