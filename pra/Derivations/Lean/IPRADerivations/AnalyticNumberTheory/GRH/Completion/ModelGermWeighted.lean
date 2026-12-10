import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermOverlap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourNode

/-!
# The Taylor germ of the weighted reference model

Notation of `WeightedContourTables` / `WeightedContourNode`: in the coordinate `z` of the chart
(`s = z − r0`, the point `β` at `rb`), the weighted model with its poles displayed is

  `weightedSum K rb κ f r0 Ru Rt z
     = (Σ_u 1/(z − r) − Σ_t 1/(z − r)) + polyTable K rb κ f r0 (z) + residue K rb f r0·(1/(z − rb))`,

the right side of `WeightedContourNode.chart_weighted_model` (`= φ·s(s − 1)·Ψ(s)` where `s ≠ 0, 1, β`;
that identity is applied in `ModelGermChart`). It is a rational function with simple poles at the
entries of `Ru`, `Rt` and at `rb`.

Let `c` be a centre at distance at least `δ = e/F` from every entry of `Ru`, of `Rt` and from `rb`.
`modelGerm K rb κ f r0 Ru Rt c d` is the coefficient table of degree `d ≥ 1`, in the chart variable
`w = z − c`, of

  `rootSumGerm Ru − rootSumGerm Rt + (polySlope·w + polyTable(c)) + residue·poleGerm rb c d`,

assembled by `ChartDictionaryGerms.sumTable` from the germs of `ModelGermRootSum`, `ModelGermPole`
(the polynomial of degree one is exact: `local_poly_evaluation`).

Proved, as object derivations for arbitrary terms in an arbitrary context:

* `model_germ_length`, `model_germ_canonical`: length `d + 1`, canonical coefficients in the format
  of the continuation, with no hypothesis;
* `model_germ_evaluation`: the value, for `d ≥ 1`;
* `model_germ_error`: if `|residue| ≤ M`, then for `|w| ≤ δ/2 = e/(2F)`

      `|weightedSum(c + w) − modelGerm(w)| ≤ (N_u + N_t + M)·2F/(e·2^(d+1))`,

  `N_u = length Ru`, `N_t = length Rt`;
* `model_germ_cap_point`, `model_germ_cap`: if moreover `|polyTable(c + w)| ≤ L` on the disk
  (`ChartDictionaryAffine.centreCap`), then `|modelGerm(w)| ≤ ((N_u + N_t + M)·3F + L·e)/e` there;
* `model_germ`: the four statements together, the approximation as the formula
  `modelApproximation`.

Not proved here: the separations (`farU`, `farT`, `farB`), the bound `M` of the residue (`hres`),
the cap `L` of the polynomial of degree one (`capP`; `WeightedContourTables.poly_table_cap` and
`ChartDictionaryAffine.centre_cap_of_disk` produce it from bounds of the two coefficients), and
`1 ≤ d`, `1 ≤ e`, `1 ≤ F` are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermWeighted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul qadd_canonical
  qmul_canonical)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative subst_bounded subst_qsub)
open GaussianRationalPolynomialBuffers (leftPad subst_leftPad pad_length pad_evaluation)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_negative qone_bounded
  bounded_product_one_left)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeWindowTowerHeadTable (linearTable subst_linearTable linear_length linear_evaluation)
open ChartDictionaryGerms (sumTable subst_sumTable sum_length sum_canonical sum_evaluation)
open ChartDictionaryAffine (centreCap subst_centreCap centre_cap_at)
open ContourJoinAgreement (modelValue)
open WeightedContourTables (polySlope polyConstant polyTable subst_polySlope subst_polyTable)
open WeightedContourNode (residue subst_residue)
open TubeMarksNodes (factorsApart subst_factorsApart)
open ModelGermPole (poleGerm subst_poleGerm pole_germ_length pole_germ_error pole_germ_cap_point)
open ModelGermRootSum (rootSumGerm subst_rootSumGerm root_sum_germ_length root_sum_germ_error
  root_sum_germ_cap_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The function and the tables -/

/-- The weighted model with its poles displayed:
`(Σ_u − Σ_t)(z) + polyTable(z) + residue·(1/(z − rb))`. -/
def weightedSum (K rb κ f r0 Ru Rt z : PTm n) : PTm n :=
  qadd (qadd (modelValue Ru Rt z) (evaluate (polyTable K rb κ f r0) z))
    (qmul (residue K rb f r0) (reciprocal (qsub z rb)))

/-- The polynomial of degree one in the chart variable `w = z − c`: `polySlope·w + polyTable(c)`. -/
def localPoly (K rb κ f r0 c : PTm n) : PTm n :=
  linearTable (polySlope K κ f) (evaluate (polyTable K rb κ f r0) c)

/-- The Taylor table of degree `d` of the weighted model about `c`, in the variable `w = z − c`. -/
def modelGerm (K rb κ f r0 Ru Rt c d : PTm n) : PTm n :=
  sumTable
    (sumTable
      (sumTable (rootSumGerm Ru (length Ru) c d)
        (scaled (rootSumGerm Rt (length Rt) c d) (qnegative qone)) d)
      (leftPad (localPoly K rb κ f r0 c) (pred d)) d)
    (scaled (poleGerm rb c d) (residue K rb f r0)) d

ipra_subst weightedSum [modelValue, subst_length]
ipra_subst localPoly
ipra_subst modelGerm [subst_length]

theorem model_germ_length (K rb κ f r0 Ru Rt c d : PTm n) :
    Γ ⊢[PRAAx] length (modelGerm K rb κ f r0 Ru Rt c d) ≐ succ d :=
  sum_length _ _ d

/-- The germ has canonical coefficients, in the format of the continuation. -/
theorem model_germ_canonical (K rb κ f r0 Ru Rt c d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (modelGerm K rb κ f r0 Ru Rt c d) d J :=
  sum_canonical _ _ d J

/-! ### The polynomial of degree one -/

private theorem linear_core (ν μ c w : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul ν w) (qadd (qmul ν c) μ) ≐ qadd (qmul ν (qadd c w)) μ := by
  ipra_gauss_eq

theorem poly_table_value (K rb κ f r0 z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polyTable K rb κ f r0) z ≐
      qadd (qmul (polySlope K κ f) z) (polyConstant K rb κ f r0) :=
  linear_evaluation _ _ z (qmul_canonical _ _) (qadd_canonical _ _)

/-- `localPoly(w) = polyTable(c + w)`: the polynomial of degree one is recentred exactly. -/
theorem local_poly_evaluation (K rb κ f r0 c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (localPoly K rb κ f r0 c) w ≐ evaluate (polyTable K rb κ f r0) (qadd c w) :=
  (linear_evaluation _ _ w (qmul_canonical _ _) (GaussianFieldTactics.evaluate_canonical _ _)).eqTrans
    ((qadd_congr (.eqRefl _) (poly_table_value K rb κ f r0 c)).eqTrans
      ((linear_core _ _ c w).eqTrans (poly_table_value K rb κ f r0 (qadd c w)).eqSymm))

theorem padded_length (K rb κ f r0 c d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] length (leftPad (localPoly K rb κ f r0 c) (pred d)) ≐ succ d := by
  have e1 : Γ ⊢[PRAAx] pred d+succ one ≐ succ (succ (pred d)) := by ipra_ring
  exact (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (linear_length _ _)).eqTrans
    (e1.eqTrans (congrSucc (Common.pos_of_one_le hd).eqSymm)))

/-! ### The value -/

/-- **The value of the model germ**, for `d ≥ 1`. -/
theorem model_germ_evaluation (K rb κ f r0 Ru Rt c d w : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (modelGerm K rb κ f r0 Ru Rt c d) w ≐
      qadd (qadd (qadd (evaluate (rootSumGerm Ru (length Ru) c d) w)
            (qmul (qnegative qone) (evaluate (rootSumGerm Rt (length Rt) c d) w)))
          (evaluate (polyTable K rb κ f r0) (qadd c w)))
        (qmul (residue K rb f r0) (evaluate (poleGerm rb c d) w)) :=
  (sum_evaluation _ _ d w (sum_length _ _ d)
      ((scaled_length _ _).eqTrans (pole_germ_length rb c d))).eqTrans
    (qadd_congr
      ((sum_evaluation _ _ d w (sum_length _ _ d) (padded_length K rb κ f r0 c d hd)).eqTrans
        (qadd_congr
          ((sum_evaluation _ _ d w (root_sum_germ_length Ru (length Ru) c d)
              ((scaled_length _ _).eqTrans (root_sum_germ_length Rt (length Rt) c d))).eqTrans
            (qadd_congr (.eqRefl _) (evaluation_linearity _ _ w)))
          ((pad_evaluation _ _ w).eqTrans (local_poly_evaluation K rb κ f r0 c w))))
      (evaluation_linearity _ _ w))

/-! ### The error -/

private theorem error_core (Su St P gu gt a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qsub Su gu) (qsub gt St)) (qsub a b) ≐
      qsub (qadd (qadd (qsub Su St) P) a)
        (qadd (qadd (qadd gu (qmul (qnegative qone) gt)) P) b) := by
  ipra_gauss_eq

/-- **The error of the model germ.** If `c` is at distance at least `e/F` from every entry of
`Ru`, of `Rt` and from `rb`, and `|residue| ≤ M`, then for `|w| ≤ e/(2F)` the germ is within
`(N_u + N_t + M)·2F/(e·2^(d+1))` of the weighted model at `c + w`. -/
theorem model_germ_error (K rb κ f r0 Ru Rt c d e F M w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c w))
      (evaluate (modelGerm K rb κ f r0 Ru Rt c d) w)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit (succ d)) := by
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have eu := root_sum_germ_error Ru (length Ru) c d e F w he hF (le_refl _) farU hw
  have et := distance_symmetric _ _ _ _ hden
    (root_sum_germ_error Rt (length Rt) c d e F w he hF (le_refl _) farT hw)
  have eb : Γ ⊢[PRAAx] distanceBounded
      (qmul (residue K rb f r0) (reciprocal (qsub (qadd c w) rb)))
      (qmul (residue K rb f r0) (evaluate (poleGerm rb c d) w)) (M*(two*F)) (e*unit (succ d)) :=
    distance_mul_left_one hden hres (pole_germ_error rb c d e F w he hF farB hw)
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

/-! ### The cap -/

private theorem unit_scale (L e : PTm n) : Γ ⊢[PRAAx] le (L*e) ((L*e)*one) :=
  le_of_eq_add (d := zero) (by ipra_ring)

/-- **The cap of the model germ at a point.** -/
theorem model_germ_cap_point (K rb κ f r0 Ru Rt c d e F M L w : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (modelGerm K rb κ f r0 Ru Rt c d) w)
      (((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)) e := by
  have gu := root_sum_germ_cap_point Ru (length Ru) c d e F w he hF (le_refl _) farU hw
  have gt : Γ ⊢[PRAAx] bounded
      (qmul (qnegative qone) (evaluate (rootSumGerm Rt (length Rt) c d) w))
      (length Rt*(num 3*F)) e :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one_left he (bounded_negative qone one one (le_refl one) qone_bounded)
        (root_sum_germ_cap_point Rt (length Rt) c d e F w he hF (le_refl _) farT hw))
  have pl : Γ ⊢[PRAAx] bounded (evaluate (polyTable K rb κ f r0) (qadd c w)) (L*e) e :=
    bounded_radius_mono _ L one (L*e) e (le_refl one) he (unit_scale L e)
      (centre_cap_at _ _ _ _ _ _ w capP hw)
  have pb : Γ ⊢[PRAAx] bounded (qmul (residue K rb f r0) (evaluate (poleGerm rb c d) w))
      (M*(num 3*F)) e :=
    bounded_product_one_left he hres (pole_germ_cap_point rb c d e F w he hF farB hw)
  exact bound_congr (model_germ_evaluation K rb κ f r0 Ru Rt c d w hd).eqSymm (.eqRefl _)
    (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ he
      (bounded_sum_same _ _ _ _ _ he (bounded_sum_same _ _ _ _ _ he gu gt) pl) pb)

/-- **The cap of the model germ** on the disk `|w| ≤ e/(2F)`. -/
theorem model_germ_cap (K rb κ f r0 Ru Rt c d e F M L : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one) :
    Γ ⊢[PRAAx] diskCap (modelGerm K rb κ f r0 Ru Rt c d) e (two*F)
      (((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)) e := by
  unfold diskCap
  ipra_enter [hw] with [he, hF, hd, farU, farT, farB, hres, capP] using [subst_length,
    subst_factorsApart, subst_lower, subst_qsub, subst_bounded, subst_residue, subst_centreCap,
    subst_polyTable, subst_modelGerm, PTm.subst_num]
  exact model_germ_cap_point _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hd farU farT farB hres capP hw

/-! ### The germ -/

/-- `|weightedSum(c + w) − G(w)| ≤ A/B` for every `w` with `|w| ≤ ρ/S`. -/
def modelApproximation (G K rb κ f r0 Ru Rt c ρ S A B : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift ρ) (Syn.shift S) ⟶
    distanceBounded
      (weightedSum (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift r0)
        (Syn.shift Ru) (Syn.shift Rt) (qadd (Syn.shift c) (var 0)))
      (evaluate (Syn.shift G) (var 0)) (Syn.shift A) (Syn.shift B))
ipra_subst modelApproximation [Syn.shift_subst,Syn.subst_shift]

theorem model_approximation_at (G K rb κ f r0 Ru Rt c ρ S A B w : PTm n)
    (h : Γ ⊢[PRAAx] modelApproximation G K rb κ f r0 Ru Rt c ρ S A B)
    (hw : Γ ⊢[PRAAx] bounded w ρ S) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c w)) (evaluate G w) A B := by
  ipra_elim h at w with [hw] using [modelApproximation]

theorem model_germ_approximation (K rb κ f r0 Ru Rt c d e F M : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one) :
    Γ ⊢[PRAAx] modelApproximation (modelGerm K rb κ f r0 Ru Rt c d) K rb κ f r0 Ru Rt c e (two*F)
      ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit (succ d)) := by
  unfold modelApproximation
  ipra_enter [hw] with [he, hF, hd, farU, farT, farB, hres] using [subst_length,
    subst_factorsApart, subst_lower, subst_qsub, subst_bounded, subst_residue, subst_modelGerm,
    subst_unit]
  exact model_germ_error _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hd farU farT farB hres hw

/-- **The germ of the weighted reference model.** -/
theorem model_germ (K rb κ f r0 Ru Rt c d e F M L : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (farU : Γ ⊢[PRAAx] factorsApart Ru c e F) (farT : Γ ⊢[PRAAx] factorsApart Rt c e F)
    (farB : Γ ⊢[PRAAx] lower (qsub c rb) e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one) :
    Γ ⊢[PRAAx] (length (modelGerm K rb κ f r0 Ru Rt c d) ≐ succ d) ⋏
      canonicalCoefficients (modelGerm K rb κ f r0 Ru Rt c d) d (succ d) ⋏
      modelApproximation (modelGerm K rb κ f r0 Ru Rt c d) K rb κ f r0 Ru Rt c e (two*F)
        ((length Ru*(two*F)+length Rt*(two*F))+M*(two*F)) (e*unit (succ d)) ⋏
      diskCap (modelGerm K rb κ f r0 Ru Rt c d) e (two*F)
        (((length Ru*(num 3*F)+length Rt*(num 3*F))+L*e)+M*(num 3*F)) e :=
  .andI (model_germ_length K rb κ f r0 Ru Rt c d)
    (.andI (model_germ_canonical K rb κ f r0 Ru Rt c d (succ d))
      (.andI (model_germ_approximation K rb κ f r0 Ru Rt c d e F M he hF hd farU farT farB hres)
        (model_germ_cap K rb κ f r0 Ru Rt c d e F M L he hF hd farU farT farB hres capP)))

#print axioms model_germ_error
#print axioms model_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermWeighted
