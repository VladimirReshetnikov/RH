import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainTable

/-! Continue the agreement of a polynomial and the weighted model
by a small step in any direction. The two chart coordinates use the same
scale. The step vector can vary from point to point, so this transfer
also works at corners of the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourChartStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainExit (chainPoint)
open AgreementChainModel (centreApart modelRadius modelCap four_positive)
open AgreementChainTable (table_point)
open ChartDictionaryAffine (chartTable chart_evaluation chart_length centreCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate qzero qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open ModelGermChart (modelChart model_chart_length model_chart_error)
open ModelGermPole (unit_succ)
open ModelGermWeighted (weightedSum)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)
open WideTransformPair (stepDemand pairRows pair_rows_of_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For |t| ≤ 1/4 the inner disk of the next chart lies inside
the image of the old chart under the rotated point formula. -/
def turn (t v : PTm n) :=
  qadd (qmul (radiusPoint two one) t) (qmul (radiusPoint one (num 4)) v)

theorem turn_bound (t v : PTm n)
    (ht : Γ ⊢[PRAAx] bounded t one (num 4)) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (turn t v) one one := by
  unfold turn
  ipra_bound_arith with [ht,hv,radius_bounded two one (le_refl one),radius_bounded one (num 4) four_positive]

theorem turn_point (c m t v : PTm n) :
    Γ ⊢[PRAAx] qadd c (qmul m (chainPoint (turn t v) qzero)) ≐
      qadd (qadd c (qmul m t)) (qmul m (qmul (radiusPoint one (num 8)) v)) := by
  ipra_gauss_eq using [turn,chainPoint,radiusPoint,radiusNumerator]

def rows (P N K rb κ f r0 Ru Rt c m p : PTm n) :=
  pairRows (chartTable P N c m) (modelChart K rb κ f r0 Ru Rt c m N) N p

ipra_subst rows
ipra_subst centreApart

/-- Here the scale m has norm at most 1/(2F), while the pole
clearance is 1/F. The degree condition is independent of t and v. -/
theorem point (P N K rb κ f r0 Ru Rt c c' m t F M L B p k v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hm : Γ ⊢[PRAAx] bounded m one (two*F))
    (ht : Γ ⊢[PRAAx] bounded t one (num 4)) (step : Γ ⊢[PRAAx] qadd c (qmul m t) ≐ c')
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (next : Γ ⊢[PRAAx] centreApart rb Ru Rt c' one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (poly : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c one (two*F) L one)
    (cap : Γ ⊢[PRAAx] centreCap P c one (two*F) B one)
    (clock : Γ ⊢[PRAAx] le (stepDemand (B+modelCap Ru Rt one F M L) N k) p)
    (degree : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (one*unit (succ N)))
    (obs : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c m p)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    let ζ := qmul (radiusPoint one (num 8)) v
    Γ ⊢[PRAAx] distanceBounded (evaluate (chartTable P N c' m) ζ)
      (evaluate (modelChart K rb κ f r0 Ru Rt c' m N) ζ) one (unit k) := by
  intro ζ
  have h2 := Common.one_le_mul _ _ Common.one_le_two hF
  have reach : Γ ⊢[PRAAx] le (one*num 3*(two*F)) (one*((two*F)*num 4)) := by ipra_le!
  have old := table_point P N K rb κ f r0 Ru Rt c m p one F M L one (two*F) one (two*F)
    B _ k (turn t v) qzero (le_refl _) hF hN h2 far res poly hm reach (le_refl _) hP h2 reach cap
    clock degree obs (turn_bound t v ht hv) (by ipra_bound_arith)
  have move := (turn_point (Γ := Γ) c m t v).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr step (.eqRefl _))
  have fromOld : Γ ⊢[PRAAx] distanceBounded (evaluate (chartTable P N c' m) ζ)
      (weightedSum K rb κ f r0 Ru Rt (qadd c' (qmul m ζ))) one (unit (succ k)) := by
    exact distance_congr
      ((GaussianRationalTranslation.evaluate_congr (.eqRefl P) move).eqTrans
        (chart_evaluation P N c' m ζ hP).eqSymm)
      (ModelGermChart.weighted_sum_congr move) (.eqRefl _) (.eqRefl _) old
  have hz : Γ ⊢[PRAAx] bounded ζ (num 3) (num 4) := by
    unfold ζ
    ipra_bound_arith with [hv,radius_bounded one (num 8) (by ipra_pos)]
  have hk := unit_positive (Γ := Γ) (succ k)
  have paid : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (succ k)) (one*(one*unit (succ N))) := by
    have e := (congrAp2 powF (show Γ ⊢[PRAAx] k+two ≐ succ (succ k) by ipra_ring)
      (.eqRefl two)).eqTrans (unit_succ (succ k))
    have grow := congrMul (.eqRefl (modelRadius Ru Rt F M)) e
    ipra_le! with [degree,grow] using [unit]
  have newer := model_chart_error K rb κ f r0 Ru Rt c' m N one F M one (two*F)
    (num 3) (num 4) ζ (le_refl _) hF hN h2 four_positive next.andE₁ next.andE₂.andE₁
    next.andE₂.andE₂ res hm reach hz
  exact distance_radius_mono _ _ _ _ one (unit k) hk (unit_positive _) (by
      ipra_le! with [unit_succ (Γ := Γ) k])
    (distance_triangle_same _ _ _ one one _ hk fromOld (distance_radius_mono _ _ _ _ one _
      (Common.one_le_mul _ _ (le_refl _) (unit_positive _)) hk paid newer))

/-- The coefficient observation at the next centre. -/
theorem step (P N K rb κ f r0 Ru Rt c c' m t F M L B p k : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hm : Γ ⊢[PRAAx] bounded m one (two*F))
    (ht : Γ ⊢[PRAAx] bounded t one (num 4)) (move : Γ ⊢[PRAAx] qadd c (qmul m t) ≐ c')
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (next : Γ ⊢[PRAAx] centreApart rb Ru Rt c' one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (poly : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c one (two*F) L one)
    (cap : Γ ⊢[PRAAx] centreCap P c one (two*F) B one)
    (clock : Γ ⊢[PRAAx] le (stepDemand (B+modelCap Ru Rt one F M L) N k) p)
    (degree : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (one*unit (succ N)))
    (obs : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c m p) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c' m k := by
  refine pair_rows_of_disk _ _ _ _ (chart_length _ _ _ _) (model_chart_length _ _ _ _ _ _ _ _ _ _) ?_
  ipra_enter [hv] with [hF,hN,hP,hm,ht,move,far,next,res,poly,cap,clock,degree,obs]
    using [modelCap,modelRadius]
  exact point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hN hP hm ht move far next res poly cap
    clock degree obs hv

#print axioms turn_point
#print axioms point
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourChartStep
