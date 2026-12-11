import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepDegree

/-! Start the comparison at a single physical disk. On radius
1/(16F) around the physical point 2 it suffices to approximate the
weighted model within 2^−(p+1). One degree payment gives the other
half of the initial error from the model's Taylor remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainModel (centreApart modelRadius)
open ChartDictionaryAffine (chartTable chart_length chart_evaluation)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open ModelGermChart (modelChart model_chart_error model_chart_length)
open ModelGermPole (unit_succ)
open ModelGermWeighted (weightedSum)
open RHContourChartStep (rows)
open RHContourSegment (scale)
open RHContourSweepDegree (enough pay)
open WeightedContourNode (residue)
open WideTransformPair (pair_rows_of_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seed (P K rb κ f r0 Ru Rt c F p : PTm n) : Fm PTm n :=
  .all (bounded (var 0) one (num 16*Syn.shift F) ⟶
    distanceBounded (evaluate (Syn.shift P) (qadd (Syn.shift c) (var 0)))
      (weightedSum (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f)
        (Syn.shift r0) (Syn.shift Ru) (Syn.shift Rt) (qadd (Syn.shift c) (var 0)))
      one (unit (succ (Syn.shift p))))

ipra_subst seed [Syn.shift_subst,Syn.subst_shift]

theorem point (P N K rb κ f r0 Ru Rt c F M p v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (degree : Γ ⊢[PRAAx] enough Ru Rt F M N p)
    (approx : Γ ⊢[PRAAx] seed P K rb κ f r0 Ru Rt c F p)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    let ζ := qmul (radiusPoint one (num 8)) v
    Γ ⊢[PRAAx] distanceBounded (evaluate (chartTable P N c (scale F)) ζ)
      (evaluate (modelChart K rb κ f r0 Ru Rt c (scale F) N) ζ) one (unit p) := by
  intro ζ
  have h2 := Common.one_le_mul _ _ Common.one_le_two hF
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_pos
  have hm : Γ ⊢[PRAAx] bounded (scale F) one (two*F) := radius_bounded _ _ h2
  have hz : Γ ⊢[PRAAx] bounded ζ one (num 8) := by
    unfold ζ
    ipra_bound_arith with [hv,radius_bounded one (num 8) h8]
  have hw : Γ ⊢[PRAAx] bounded (qmul (scale F) ζ) one (num 16*F) := by
    ipra_bound_arith with [hm,hz,hF]
  ipra_specialize approx at (qmul (scale F) ζ) as a with [hw] using [seed]
  have b := model_chart_error K rb κ f r0 Ru Rt c (scale F) N one F M one (two*F) one (num 8)
    ζ (le_refl _) hF hN h2 h8 far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ res hm (by ipra_le!) hz
  have hp := unit_positive (Γ := Γ) (succ p)
  have cost := pay _ _ _ _ _ _ p degree (le_refl _)
  have grow := pw_le_pw_exp Common.one_le_two
    (show Γ ⊢[PRAAx] le (succ p) (p+two) by ipra_le!)
  have paid := le_trans (mul_le_mul_left _ grow) cost
  exact distance_radius_mono _ _ _ _ one (unit p) hp (unit_positive _)
    (by ipra_le! with [unit_succ (Γ := Γ) p])
    (distance_triangle_same _ _ _ one one _ hp
      (distance_congr (chart_evaluation _ _ _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) a)
      (distance_radius_mono _ _ _ _ one _ (Common.one_le_mul _ _ (le_refl _) (unit_positive _)) hp
        (le_congr (.eqRefl _) (one_mul _).eqSymm paid) b))

theorem start (P N K rb κ f r0 Ru Rt c F M p : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (degree : Γ ⊢[PRAAx] enough Ru Rt F M N p)
    (approx : Γ ⊢[PRAAx] seed P K rb κ f r0 Ru Rt c F p) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c (scale F) p := by
  refine pair_rows_of_disk _ _ _ _ (chart_length _ _ _ _) (model_chart_length _ _ _ _ _ _ _ _ _ _) ?_
  ipra_enter [hv] with [hF,hN,hP,far,res,degree,approx]
  exact point _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hN hP far res degree approx hv

#print axioms point
#print axioms start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeed
