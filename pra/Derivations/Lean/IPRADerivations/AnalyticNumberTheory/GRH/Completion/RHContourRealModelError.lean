import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelGerms
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Approximation of the regularized model by a real continuation chart.
The root-sum product and its finite truncation have separate error terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelError

open_ipra
open LeanProofs.IPRA.Analysis
open AnchorGermProduct (wide_product_cap)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation)
open FinitePolePilotChain (disk_cap_at)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalLowerBounds (inverse_bound lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative reciprocal reciprocal_canonical qone qone_bounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open ModelJoinTruncation (truncation_tail_sharp)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarChart polarRadius polarCap polar_chart_error polar_chart_length)
open QSumTactics (qsum_distance_add_same)
open ZeroFreeModelAlgebra (zeroFreeModel)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart reduced_bounds reduced_model_eq unit_pole_cap
  reduced_cap zero_free_chart_evaluation)
open ZeroFreeModelPole (poleChart pole_chart_length pole_chart_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorNumerator (R S F M d A0 AR : PTm n) :=
  ((M*(two*F)+M*(two*F))+(two*F*polarRadius R S F M+(one*(two*F))*AR))+
    monus (d+d) d*(A0*AR)

private theorem product_error (a b x y X Y A C B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] bounded a X one) (hy : Γ ⊢[PRAAx] bounded y Y one)
    (hb : Γ ⊢[PRAAx] distanceBounded b y A B)
    (hx : Γ ⊢[PRAAx] distanceBounded a x C B) :
    Γ ⊢[PRAAx] distanceBounded (qmul a b) (qmul x y) (X*A+C*Y) B := by
  have left := bound_congr (.eqRefl _) (.eqRefl _) (one_mul B)
    (bounded_product a (qsub b y) X one A B (le_refl _) hB ha hb)
  have right := bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right B)
    (bounded_product (qsub a x) y C B Y one hB (le_refl _) hx hy)
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ _ _ B hB left right)

private theorem reciprocal_near (r c μ ζ F U V ρ : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] lower (qsub c r) one F)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (hζ : Γ ⊢[PRAAx] bounded ζ ρ one)
    (small : Γ ⊢[PRAAx] le (U*ρ*(two*F)) V) :
    Γ ⊢[PRAAx] bounded (reciprocal (qsub (qadd c (qmul μ ζ)) r)) (two*F) one := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := by ipra_pos with [hF]
  have base := lower_mono _ _ _ (one+one) (two*F) hF h2F (by ipra_le!) far
  have var' : Γ ⊢[PRAAx] bounded (qmul μ ζ) one (two*F) := by
    ipra_radius_mono (bounded_product μ ζ U V ρ one hV (le_refl _) hμ hζ) with [hV,hF,small]
  have near : Γ ⊢[PRAAx] distanceBounded (qsub c r) (qsub (qadd c (qmul μ ζ)) r) one (two*F) :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ h2F var')
  exact inverse_bound _ one _ (le_refl _) h2F
    (lower_after_error _ _ one one _ (le_refl _) h2F base near)

/-- At coordinate ζ, the chart represents the regularized model at
c + μζ. Both the pole expansions and the product truncation have
geometric error, with ratio J. -/
theorem chart_error (K rb κ r0 Ru Wu Rt Wt c μ d F M U V ρ J A0 AR ζ : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hρ : Γ ⊢[PRAAx] le one ρ) (hJ : Γ ⊢[PRAAx] le two J)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (hζ : Γ ⊢[PRAAx] bounded ζ ρ one)
    (wide : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (room : Γ ⊢[PRAAx] le (J*ρ) (num 128))
    (reach : Γ ⊢[PRAAx] le (U*ρ*(J*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR) :
    Γ ⊢[PRAAx] distanceBounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ ζ)))
      (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ζ)
      (errorNumerator Ru Rt F M d A0 AR) (pw J (succ d)) := by
  let z := qadd c (qmul μ ζ)
  let H := polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d
  let G := poleChart qone r0 c μ d
  let D := pw J (succ d)
  have hJ₁ := le_trans Common.one_le_two hJ
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hJ₁ _
  have farB := far.andE₂.andE₂.andE₁
  have far0 := far.andE₂.andE₂.andE₂
  have reach' : Γ ⊢[PRAAx] le (U*ρ*(J*F)) (one*(V*one)) := by ipra_le! with [reach]
  have wide' : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (one*(V*one)) := by ipra_le! with [wide]
  have A0' : Γ ⊢[PRAAx] le (one*(num 3*F)) A0 := by ipra_le! with [hA0]
  have small : Γ ⊢[PRAAx] le (U*ρ*(two*F)) V :=
    le_trans (mul_le_mul_left _ (mul_le_mul_right F hJ)) reach
  have hArg : Γ ⊢[PRAAx] le ρ (num 128) :=
    le_trans (le_congr (one_mul ρ) (.eqRefl _) (mul_le_mul_right ρ hJ₁)) room
  have hG : Γ ⊢[PRAAx] length G ≐ succ d := pole_chart_length _ _ _ _ _
  have hH : Γ ⊢[PRAAx] length H ≐ succ d := polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have capG := unit_pole_cap r0 c μ d one F U V A0 (le_refl _) hF hV far0 hμ wide' A0'
  have capH := reduced_cap K rb κ r0 Ru Wu Rt Wt c μ d one F M U V AR
    (le_refl _) hF hV far bounds hμ wide' hAR
  have modelInv := reciprocal_near r0 c μ ζ F U V ρ hF hV far0 hμ hζ small
  have reducedAt := disk_cap_at H (num 128) one AR one ζ capH (bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _) (mul_le_mul_right one hArg) hζ)
  have errB := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul D)
    (pole_chart_error K rb c μ d one F M J U V ρ one ζ
      (le_refl _) hF hJ hV (le_refl _) farB bounds.andE₂.andE₂.andE₁ hμ reach' hζ)
  have errκ := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul D)
    (pole_chart_error κ r0 c μ d one F M J U V ρ one ζ
      (le_refl _) hF hJ hV (le_refl _) far0 bounds.andE₂.andE₂.andE₂ hμ reach' hζ)
  have unitMul : Γ ⊢[PRAAx] qmul qone (reciprocal (qsub z r0)) ≐ reciprocal (qsub z r0) :=
    (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (reciprocal_canonical _))
  have errG := distance_congr unitMul (.eqRefl _) (.eqRefl _) (one_mul D)
    (pole_chart_error qone r0 c μ d one F one J U V ρ one ζ
      (le_refl _) hF hJ hV (le_refl _) far0 qone_bounded hμ reach' hζ)
  have errH := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul D)
    (polar_chart_error qzero rb qzero r0 Ru Wu Rt Wt c μ d one F M J U V ρ one ζ
      (le_refl _) hF hJ hV (le_refl _) far (reduced_bounds _ _ _ _ _ _ _ bounds) hμ reach' hζ)
  have modelToFull := product_error _ _ _ _ _ _ _ _ D hD modelInv reducedAt errH errG
  have fullToTruncated := distance_congr (product_table_evaluation G H d d ζ hG hH) (.eqRefl _)
    (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (one*one)*D ≐ D)
    (truncation_tail_sharp (productTable G H d d) (d+d) d ζ (A0*AR) (one*one) J ρ (num 128)
      (product_table_length _ _ _ _) (GaussianRationalPolynomialProduct.product_canonical _ _ _ _)
      (le_add_right _ _) (by ipra_pos) hJ₁ hρ room
      (wide_product_cap G H d d (num 128) A0 AR one one hG hH (le_refl _) (le_refl _) capG capH) hζ)
  let head := qadd (evaluate (poleChart K rb c μ d) ζ) (evaluate (poleChart κ r0 c μ d) ζ)
  let full := qmul (evaluate G ζ) (evaluate H ζ)
  let tail := evaluate (AnchorGermProduct.truncatedProduct G H d d d) ζ
  let tailError := monus (d+d) d*(A0*AR)
  let coreError := (M*(two*F)+M*(two*F))+(two*F*polarRadius Ru Rt F M+(one*(two*F))*AR)
  let model := qadd (qadd (qmul K (reciprocal (qsub z rb))) (qmul κ (reciprocal (qsub z r0))))
    (qmul (reciprocal (qsub z r0)) (polarModel qzero rb qzero r0 Ru Wu Rt Wt z))
  have allToFull : Γ ⊢[PRAAx] distanceBounded model (qadd head full) coreError D :=
    qsum_distance_add_same hD (qsum_distance_add_same hD errB errκ) modelToFull
  have sameHead : Γ ⊢[PRAAx] distanceBounded head head zero D := MetricTactics.distance_refl hD
  have tailStep : Γ ⊢[PRAAx] distanceBounded (qadd head full) (qadd head tail) tailError D :=
    distance_congr (.eqRefl _) (.eqRefl _) (zero_add tailError) (.eqRefl _)
      (qsum_distance_add_same hD sameHead fullToTruncated)
  have modelRead : Γ ⊢[PRAAx] zeroFreeModel K rb κ r0 Ru Wu Rt Wt z ≐ model :=
    qadd_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (reduced_model_eq _ _ _ _ _ _ _).eqSymm)
  have chartRead : Γ ⊢[PRAAx] evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ζ ≐ qadd head tail :=
    zero_free_chart_evaluation _ _ _ _ _ _ _ _ _ _ _ _
  exact distance_congr modelRead.eqSymm chartRead.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_triangle_same model (qadd head full) (qadd head tail) coreError tailError D hD allToFull tailStep)

#print axioms chart_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelError
