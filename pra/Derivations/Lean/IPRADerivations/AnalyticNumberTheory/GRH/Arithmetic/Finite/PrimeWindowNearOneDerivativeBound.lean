import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneTaylorBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCenter
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.Core.BinderTactics

/-! The logarithmic growth bound yields a quadratic logarithmic
bound for the actual scheduled Horner derivative near one. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneDerivativeBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical qadd qadd_canonical qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianRationalTranslation (translated translation_evaluation evaluate_congr)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle)
open PrimeWindowNearOneCoordinates (denominator realIndex ordinateIndex exact_vertex)
open PrimeWindowNearOneRawBound (growthRadius)
open PrimeWindowNearOneTaylorBound (valueCap vertex_bound)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelGridMesh (subst_centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseRadius (q : PTm n) := two*growthRadius q one

def scheduledBuffer (q o J k : PTm n) := tableAt q o J k (coefficientPrecisionFor q J k)

def derivativeCap (q : PTm n) := inverseRadius q * valueCap q one

ipra_subst inverseRadius [growthRadius,PrimeWindowNearOneHeadScale.subst_headLogBudget]
ipra_subst valueCap [PrimeWindowNearOneRawBound.growthCap,growthRadius,PrimeWindowNearOneHeadScale.subst_headLogBudget]
ipra_subst scheduledBuffer

private theorem growth_radius_lower (q : PTm n) : Γ ⊢[PRAAx] le two (growthRadius q one) :=
  Common.succ_le_succ (le_trans (le_add_left _ _ :
    Γ ⊢[PRAAx] le one (PrimeWindowNearOneHeadScale.headStage q one)) (by
      show Γ ⊢[PRAAx] le (PrimeWindowNearOneHeadScale.headStage q one)
        (PrimeWindowNearOneHeadScale.headLogBudget q one)
      dsimp only [PrimeWindowNearOneHeadScale.headLogBudget]
      ipra_le sl (zero_le (PrimeWindowNearOneHeadScale.headStage q one)) +
        sl (zero_le (GaussianRootSchedule.binaryLength q))))

/-- A rational point on the half-radius circle about a query in the
half disk stays inside the full near-one disk. -/
theorem circle_point (z w a L : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] distanceBounded z a one (two*L))
    (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] distanceBounded (qadd z (qmul (radiusPoint one (two*L)) w)) a one L := by
  let D := two*L
  let t := qmul (radiusPoint one D) w
  have hD : Γ ⊢[PRAAx] le one D :=
    GaussianRationalHorner.positive_product _ _ Common.one_le_two hL
  have stepDist : Γ ⊢[PRAAx] distanceBounded (qadd z t) z one D :=
    bound_congr (qadd_sub_cancel (Γ := Γ) z t (qmul_canonical _ _)).eqSymm
      (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right hD (radius_bounded one D hD)
        (GaussianRationalPowerAlgebra.unit_bounded w hw))
  exact distance_radius_mono _ _ _ _ _ _ hD hL
    (le_congr (by dsimp only [D]; ipra_ring) (one_mul D).eqSymm (le_refl D))
    (distance_triangle_same _ _ _ _ _ _ hD stepDist hz)

/-- The scheduled value cap applies to a canonical rational query
anywhere in the full near-one disk. -/
theorem near_one_value (q o J k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (h : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (growthRadius q one)) :
    Γ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled q o J k z) (valueCap q one) one := by
  have g := exact_vertex J z (growthRadius q one) hz (growth_radius_lower q) h
  have top : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left (num 8) J)
  exact bound_congr
    (evaluate_congr (.eqRefl (scheduledBuffer q o J k)) g.andE₂.andE₂.andE₂.andE₂.andE₂)
    (.eqRefl _) (.eqRefl _)
    (vertex_bound q o J k (denominator J z) one (realIndex J z) (ordinateIndex J z) hq ho
      g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ top
      g.andE₂.andE₂.andE₂.andE₂.andE₁ hk)

/-- The full near-one bound applies on every radius-normalized circle
whose center lies in the half disk. -/
theorem circle_values (q o J k z d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k)
    (hLen : Γ ⊢[PRAAx] length (scheduledBuffer q o J k) ≐ succ d)
    (hz : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (inverseRadius q)) :
    Γ ⊢[PRAAx] evaluatedCircle (translated (scheduledBuffer q o J k) d z)
      (radiusPoint one (inverseRadius q)) (valueCap q one) one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hq,ho,hk,hLen,hz] using
    [subst_unitCircle,subst_count,RetainedTaylorEvaluationName.subst_clock,subst_length,subst_scheduledBuffer,
      subst_distanceBounded,subst_centeredVertex,subst_inverseRadius,subst_valueCap]
  let t := qmul (radiusPoint one (inverseRadius (Syn.shift q))) (var 0)
  exact bound_congr (translation_evaluation _ (Syn.shift d) (Syn.shift z) t hLen).eqSymm
    (.eqRefl _) (.eqRefl _) (near_one_value _ _ _ _ _ hq ho hk (qadd_canonical _ t)
      (circle_point _ _ _ _ (Common.one_le_succ _) hz hw))

/-- The actual Horner derivative on half the near-one disk pays only
twice the inverse growth radius times the logarithmic value cap. -/
theorem scheduled_derivative (q o J k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k)
    (hz : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (inverseRadius q)) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate (scheduledBuffer q o J k) z)
      (derivativeCap q) one := by
  have hLen : Γ ⊢[PRAAx] length (scheduledBuffer q o J k) ≐ succ (pred (termCountFor q J k)) :=
    (RetainedTaylorDegreeRefinement.table_length q o J k _).eqTrans
      (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
  exact PrimeWindowNearOneCauchy.derivative_bound (scheduledBuffer q o J k) _ z (inverseRadius q)
    (valueCap q one) (PrimeRemainderChartCenter.scheduled_degree_positive (Γ := Γ) q J k)
    (GaussianRationalHorner.positive_product _ _ Common.one_le_two (Common.one_le_succ _)) hLen
    (circle_values q o J k z _ hq ho hk hLen hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneDerivativeBound
