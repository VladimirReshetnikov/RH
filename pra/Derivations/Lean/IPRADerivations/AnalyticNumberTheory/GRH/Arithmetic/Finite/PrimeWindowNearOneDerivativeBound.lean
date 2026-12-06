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
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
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

private theorem growth_radius_lower (q : PTm n) : Γ ⊢[PRAAx] le two (growthRadius q one) := by
  let t := PrimeWindowNearOneHeadScale.headStage q (one : PTm n)
  have tPos : Γ ⊢[PRAAx] le one t := le_add_left _ _
  have l : Γ ⊢[PRAAx] le one (PrimeWindowNearOneHeadScale.headLogBudget q one) :=
    le_trans tPos (by
      dsimp only [PrimeWindowNearOneHeadScale.headLogBudget,t]
      ipra_le sl (zero_le (PrimeWindowNearOneHeadScale.headStage q one)) +
        sl (zero_le (GaussianRootSchedule.binaryLength q)))
  exact Common.succ_le_succ l

/-- A rational point on the half-radius circle about a query in the
half disk stays inside the full near-one disk. -/
private theorem circle_point (z w a L : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] distanceBounded z a one (two*L))
    (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] distanceBounded (qadd z (qmul (radiusPoint one (two*L)) w)) a one L := by
  let D := two*L
  let t := qmul (radiusPoint one D) w
  have hD : Γ ⊢[PRAAx] le one D :=
    GaussianRationalHorner.positive_product _ _ Common.one_le_two hL
  have step : Γ ⊢[PRAAx] bounded t one D :=
    bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right hD (radius_bounded one D hD) (GaussianRationalPowerAlgebra.unit_bounded w hw))
  have tRead := qadd_sub_cancel (Γ := Γ) z t (qmul_canonical _ _)
  have stepDist : Γ ⊢[PRAAx] distanceBounded (qadd z t) z one D :=
    bound_congr tRead.eqSymm (.eqRefl _) (.eqRefl _) step
  have both := distance_triangle_same _ _ _ _ _ _ hD stepDist hz
  exact distance_radius_mono _ _ _ _ _ _ hD hL (le_congr (by dsimp only [D]; ipra_ring) (one_mul D).eqSymm (le_refl D)) both

/-- The scheduled value cap applies to a canonical rational query
anywhere in the full near-one disk. -/
theorem near_one_value (q o J k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (h : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (growthRadius q one)) :
    Γ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled q o J k z) (valueCap q one) one := by
  let S := denominator J z
  let i := realIndex J z
  let j := ordinateIndex J z
  have g := exact_vertex J z (growthRadius q one) hz (growth_radius_lower q) h
  have top : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left (num 8) J)
  have v := vertex_bound q o J k S one i j hq ho g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁
    g.andE₂.andE₂.andE₂.andE₁ top g.andE₂.andE₂.andE₂.andE₂.andE₁ hk
  have e : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.scheduled q o J k (centeredVertex J S one i j) ≐
      RetainedTaylorEvaluationName.scheduled q o J k z :=
    evaluate_congr (.eqRefl (scheduledBuffer q o J k)) g.andE₂.andE₂.andE₂.andE₂.andE₂
  exact bound_congr e (.eqRefl _) (.eqRefl _) v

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
  let w : PTm (n+1) := var 0
  let Δ := unitCircle w :: Γ.map Fm.shift
  let Q := Syn.shift q
  let O := Syn.shift o
  let J' := Syn.shift J
  let K := Syn.shift k
  let Z := Syn.shift z
  let C := scheduledBuffer Q O J' K
  let A := centeredVertex J' one zero one zero
  let L := growthRadius Q one
  let t := qmul (radiusPoint one (inverseRadius Q)) w
  have hL : Δ ⊢[PRAAx] le one L := Common.one_le_succ _
  have hNear : Δ ⊢[PRAAx] distanceBounded (qadd Z t) A one L := circle_point Z w A L hL hz hw
  have cap : Δ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled Q O J' K (qadd Z t)) (valueCap Q one) one :=
    near_one_value Q O J' K (qadd Z t) hq ho hk (qadd_canonical Z t) hNear
  exact bound_congr (translation_evaluation C (Syn.shift d) Z t hLen).eqSymm (.eqRefl _) (.eqRefl _) cap

/-- The actual Horner derivative on half the near-one disk pays only
twice the inverse growth radius times the logarithmic value cap. -/
theorem scheduled_derivative (q o J k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k)
    (hz : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (inverseRadius q)) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate (scheduledBuffer q o J k) z)
      (derivativeCap q) one := by
  let d := pred (termCountFor q J k)
  have positive := PrimeRemainderChartCenter.scheduled_degree_positive (Γ := Γ) q J k
  have hLen : Γ ⊢[PRAAx] length (scheduledBuffer q o J k) ≐ succ d :=
    (RetainedTaylorDegreeRefinement.table_length q o J k _).eqTrans
      (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
  have hD : Γ ⊢[PRAAx] le one (inverseRadius q) :=
    GaussianRationalHorner.positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  exact PrimeWindowNearOneCauchy.derivative_bound (scheduledBuffer q o J k) d z (inverseRadius q) (valueCap q one)
    positive hD hLen (circle_values q o J k z d hq ho hk hLen hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneDerivativeBound
