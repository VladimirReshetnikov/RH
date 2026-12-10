import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The weighted reference model at one point of the chart

`Ru`, `Rt` are two lists of Gaussian rationals in the coordinate `z` of the chart
(`WeightedContourTables`: `s = z − r0`, the point `β` has the chart coordinate `rb`). The model of
the continued transform in the chart is

  `chartModel K rb κ f r0 Ru Rt z
     = ReferenceModelAlgebra.referenceValue K (rb − r0) κ f (Σ_u 1/(z − r)) (Σ_t 1/(z − r)) (z − r0)`,

that is `Ψ(s) = K/(s − β) − (G(s)/s − κ)/(s − 1)` with `G = ((Σ_t − Σ_u) − 1)/f`, where the root
sums are `GaussianRationalRootLogDerivative.rootSum` of the two lists at `z`. It is
`ReferenceModelAlgebra.referenceModel` with the root sums taken in the chart coordinate and the
weight, the point `1` and the point `β` taken in the plane.

For a window table `Pw` of length `d + 1`:

* `windowTable Pw d f r0`: the product table `Pw · weightTable f r0`;
* `residue K rb f r0 = f·K·β·(β − 1)`, `β = rb − r0`;
* `windowValue Pw d K rb κ f r0 z = windowTable(z) − polyTable(z) − residue·(1/(z − rb))`.

Results (arbitrary terms, arbitrary context):

* `chart_weighted_model`: if `f·(1/f) ≐ 1` and the three differences `z − r0`, `z − (r0 + 1)`,
  `z − rb` have a positive norm numerator (`s ≠ 0`, `s ≠ 1`, `s ≠ β`), then

      `weightTable(z) · chartModel(z) ≐ (Σ_u − Σ_t) + polyTable(z) + residue·(1/(z − rb))`

  (`ReferenceModelAlgebra.weighted_value` and `pole_part` in the chart);
* `node_distance`: if moreover `|weightTable(z)| ≤ Mw` and `|chartModel(z) − Pw(z)| ≤ ε/D`, then

      `|(Σ_u − Σ_t) − windowValue(z)| ≤ Mw·ε/D`.

Not proved here: the three non-vanishing conditions, the bound of the weight and the agreement of
`Pw` with the model at `z` are hypotheses; `f·(1/f) ≐ 1` is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal qone normNumerator reciprocal_identity bound_congr
  bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalProductWitness (normNumerator_congr)
open GaussianRationalRootLogDerivative (rootSum)
open ChartDictionaryGerms (productTable subst_productTable product_table_evaluation)
open ContourJoinAgreement (modelValue)
open ReferenceModelAlgebra (weight referenceValue subst_referenceValue weighted_value pole_part)
open WeightedContourTables (chartPoint chartOne chartPole subst_chartPoint subst_chartPole
  weightTable subst_weightTable weight_table_length weight_table_evaluation polyTable
  subst_polyTable poly_table_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The terms -/

/-- The residue `f·K·β·(β − 1)` of the weighted model at `β = rb − r0`. -/
def residue (K rb f r0 : PTm n) : PTm n :=
  qmul (qmul f K) (qmul (chartPole r0 rb) (qsub (chartPole r0 rb) qone))

/-- The reference model `Ψ` in the chart: root sums at `z`, weight and poles at `s = z − r0`. -/
def chartModel (K rb κ f r0 Ru Rt z : PTm n) : PTm n :=
  referenceValue K (chartPole r0 rb) κ f (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z)
    (chartPoint r0 z)

/-- The window table times the weight table. -/
def windowTable (Pw d f r0 : PTm n) : PTm n := productTable Pw (weightTable f r0) d (one+one)

/-- The value that the weighted window assigns to the model row `Σ_u − Σ_t` at `z`. -/
def windowValue (Pw d K rb κ f r0 z : PTm n) : PTm n :=
  qsub (qsub (evaluate (windowTable Pw d f r0) z) (evaluate (polyTable K rb κ f r0) z))
    (qmul (residue K rb f r0) (reciprocal (qsub z rb)))

ipra_subst residue
ipra_subst chartModel [subst_length]
ipra_subst windowTable
ipra_subst windowValue

theorem window_table_length (Pw d f r0 : PTm n) :
    Γ ⊢[PRAAx] length (windowTable Pw d f r0) ≐ succ (d+(one+one)) :=
  ChartDictionaryGerms.product_table_length _ _ _ _

/-- The value of the window table: `Pw(z)·weightTable(z)`. -/
theorem window_table_evaluation (Pw d f r0 z : PTm n) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (windowTable Pw d f r0) z ≐
      qmul (evaluate Pw z) (evaluate (weightTable f r0) z) :=
  product_table_evaluation Pw (weightTable f r0) d (one+one) z hP (weight_table_length f r0)

/-! ### The weighted model in the chart -/

theorem reciprocal_congr {q r : PTm n} (e : Γ ⊢[PRAAx] q ≐ r) :
    Γ ⊢[PRAAx] reciprocal q ≐ reciprocal r := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [e]

private theorem one_shift (z r0 : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z r0) qone ≐ qsub z (qadd r0 qone) := by ipra_gauss_eq

private theorem pole_shift (z r0 rb : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z r0) (qsub rb r0) ≐ qsub z rb := by ipra_gauss_eq

private theorem regroup (M X Y C : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qadd M qone) X) (qadd Y C) ≐
      qadd (qadd M (qadd (qadd qone X) Y)) C := by ipra_gauss_eq

/-- **The weighted reference model in the chart**:
`weightTable(z)·Ψ(z) = (Σ_u − Σ_t) + polyTable(z) + residue/(z − rb)` at a point with `s ≠ 0`,
`s ≠ 1`, `s ≠ β`. -/
theorem chart_weighted_model (K rb κ f r0 Ru Rt z : PTm n)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (h0 : Γ ⊢[PRAAx] le one (normNumerator (qsub z r0)))
    (h1 : Γ ⊢[PRAAx] le one (normNumerator (qsub z (chartOne r0))))
    (hb : Γ ⊢[PRAAx] le one (normNumerator (qsub z rb))) :
    Γ ⊢[PRAAx] qmul (evaluate (weightTable f r0) z) (chartModel K rb κ f r0 Ru Rt z) ≐
      qadd (qadd (modelValue Ru Rt z) (evaluate (polyTable K rb κ f r0) z))
        (qmul (residue K rb f r0) (reciprocal (qsub z rb))) := by
  have e1 := one_shift (Γ := Γ) z r0
  have eb := pole_shift (Γ := Γ) z r0 rb
  have hs : Γ ⊢[PRAAx] qmul (qsub z r0) (reciprocal (qsub z r0)) ≐ qone := reciprocal_identity _ h0
  have h1' : Γ ⊢[PRAAx] qmul (qsub (qsub z r0) qone) (reciprocal (qsub (qsub z r0) qone)) ≐ qone :=
    reciprocal_identity _ (le_congr (.eqRefl _) (normNumerator_congr e1).eqSymm h1)
  have hb' : Γ ⊢[PRAAx] qmul (qsub (qsub z r0) (qsub rb r0))
      (reciprocal (qsub (qsub z r0) (qsub rb r0))) ≐ qone :=
    reciprocal_identity _ (le_congr (.eqRefl _) (normNumerator_congr eb).eqSymm hb)
  have wm := weighted_value K (qsub rb r0) κ f (rootSum Ru (length Ru) z)
    (rootSum Rt (length Rt) z) (qsub z r0) hf hs h1'
  have pp := pole_part f (qsub z r0) (qsub rb r0) K hb'
  unfold chartModel residue chartPole chartPoint
  exact (qmul_congr (weight_table_evaluation f r0 z) (.eqRefl _)).eqTrans
    (wm.eqTrans ((qadd_congr (.eqRefl _) pp).eqTrans ((regroup _ _ _ _).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (poly_table_evaluation K rb κ f r0 z).eqSymm)
        (qmul_congr (.eqRefl _) (reciprocal_congr eb))))))

/-! ### The distance of the model row from the weighted window -/

private theorem factor_out (W Ψ P : PTm n) :
    Γ ⊢[PRAAx] qmul W (qsub Ψ P) ≐ qsub (qmul W Ψ) (qmul P W) := by ipra_gauss_eq

private theorem move_terms (M Q C T : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qadd M Q) C) T ≐ qsub M (qsub (qsub T Q) C) := by ipra_gauss_eq

/-- **The model row against the weighted window at one point.** If the window `Pw` is within
`ε/D` of the model `Ψ` at `z` and the weight is at most `Mw` there, the model row `Σ_u − Σ_t` is
within `Mw·ε/D` of `windowValue`. -/
theorem node_distance (Pw d K rb κ f r0 Ru Rt z Mw ε D : PTm n)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (h0 : Γ ⊢[PRAAx] le one (normNumerator (qsub z r0)))
    (h1 : Γ ⊢[PRAAx] le one (normNumerator (qsub z (chartOne r0))))
    (hb : Γ ⊢[PRAAx] le one (normNumerator (qsub z rb)))
    (hD : Γ ⊢[PRAAx] le one D)
    (hW : Γ ⊢[PRAAx] bounded (evaluate (weightTable f r0) z) Mw one)
    (h : Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt z) (evaluate Pw z) ε D) :
    Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt z) (windowValue Pw d K rb κ f r0 z) (Mw*ε) D := by
  have E1 := chart_weighted_model K rb κ f r0 Ru Rt z hf h0 h1 hb
  have PW := window_table_evaluation Pw d f r0 z hP
  have chain := (factor_out (evaluate (weightTable f r0) z) (chartModel K rb κ f r0 Ru Rt z)
    (evaluate Pw z)).eqTrans ((qsub_congr E1 PW.eqSymm).eqTrans (move_terms _ _ _ _))
  exact bound_congr chain (.eqRefl _) (one_mul D)
    (bounded_product (evaluate (weightTable f r0) z)
      (qsub (chartModel K rb κ f r0 Ru Rt z) (evaluate Pw z)) Mw one ε D (le_refl _) hD hW h)

#print axioms chart_weighted_model
#print axioms node_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourNode
