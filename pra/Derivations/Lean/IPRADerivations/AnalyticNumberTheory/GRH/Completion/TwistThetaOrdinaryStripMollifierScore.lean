import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthRefinedScores
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Core.OrderTactics

/-! The literal ordinary unmarked selector has enough numerical reserve to
pay the low mollifier score plus its root rounding, before the strip norm
is compared with the stored complex polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripMollifierScore

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GeneratedExponentTables (count)
open RationalAlgebra (add_associative add_commutative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open Riemann.ZeroTest (selectAt_of_eq_succ)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaSelectedRefinedScores (pairedLongerRefinementAtTime)
open TwistThetaStripMollifierLowGrid (refined_grid_nonnegative)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision widthCatalogueRefinement unmarked_longer_catalogue_refinement_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem score_reserve (X H : PTm n) (hX : Γ ⊢[PRAAx] le (num 4) X)
    (hH : Γ ⊢[PRAAx] le (num 4) H) :
    Γ ⊢[PRAAx] rationalLE (add (add (fraction X two) (fraction one (num 64))) (fraction two H))
      (fraction (monus X one) one) := by
  let Y := monus X one
  have hH₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hH
  have hX₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hX
  have half := fraction_order one (num 64) one two (by ipra_pos : Γ ⊢[PRAAx] le one (num 64))
    Common.one_le_two (by ipra_le!)
  have rounding := fraction_order two H one two hH₁ Common.one_le_two
    (le_congr (by ipra_ring) (one_mul H).eqSymm hH)
  have near := GaussianRationalSyntheticBounds.add_monotone _ _ _ _
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive (fraction X two)) half) rounding
  have collapsed : Γ ⊢[PRAAx] add (add (fraction X two) (fraction one two)) (fraction one two) ≐ fraction (X+two) two :=
    (add_associative _ _ _).eqTrans ((add_congr (.eqRefl _) ((add_fraction_same one one two Common.one_le_two).eqTrans
      (fraction_congr (by ipra_ring) (.eqRefl _)))).eqTrans (add_fraction_same X two two Common.one_le_two))
  have readX := eq_add_of_le hX₁
  have room : Γ ⊢[PRAAx] le (num 3) Y :=
    le_of_add_le_add_right (c := one)
      (le_congr (by ipra_ring) (readX.eqTrans (add_comm one Y)) hX)
  have payment : Γ ⊢[PRAAx] le (one*(X+two)) (Y*two) := by
    have left := (congrMul (.eqRefl one) (congrAdd readX (.eqRefl two))).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] one*((one+Y)+two) ≐ Y+num 3)
    exact le_congr left.eqSymm (by ipra_ring) (add_le_add_left Y room)
  exact transitive (rationalLE_congr (.eqRefl _) collapsed near)
    (fraction_order (X+two) two Y one Common.one_le_two (le_refl one) payment)

/-- A single bound for the paired score pays either original component,
including its root rounding. This uses only nonnegativity of each grid. -/
theorem scores_of_pair (f g : PTm 2) (i T E R j p x z H X : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (hH : Γ ⊢[PRAAx] le (num 4) H) (hX : Γ ⊢[PRAAx] le (num 4) X)
    (pairScore : Γ ⊢[PRAAx] rationalLE (pairedLongerRefinementAtTime f g i T E R j p x z H)
      (add (fraction X two) (fraction one (num 64)))) :
    let N := coefficientCutoff T
    let K := meshFactor T N
    let ceiling := fraction (monus X one) one
    Γ ⊢[PRAAx] rationalLE (add (refinedGrid f (N+E) i K T R j p x z H) (fraction two H)) ceiling ⋏
      rationalLE (add (refinedGrid g (N+E) i K T R j p x z H) (fraction two H)) ceiling := by
  intro N K ceiling
  let l := refinedGrid f (N+E) i K T R j p x z H
  let m := refinedGrid g (N+E) i K T R j p x z H
  have hK := mesh_factor_positive T N hT
  have hH₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hH
  have plainSign := refined_grid_nonnegative f (N+E) i K T R j p x z H hK hT hR hH₁
  have mobiusSign := refined_grid_nonnegative g (N+E) i K T R j p x z H hK hT hR hH₁
  have plain : Γ ⊢[PRAAx] RationalNormalForm.wellFormed l := RationalFiniteSum.sum_well_formed _ _ _
  have mobius : Γ ⊢[PRAAx] RationalNormalForm.wellFormed m := RationalFiniteSum.sum_well_formed _ _ _
  have plainAlone := rationalLE_congr (RationalReciprocalPowerTail.add_zero_right l plain) (.eqRefl _)
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive l) mobiusSign)
  have zeroOnLeft := (add_commutative (Γ := Γ) (fraction zero one) m).eqTrans
    (RationalReciprocalPowerTail.add_zero_right m mobius)
  have mobiusAlone := rationalLE_congr zeroOnLeft (.eqRefl _)
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ plainSign (reflexive m))
  have reserve := score_reserve X H hX hH
  ipra_split
  · exact transitive (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
      (transitive plainAlone pairScore) (reflexive (fraction two H))) reserve
  · exact transitive (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
      (transitive mobiusAlone pairScore) (reflexive (fraction two H))) reserve

/-- The original unmarked selector pays both literal refined scores,
including the root rounding reserve for each part. -/
theorem ordinary_unmarked_scores (i q a k width s p₀ p z E R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one width) (hsize : Γ ⊢[PRAAx] le two (q*width))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*width) k))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le (num 4) H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k width) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k width) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k width s p₀ z)) ≐ zero) :
    let T := pw (q*width) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let X := (q*width)*(q*width)
    let ceiling := fraction (monus X one) one
    Γ ⊢[PRAAx] rationalLE (add (refinedGrid plainBody (N+E) i K T R one p zero z H) (fraction two H)) ceiling ⋏
      rationalLE (add (refinedGrid mobiusBody (N+E) i K T R one p zero z H) (fraction two H)) ceiling := by
  intro T N K X ceiling
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hH₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hH
  have selected := unmarked_longer_catalogue_refinement_le i (count q) q a k width s p₀ p z E R H hq hW large
    (le_refl (succ (count q))) hR hH₁ clock₀ clock off
  have read : Γ ⊢[PRAAx] widthCatalogueRefinement i (count q) q k width s E R p z H ≐
      pairedLongerRefinementAtTime plainBody mobiusBody i T E R one p zero z H :=
    selectAt_of_eq_succ _ _ (eqb_of_eq (.eqRefl _))
  have pairScore := rationalLE_congr read (.eqRefl _) selected
  have hX : Γ ⊢[PRAAx] le (num 4) X := le_congr (by ipra_ring) (.eqRefl _)
    (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hsize hsize)
  exact scores_of_pair plainBody mobiusBody i T E R one p zero z H X hT hR hH hX pairScore

/-- The checked ordinary unmarked selector gives the actual Möbius refined
score with its strip rounding paid by the original reserve. -/
theorem ordinary_unmarked_mollifier_score (i q a k width s p₀ p z E R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one width) (hsize : Γ ⊢[PRAAx] le two (q*width))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*width) k))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le (num 4) H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k width) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k width) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k width s p₀ z)) ≐ zero) :
    let T := pw (q*width) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let X := (q*width)*(q*width)
    Γ ⊢[PRAAx] rationalLE (add (refinedGrid mobiusBody (N+E) i K T R one p zero z H) (fraction two H))
      (fraction (monus X one) one) :=
  (ordinary_unmarked_scores i q a k width s p₀ p z E R H hq hW hsize large hR hH clock₀ clock off).andE₂

#print axioms scores_of_pair
#print axioms ordinary_unmarked_scores
#print axioms ordinary_unmarked_mollifier_score

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripMollifierScore
