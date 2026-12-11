import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripMollifierScore

/-! Extract the two actual inducing-character scores from an unmarked
candidate at any nonprincipal ordinal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripMollifierScore

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GeneratedExponentTables (count)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add)
open Riemann.ZeroTest (selectAt_of_eq_zero)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaOrdinaryStripMollifierScore (scores_of_pair)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaRetainedPrimitiveData (thetaParity data)
open TwistThetaSelectedRefinedScores (pairedLongerRefinementAtTime)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision widthCatalogueRefinement unmarked_longer_catalogue_refinement_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_unmarked_scores (i o q a k W s p₀ p z E R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le (num 4) H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    let T := pw (q*W) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let X := (q*W)*(q*W)
    let j := thetaParity q o
    let x := data q o s
    let ceiling := fraction (monus X one) one
    Γ ⊢[PRAAx] rationalLE (add (refinedGrid characterBody (N+E) i K T R j p x z H) (fraction two H)) ceiling ⋏
      rationalLE (add (refinedGrid mobiusCharacterBody (N+E) i K T R j p x z H) (fraction two H)) ceiling := by
  intro T N K X j x ceiling
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hX : Γ ⊢[PRAAx] le (num 4) X := le_congr (by ipra_ring) (.eqRefl _) (sq_le_sq size)
  have selected := unmarked_longer_catalogue_refinement_le i o q a k W s p₀ p z E R H hq hW large
    (lt_of_lt_of_le ho (le_succ_self _)) hR (le_trans (by ipra_le!) hH) clock₀ clock off
  have read : Γ ⊢[PRAAx] widthCatalogueRefinement i o q k W s E R p z H ≐
      pairedLongerRefinementAtTime characterBody mobiusCharacterBody i T E R j p x z H :=
    selectAt_of_eq_zero _ _ (eqb_of_ne (Common.ne_of_lt ho))
  exact scores_of_pair characterBody mobiusCharacterBody i T E R j p x z H X hT hR hH hX
    (rationalLE_congr read (.eqRefl _) selected)

#print axioms retained_unmarked_scores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripMollifierScore
