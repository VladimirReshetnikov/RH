import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthRefinedScores
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailQuadrature
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.Convergence.Intervals.GaussianLogGammaEulerResidualIntervalMajorant

/-! Complete the finite theta quadrature past its compact detector grid.
The two actual tails fit inside the unused half of the detector threshold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExtendedQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianLogGammaEulerResidualIntervalMajorant (fraction_add)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open Riemann.ZeroTest (selectAt selectAt_of_eq_zero selectAt_of_eq_succ)
open GeneratedExponentTables (count)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaPrimitiveCatalogueWidth (selectorData selector)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaTailQuadrature (tailGrid tail_grid_upper)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthCatalogueRefinement widthPrecision unmarked_longer_catalogue_refinement_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedTimeTail (f g : PTm 2) (i T L M R j p x z H : PTm n) : PTm n :=
  let N := coefficientCutoff T
  let V := T*meshFactor T N*R
  add (tailGrid f M (N+L) i V j p x z H) (tailGrid g M (N+L) i V j p x z H)

theorem paired_tail_upper (f g : PTm 2) (i T L M R j p x z H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (hj : Γ ⊢[PRAAx] le j one)
    (first : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff T+L) x)
    (second : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) x) :
    Γ ⊢[PRAAx] rationalLE (pairedTimeTail f g i T L M R j p x z H) (fraction one two) := by
  let N := coefficientCutoff T
  let V := T*meshFactor T N*R
  have hN : Γ ⊢[PRAAx] le one (N+L) := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hV : Γ ⊢[PRAAx] le one V := by
    ipra_pos with [hT, hR, mesh_factor_positive T N hT] using [V]
  have a := tail_grid_upper f M (N+L) i V j p x z H hN hV hH hj first
  have b := tail_grid_upper g M (N+L) i V j p x z H hN hV hH hj second
  have h₄ : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have collapse := (fraction_add one (num 4) one (num 4) h₄ h₄).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
      (fraction_rescale one two (num 8) Common.one_le_two (by ipra_pos)))
  exact rationalLE_congr (.eqRefl _) collapse (add_monotone _ _ _ _ a b)

def widthCatalogueTail (i o q k W s L M R p z H : PTm n) : PTm n :=
  let T := pw (q*W) k
  selectAt (eqb o (count q))
    (pairedTimeTail characterBody mobiusCharacterBody i T L M R (thetaParity q o) p (data q o s) z H)
    (pairedTimeTail plainBody mobiusBody i T L M R one p zero z H)

private theorem catalogue_tail_upper (i o q k W s L M R p z H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hT : Γ ⊢[PRAAx] le one (pw (q*W) k))
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rationalLE (widthCatalogueTail i o q k W s L M R p z H) (fraction one two) := by
  let T := pw (q*W) k
  let N := coefficientCutoff T+L
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hq, hT, hR, hH]
  · ipra_rcases (selected_amplitudes q o s N (Common.pos_of_one_le hq) retained) as ⟨first, second⟩
    have read : _ ⊢[PRAAx] widthCatalogueTail i o q k W s L M R p z H ≐
        pairedTimeTail characterBody mobiusCharacterBody i T L M R (thetaParity q o) p (data q o s) z H :=
      selectAt_of_eq_zero _ _ (eqb_of_ne (Common.ne_of_lt retained))
    exact rationalLE_congr read.eqSymm (.eqRefl _) (paired_tail_upper characterBody mobiusCharacterBody
      i T L M R (thetaParity q o) p (data q o s) z H hT hR hH (theta_parity_le_one q o) first second)
  · have read : _ ⊢[PRAAx] widthCatalogueTail i o q k W s L M R p z H ≐
        pairedTimeTail plainBody mobiusBody i T L M R one p zero z H :=
      selectAt_of_eq_succ _ _ (eqb_of_eq principal)
    exact rationalLE_congr read.eqSymm (.eqRefl _) (paired_tail_upper plainBody mobiusBody
      i T L M R one p zero z H hT hR hH (le_refl one) (plain_unit_amplitudes N zero) (mobius_unit_amplitudes N zero))

private theorem reserve (A : PTm n) (hA : Γ ⊢[PRAAx] le two A) :
    Γ ⊢[PRAAx] rationalLE (add (add (fraction A two) (fraction one (num 64))) (fraction one two))
      (fraction A one) := by
  have h₂ : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have h₆₄ : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  have h₁₂₈ : Γ ⊢[PRAAx] le one (two*num 64) := by ipra_pos
  have lower := fraction_add A two one (num 64) h₂ h₆₄
  have combine := (add_congr lower (.eqRefl (fraction one two))).eqTrans
    (fraction_add (A*num 64+one*two) (two*num 64) one two h₁₂₈ h₂)
  exact rationalLE_congr combine.eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le! with [hA]))

/-- All finite extensions of the literal two-integrand grid at an unmarked
candidate fit the detector threshold, with the same primitive catalogue. -/
theorem unmarked_extended_quadrature_le (i o q a k W s p₀ p z L M R H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le two W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k)) (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (add (widthCatalogueRefinement i o q k W s L R p z H)
      (widthCatalogueTail i o q k W s L M R p z H)) (fraction ((q*W)*(q*W)) one) := by
  have bound := unmarked_longer_catalogue_refinement_le i o q a k W s p₀ p z L R H hq
    (le_trans Common.one_le_two hW) large ho hR hH clock₀ clock off
  have tail := catalogue_tail_upper i o q k W s L M R p z H hq (le_trans (by ipra_pos) large) ho hR hH
  have wide : Γ ⊢[PRAAx] le two (q*W) :=
    le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul hq hW)
  have scale : Γ ⊢[PRAAx] le two ((q*W)*(q*W)) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul wide (le_trans Common.one_le_two wide))
  exact transitive (add_monotone _ _ _ _ bound tail) (reserve _ scale)

#print axioms paired_tail_upper
#print axioms unmarked_extended_quadrature_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExtendedQuadrature
