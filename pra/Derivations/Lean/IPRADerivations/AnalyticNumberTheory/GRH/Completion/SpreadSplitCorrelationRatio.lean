import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitNormalizedMass

/-! # An adjustable bound on the normalized phase correlation

The exact integer numerator is a sum over basis changes. Retain the
factor (L + 1)/L in that sum and in the normalized energy. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open SpreadDualVolume (dimension)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natScale_canonical)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open SpreadClassPairing (meanEnergy)
open SpreadClassMass (price correlations scale_price pay normalize)
open ChainList (computed computed_tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basisSum_ratio (p r k s L : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p)) :
    let G := survivors p (dimension r k) s
    Γ ⊢[PRAAx] le (L * basisSum p r k s) (basisDen p r k s * (G * (L+one))) := by
  intro G
  unfold basisSum
  ipra_rw [← mul_assoc]
  exact computed.install.counts.aggregate_ratio _ _ _ _ _ _ _ pr.andE₁ hs
    (computed.counts _ _ _ _ _ pr (computed_tests p r k s (basisDen p r k s) pr))

theorem correlation_ratio (p r k s d L : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    Γ ⊢[PRAAx] price (G*(L+one)) L (correlations normalizedPhase conjugate G G (parameters p N s) y) := by
  intro N G y
  let R := correlations normalizedPhase conjugate G G (parameters p N s) y
  have h : Γ ⊢[PRAAx] price (basisSum p r k s) (basisDen p r k s) R :=
    positive_congr (qsub_congr (.eqRefl _) (normalized_count p r k s d pr).eqSymm)
      (SpreadGramError.natural_order _ _ (le_refl _))
  exact positive_congr (qsub_congr (.eqRefl _) (natScale_as_product L R))
    (pay _ _ _ _ (basisDen_pos _ _ _ _ pr.andE₁) (natScale_canonical _ _)
      (scale_price L _ _ _ h) (basisSum_ratio _ _ _ _ _ pr hs))

theorem normalized_ratio (p r k s d L : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    Γ ⊢[PRAAx] price (L+one) L (meanEnergy normalizedPhase conjugate G G (parameters p N s) y) := by
  intro N G y
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  have f : Γ ⊢[PRAAx] field p N := .andI pr.andE₁ (.andI hn pr)
  have a := correlation_ratio p r k s d L pr hs
  refine positive_congr (qsub_congr (.eqRefl _) ?_) (normalize _ _ _ (nonempty p N s f) a)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (correlation_formula normalizedPhase p N s y f).eqSymm)
  ipra_gauss_eq

#print axioms basisSum_ratio
#print axioms correlation_ratio
#print axioms normalized_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
