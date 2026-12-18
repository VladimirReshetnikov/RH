import IPRADerivations.Analysis.Integration.RiemannSums.GaussianAverageOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCorrelationScale
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalEmbeddedCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCounting

/-! # Reading an embedded class energy as a rational correlation test

Pack the two parameters of the class action before passing to scalar
correlations. Reversing the conjugations does not affect the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalGaussianRealPart (embedBody)
open RationalSignedPairing (embeddedRow embeddedEntries subst_embeddedRow embedded_correlations
  scaled_inverse_bound permutations)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SpreadClassMass

theorem embedded (H P : PTm 2) (N G x y : PTm n) :
    Γ ⊢[PRAAx] correlations (embedBody H) P N G x y ≐
      embed (RationalSignedPairing.correlations P H N G (pairT x y) y) := by
  apply embedded_correlations
  unfold embeddedEntries
  ipra_enter [_hg] using [subst_embeddedRow,subst_table]
  unfold embeddedRow
  ipra_enter [_hi] using [subst_table,subst_inst3,subst_inst2,
    GaussianRationalHorner.subst_qmul,GaussianRationalConjugation.subst_point]
  exact entry_at _ _ _ _ _ _ _

end SpreadClassMass

namespace SpreadSplit

open SpreadSingular (field subst_field survivors subst_survivors nonempty)
open SpreadClassPairing (meanEnergy)
open RationalSignedPairing (correlations)

theorem rational_correlation (H : PTm 2) (p d f y b : PTm n)
    (h : Γ ⊢[PRAAx] field p d) :
    let G := survivors p d f
    let x := parameters p d f
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (meanEnergy (embedBody H) conjugate G G x y))) →
    (Γ ⊢[PRAAx] rationalLE (correlations conjugate H G G (pairT x y) y) (natCode (G*b))) := by
  intro G x bound
  have e := (correlation_formula (embedBody H) p d f y h).eqTrans
    (qmul_congr (.eqRefl _) (SpreadClassMass.embedded _ _ _ _ _ _))
  exact GaussianRealMeans.average_order (nonempty _ _ _ h) (RationalFiniteSum.sum_well_formed _ _ _)
    (positive_congr (qsub_congr (.eqRefl _) e) bound)

theorem scaled_correlation (H : PTm 2) (p d f y b s : PTm n)
    (h : Γ ⊢[PRAAx] field p d) :
    let G := survivors p d f
    let x := parameters p d f
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (meanEnergy (embedBody H) conjugate G G x y))) →
    (Γ ⊢[PRAAx] rationalLE (correlations reverseConjugate (scaledBody H) G G (pairT x y) (pairT (natCode s) y))
      (natCode (G*(b*(s*s))))) := by
  intro G x bound
  refine scaled_inverse_bound s ?_ (rational_correlation H p d f y b h bound)
  unfold permutations G x
  ipra_enter [hg] with [h] using [subst_field,subst_survivors,subst_parameters,
    RationalPermutationSum.subst_permutes]
  exact conjugation_perm _ _ _ _ _ h hg

#print axioms rational_correlation
#print axioms scaled_correlation

end SpreadSplit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
