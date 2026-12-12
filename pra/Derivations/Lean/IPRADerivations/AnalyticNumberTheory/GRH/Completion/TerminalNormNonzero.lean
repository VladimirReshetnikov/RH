import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-! Derive nonvanishing of a monic scalar norm directly from separated
root samples where all sampled values are bounded both above and away
from zero, eliminating symbolic inverse or companion-rank checks. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianExactMonicSampleBounds (samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianScalarListedDiagonal (listBody)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingNormResidual (norm_against_sampled_embedding_product)
open RationalMonicEmbeddingProductCaps (all_product_caps)
open RationalMonicEmbeddingStageCap (correctionList sampleError)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicExactEmbeddingCap (polynomial residualNumerator actual_root_rows)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open TerminalCrossScalar (shaped)

namespace TerminalNormNonzero

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ne_zero_of_distance_lower (x y P D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (dist : Γ ⊢[PRAAx] distanceBounded x y P D)
    (low : Γ ⊢[PRAAx] lower y A B)
    (strict : Γ ⊢[PRAAx] lt (P*B) (A*D)) :
    Γ ⊢[PRAAx] neg (x ≐ qzero) := by
  have close := distance_symmetric x y P D hD dist
  refine .impI ?_
  have small := (distance_zero_iff y P D hD.wk).iffMp
    (distance_congr (.eqRefl _) Prf.hyp0 (.eqRefl _) (.eqRefl _) close.wk)
  have bad := lower_upper_order y A B P D hB.wk hD.wk low.wk small
  exact le_lt_absurd _ bad strict.wk

theorem nonzero_of_sampled_lower (F G m L R A B W J Q : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hJ : Γ ⊢[PRAAx] le one J) (hQ : Γ ⊢[PRAAx] le one Q)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B)
    (pairwise : Γ ⊢[PRAAx] separation L J)
    (upper : Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues G m L) W one)
    (low : Γ ⊢[PRAAx] factorsLower listBody m (sampledValues G m L) Q)
    (strict : Γ ⊢[PRAAx] lt (sampleError F G m R A W J*pw Q m)
      (B*denominator (correctionList F G m))) :
    Γ ⊢[PRAAx] nonzero (norm F G m) := by
  let C := correctionList F G m
  let M := W*pw R m+A*GaussianRationalVariableHornerBudget.size C R m
  let D := B*denominator C
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (denominator_positive C)
  have hQm : Γ ⊢[PRAAx] le one (pw Q m) := pw_one_le hQ m
  have caps := all_product_caps F G m L R A B W one h hs hR hB (le_refl one) rows upper
  have inv := reciprocal_of_separated_roots L m J hs hJ pairwise
  have near := norm_against_sampled_embedding_product F G m L R A B M (pw (pw J m) m)
    h hs hR hB rows inv caps.andE₁ caps.andE₂
  have prodLow := uniform_product_lower listBody m (sampledValues G m L) Q hQ low
  exact TerminalInverseRank.nonzero_of_ne_zero _
    (ne_zero_of_distance_lower _ _ (sampleError F G m R A W J) D one (pw Q m)
      hD hQm near prodLow (lt_congr (.eqRefl _) (one_mul D).eqSymm strict))

#print axioms ne_zero_of_distance_lower
#print axioms nonzero_of_sampled_lower

end TerminalNormNonzero

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

theorem nonzero_of_grid (X W J Q S : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (shape : Γ ⊢[PRAAx] GaussianPolynomialMonicCompanion.rowShape X a.degree zero)
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le one J) (hQ : Γ ⊢[PRAAx] le one Q)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList S) J)
    (upper : Γ ⊢[PRAAx] factorsBounded listBody a.degree (sampledValues X a.degree (a.sampleList S)) W one)
    (low : Γ ⊢[PRAAx] factorsLower listBody a.degree (sampledValues X a.degree (a.sampleList S)) Q)
    (strict : Γ ⊢[PRAAx] lt
      (sampleError a.F X a.degree (sourceRadius (polynomial a.F a.degree))
        (residualNumerator a.F a.degree) W J*pw Q a.degree) S) :
    Γ ⊢[PRAAx] nonzero (norm a.F X a.degree) := by
  let R := sourceRadius (polynomial a.F a.degree)
  let A := residualNumerator a.F a.degree
  have tight : Γ ⊢[PRAAx] lt (sampleError a.F X a.degree R A W J*pw Q a.degree)
      (S*denominator (correctionList a.F X a.degree)) :=
    le_trans strict (le_congr (Common.mul_one_right S) (.eqRefl _)
      (mul_le_mul_left S (denominator_positive (correctionList a.F X a.degree))))
  exact TerminalNormNonzero.nonzero_of_sampled_lower a.F X a.degree (a.sampleList S) R A S W J Q
    (.andI hm (.andI (shaped _ _) shape)) (samples_length _ _ _) (radius_positive _) hS hJ hQ
    (actual_root_rows _ _ _ hm hS) gap upper low tight

#print axioms nonzero_of_grid

end TerminalCorrectedGram.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
