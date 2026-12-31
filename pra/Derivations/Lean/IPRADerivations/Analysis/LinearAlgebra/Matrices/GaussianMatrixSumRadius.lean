import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumGain
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalEmbeddedDeterminantNorm
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # A common normalization for a rectangular sum

A scalar estimate for the normalized sum of the radii gives the
operator estimate for the normalized matrix sum. No division by
the normalizing factor or by the total radius is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matScale)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded squaredTolerance qnormSq)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply multiply_monotone)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalNaturalProducts (multiply_interchange)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalScalarDeterminantGaussianEmbedding (norm_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k N x y z R A B : PTm n} {F W : PTm 2}

theorem squaredGain_scaledSum (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (h : Γ ⊢[PRAAx] eachSquaredGain F W N y x m k R)
    (cap : Γ ⊢[PRAAx] bounded (qmul z (GaussianRationalFiniteSum.sum (embedBody W) N x)) A B) :
    Γ ⊢[PRAAx] squaredGain (matScale z (matrixSum F N y m k) m k) m k
      (multiply R (squaredTolerance A B)) := by
  have summed := squaredGain_matrixSum hr rows (reflexive _) h
  have norm := (qnormSq_congr (Γ := Γ) (embed_sum W N x).eqSymm).eqTrans (norm_embed _)
  have scalar := (norm_multiply (Γ := Γ) z _).eqTrans (multiply_congr (.eqRefl _) norm)
  exact squaredGain_mono (squaredGain_matScale z summed)
    (rationalLE_congr (multiply_interchange _ _ _) (.eqRefl _)
      (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero hr)
        (rationalLE_congr scalar (.eqRefl _) cap)))

#print axioms squaredGain_scaledSum

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
