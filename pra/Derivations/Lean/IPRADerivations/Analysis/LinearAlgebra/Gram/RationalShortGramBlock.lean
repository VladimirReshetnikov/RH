import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortGramImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockEnergy

/-! # Short blocks in a Gram matrix and its translated image

Use the first basis vector in each block to read a column of the
Gram matrix. For the second image the input can be an arbitrary
rational column before translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE transitive)
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockRank (block_energy_le)
open RationalKroneckerProduct (symmetric_matKron matTrace_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_id)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalPositiveDefiniteEquivalence (symmetric_identityMat positivePivots_blockMetric)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSignedInteger (natCode natCode_multiply)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric stdCol subst_stdCol)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockGram (H Y U h : PTm n) :=
  let W := blockMetric H U h
  gramOp W W Y (U*h) (U*h)

def blockNorm (H Y U h : PTm n) :=
  let W := blockMetric H U h
  hsNormSq W W Y (U*h) (U*h)

def imageBlock (G v U h i : PTm n) :=
  subMat (matMul G v (U*h) (U*h) one) (i*h) zero h one

ipra_subst blockGram [subst_gramOp,subst_blockMetric]
ipra_subst blockNorm [subst_hsNormSq,subst_blockMetric]
ipra_subst imageBlock [subst_subMat,subst_matMul]

theorem block_trace (H U h w : PTm n)
    (ht : Γ ⊢[PRAAx] matTrace H h ≐ natCode w) :
    Γ ⊢[PRAAx] matTrace (blockMetric H U h) (U*h) ≐ natCode (U*w) :=
  (matTrace_matKron (identityMat U) H U h).eqTrans
    ((multiply_congr (matTrace_id U) ht).eqTrans (natCode_multiply U w))

theorem short_blocks (H Y v U h i j E w : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (ht : Γ ⊢[PRAAx] matTrace H h ≐ natCode w)
    (hy : Γ ⊢[PRAAx] rationalLE (blockNorm H Y U h) (natCode E))
    (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let G := blockGram H Y U h
    let m := U*h
    let cap := natCode (E*(E*(m*(U*w))))
    Γ ⊢[PRAAx] rationalLE (quadForm H (imageBlock G (stdCol m (j*h)) U h i) h) cap ⋏
      rationalLE (quadForm H (imageBlock G (translated v m) U h i) h) cap := by
  have sym := symmetric_matKron (identityMat U) H U h (symmetric_identityMat U) hs
  have pos := positivePivots_blockMetric H U h hs hp
  have hk := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hj hh)
  have images := gram_images _ Y v _ _ E _ sym pos (block_trace H U h w ht) hy hk
  exact .andI (transitive (block_energy_le H _ U h i hs hp hi) images.andE₁)
    (transitive (block_energy_le H _ U h i hs hp hi) images.andE₂)

#print axioms block_trace
#print axioms short_blocks

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
