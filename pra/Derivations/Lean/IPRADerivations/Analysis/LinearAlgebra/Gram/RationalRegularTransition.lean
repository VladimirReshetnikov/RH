import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFrameInvariant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramTransition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Regular changes of frame in the block metric -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalBlockAlgebraDeterminant
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalProjectedEnergy (blockGram block_gram_isometry)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg blockMetric subst_blockMetric)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a H U h Y Z g g' : PTm n}

def regularGL (E a U h Y : PTm n) :=
  isBlockAlgMat E a U U h Y ⋏ nonzero (determinant Y (U*h))

ipra_subst regularGL [subst_isBlockAlgMat,subst_nonzero,subst_determinant]

def isometry (E a H U h g : PTm n) :=
  let m := U*h
  let W := blockMetric H U h
  regularGL E a U h g ⋏ matEq (metricGram W g m m) W m m

ipra_subst isometry [subst_regularGL,subst_matEq,subst_metricGram,subst_blockMetric]

theorem regular_frame (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hg : Γ ⊢[PRAAx] regularGL E a U h g) (hy : Γ ⊢[PRAAx] regularGL E a U h Y) :
    Γ ⊢[PRAAx] regularGL E a U h (frame g Y (U*h)) :=
  .andI (isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_ratInv alg hg.andE₁ hg.andE₂) hy.andE₁)
    (frame_nonzero g Y _ hg.andE₂ hy.andE₂)

theorem regular_quotient (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hy : Γ ⊢[PRAAx] regularGL E a U h Y) (hz : Γ ⊢[PRAAx] regularGL E a U h Z) :
    Γ ⊢[PRAAx] regularGL E a U h (quotient Y Z (U*h)) :=
  .andI (isBlockAlgMat_matMul alg.andE₁ hy.andE₁ (isBlockAlgMat_ratInv alg hz.andE₁ hz.andE₂))
    (quotient_nonzero Y Z _ hy.andE₂ hz.andE₂)

theorem quotient_isometry (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (hy : Γ ⊢[PRAAx] regularGL E a U h Y) (hz : Γ ⊢[PRAAx] regularGL E a U h Z)
    (eq : Γ ⊢[PRAAx] matEq (blockGram H Y U h) (blockGram H Z U h) (U*h) (U*h)) :
    Γ ⊢[PRAAx] isometry E a H U h (quotient Y Z (U*h)) :=
  .andI (regular_quotient alg hy hz) (block_gram_isometry H Y Z U h hs hp hz.andE₂ eq)

theorem transition_isometry (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (hg : Γ ⊢[PRAAx] isometry E a H U h g) (hg' : Γ ⊢[PRAAx] isometry E a H U h g')
    (hy : Γ ⊢[PRAAx] regularGL E a U h Y) (hz : Γ ⊢[PRAAx] regularGL E a U h Z)
    (eq : Γ ⊢[PRAAx] matEq (blockGram H Y U h) (blockGram H Z U h) (U*h) (U*h)) :
    let m := U*h
    Γ ⊢[PRAAx] isometry E a H U h (quotient (frame g' Z m) (frame g Y m) m) := by
  have l := frame_gram H g Y U h hg.andE₁.andE₂ hg.andE₂
  have r := frame_gram H g' Z U h hg'.andE₁.andE₂ hg'.andE₂
  exact quotient_isometry alg hs hp (regular_frame alg hg'.andE₁ hz) (regular_frame alg hg.andE₁ hy)
    (ipra_chain matEq_trans [matEq_symm r,matEq_symm eq,l])

#print axioms regular_frame
#print axioms regular_quotient
#print axioms quotient_isometry
#print axioms transition_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
