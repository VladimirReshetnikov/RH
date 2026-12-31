import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortGramBlock

/-! # Comparing frames by their Gram operators

Multiplication by the domain metric turns a Gram operator into the
ordinary pullback form. If two square frames give the same operator,
pulling back by the inverse of the second gives the transition isometry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalDivision (rationalEq_trans)
open RationalGramPullback (metricGram_right_factor metricGram_right_inverse determinant_metricGram)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint_pair)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_multiply nonzero_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric_nonzero)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gramOp_form (G H Y m s : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant H s)) :
    Γ ⊢[PRAAx] matEq (metricGram G Y m s) (matMul H (gramOp G H Y m s) s s s) s s := by
  unfold metricGram gramOp
  ipra_mat_mul [rectMetricAdjoint_pair G H Y m s nz]

theorem gramOp_isometry (G H Y Y' m : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hn : Γ ⊢[PRAAx] nonzero (determinant Y' m))
    (eq : Γ ⊢[PRAAx] matEq (gramOp G H Y m m) (gramOp G H Y' m m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul Y (ratInv Y' m) m m m) m m) G m m := by
  have forms := ipra_chain matEq_trans [gramOp_form G H Y' m m nz,
    matMul_congr_right H m m m (matEq_symm eq), matEq_symm (gramOp_form G H Y m m nz)]
  exact matEq_trans (metricGram_right_factor G Y _ m m m)
    (metricGram_right_inverse (ratInv_mul_right Y' m hn) forms)

theorem gramOp_nonzero (G H Y m : PTm n) (ng : Γ ⊢[PRAAx] nonzero (determinant G m))
    (nh : Γ ⊢[PRAAx] nonzero (determinant H m)) (hn : Γ ⊢[PRAAx] nonzero (determinant Y m)) :
    Γ ⊢[PRAAx] nonzero (determinant (gramOp G H Y m m) m) := by
  have nz := (nonzero_iff_of_rationalEq (determinant_metricGram G Y m)).iffMpr
    (nonzero_multiply (nonzero_multiply hn hn) ng)
  have eq := rationalEq_trans (determinant_congr_matEq _ _ _ (gramOp_form G H Y m m nh))
    (determinant_matMul _ _ _)
  exact nonzero_right ((nonzero_iff_of_rationalEq eq).iffMp nz)

theorem block_gram_isometry (H Y Y' U h : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (hn : Γ ⊢[PRAAx] nonzero (determinant Y' (U*h)))
    (eq : Γ ⊢[PRAAx] matEq (blockGram H Y U h) (blockGram H Y' U h) (U*h) (U*h)) :
    let W := blockMetric H U h
    let m := U*h
    Γ ⊢[PRAAx] matEq (metricGram W (matMul Y (ratInv Y' m) m m m) m m) W m m :=
  gramOp_isometry _ _ Y Y' (U*h)
    (determinant_blockMetric_nonzero U (symmetric_positive_nonzero H h hs hp)) hn eq

theorem block_gram_nonzero (H Y U h : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H h) (hp : Γ ⊢[PRAAx] positivePivots H h)
    (hn : Γ ⊢[PRAAx] nonzero (determinant Y (U*h))) :
    Γ ⊢[PRAAx] nonzero (determinant (blockGram H Y U h) (U*h)) := by
  have nz := determinant_blockMetric_nonzero U (symmetric_positive_nonzero H h hs hp)
  exact gramOp_nonzero _ _ Y (U*h) nz nz hn

#print axioms gramOp_form
#print axioms gramOp_isometry
#print axioms gramOp_nonzero
#print axioms block_gram_isometry
#print axioms block_gram_nonzero

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
