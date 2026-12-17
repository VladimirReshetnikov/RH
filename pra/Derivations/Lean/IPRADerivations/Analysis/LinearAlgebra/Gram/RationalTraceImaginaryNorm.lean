import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceComplexGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealScalar
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft

/-! # Trace similarities from a sum of two squares

On the trace metric, multiplication by an imaginary unit is a
skew-adjoint isometry. Multiplication by x + y i therefore has
multiplier x² + y².
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_add isBlockAlgMat_scale)
open RationalBlockRank (single_in_field)
open RationalBlockTriangular (matAdd subst_matAdd matNeg matNeg_congr_matEq transpose_identityMat)
open RationalBorderMetric (cross gram_two_squares)
open RationalDivision (rationalEq_of_eq)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram subst_basisTraceGram regRep subst_regRep inRegAlg_regRep
  basisTraceGram_adjoint_regRep regRep_congr_matEq regRep_neg)
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C i h x y N : PTm n}

def gaussian (E i x y h : PTm n) :=
  matAdd (scaleMat (natCode x) (identityMat h) h h)
    (scaleMat (natCode y) (regRep E h i) h h) h h

ipra_subst gaussian [subst_matAdd,subst_scaleMat,subst_natCode,subst_identityMat,subst_regRep]

theorem gaussian_linear (x y : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h) (i : PTm n) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one one h (gaussian E i x y h) := by
  have alg := star.andE₁.andE₁
  have lin := isBlockAlgMat_add
    (isBlockAlgMat_scale (natCode x) (isBlockAlgMat_id E a one h alg))
    (isBlockAlgMat_scale (natCode y) (single_in_field (inRegAlg_regRep E a h i alg)))
  ipra_rw [one_mul h] at lin using [subst_isBlockAlgMat,subst_scaleMat,subst_identityMat,subst_matAdd]
  exact lin

theorem gaussian_norm (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hi : Γ ⊢[PRAAx] imaginary E a C h i) (eq : Γ ⊢[PRAAx] x*x+y*y ≐ N) :
    let T := basisTraceGram E C h
    Γ ⊢[PRAAx] matEq (metricGram T (gaussian E i x y h) h h)
      (scaleMat (natCode N) T h h) h h := by
  intro T
  let A := regRep E h i
  let I := identityMat h
  have skew := matEq_trans (basisTraceGram_adjoint_regRep E a C h i star)
    (matEq_trans (matMul_congr_right T h h h (matEq_trans (regRep_congr_matEq hi.andE₂)
      (regRep_neg E h i))) (matMul_neg_right T A h h h))
  have mix : Γ ⊢[PRAAx] matEq (cross T A I h h h) (matNeg (cross T I A h h h) h h) h h := by
    refine matEq_trans (matMul_id_right _ h h) (matEq_trans skew ?_)
    exact matNeg_congr_matEq (matEq_symm (matMul_congr_left A h h h
      (matEq_trans (matMul_congr_left T h h h (transpose_identityMat h)) (matMul_id_left T h h))))
  have iso : Γ ⊢[PRAAx] matEq (metricGram T A h h) T h h := by
    have sq := (imaginary_action star hi).andE₁
    have product := matEq_trans (matMul_assoc T A A h h h h)
      (matEq_trans (matMul_congr_right T h h h sq)
        (matEq_trans (matMul_neg_right T I h h h) (matNeg_congr_matEq (matMul_id_right T h h))))
    exact matEq_trans (matMul_congr_left A h h h skew) (matEq_trans (matMul_neg_left _ A h h h)
      (matEq_trans (matNeg_congr_matEq product) (matNeg_neg T h h)))
  exact matEq_trans (gram_two_squares x y (metricGram_id_basis T h) iso mix)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr eq)) (matEq_refl T h h))

def traceSimilarity (E a C P N h : PTm n) :=
  let T := basisTraceGram E C h
  isBlockAlgMat E a one one h P ⋏
    matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h

ipra_subst traceSimilarity [subst_isBlockAlgMat,subst_matEq,subst_metricGram,subst_scaleMat,
  subst_natCode,subst_basisTraceGram]

theorem gaussian_similarity (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hi : Γ ⊢[PRAAx] imaginary E a C h i) (eq : Γ ⊢[PRAAx] x*x+y*y ≐ N) :
    Γ ⊢[PRAAx] traceSimilarity E a C (gaussian E i x y h) N h :=
  .andI (gaussian_linear x y star i) (gaussian_norm star hi eq)

#print axioms gaussian_similarity

#print axioms gaussian_linear
#print axioms gaussian_norm

end LeanProofs.IPRA.Analysis.RationalCoupled
