import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # The target of a scaled frame on the positive kernel

Only the negative coordinates contribute. The upper rows of the
coefficient matrix can therefore be chosen freely. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (zeroMat matNeg matEq_vcatMat matMul_hcat_vcat matMul_vcat_left
  matMul_zero_left matMul_zero_right matAdd_congr_matEq matAdd_zero_left)
open RationalKernelProduct (scalar_rows)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y p d r h : PTm n}

theorem frame_target (x z : Coordinates n) (N P : PTm n)
    (zero : Γ ⊢[PRAAx] matEq (matMul z.pos Y p d (r+h)) (zeroMat p (r+h)) p (r+h)) :
    let X := scaleMat (natCode N) Y d (r+h)
    let D := scaleMat (natCode N) (matMul x.negPart Y h d (r+h)) h (r+h)
    let M := vcatMat P (matNeg D h (r+h)) r h (r+h)
    let Z := vcatMat (zeroMat p h) (identityMat h) p h h
    Γ ⊢[PRAAx] matEq (matMul (z.exchangeWith x p h d) X (p+h) d (r+h))
      (matMul (hcatMat (zeroMat (p+h) r) (matNeg Z (p+h) h) (p+h) r h) M
        (p+h) (r+h) (r+h)) (p+h) (r+h) := by
  intro X D M Z
  have top := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode N) z.pos Y p d (r+h))
    (matEq_trans (matEq_symm (scalar_rows N _ (r+h) p))
      (matEq_trans (matMul_congr_right _ p p (r+h) zero) (matMul_zero_right _ _ _ _)))
  have left := matEq_trans (matMul_vcat_left z.pos x.negPart X p h d (r+h))
    (matEq_vcatMat top (scaleMat_mul_left _ x.negPart Y h d (r+h)))
  have tail := matEq_trans (matMul_vcat_left (Γ := Γ) (zeroMat p h) (identityMat h) D p h h (r+h))
    (matEq_vcatMat (matMul_zero_left _ _ _ _) (matMul_id_left D h (r+h)))
  refine matEq_trans left (matEq_symm (matEq_trans (matMul_hcat_vcat _ _ P _ (p+h) r h (r+h)) ?_))
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _)
    (matEq_trans (neg_product Z D (p+h) h (r+h)) tail)) (matAdd_zero_left _ _ _)

#print axioms frame_target

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
