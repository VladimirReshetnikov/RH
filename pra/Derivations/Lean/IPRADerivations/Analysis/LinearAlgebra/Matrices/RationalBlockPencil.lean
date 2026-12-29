import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicPencil

/-! # Characteristic pencils over a rational block algebra

The identity and its scalar multiples belong to the block algebra,
so every rational specialization of the pencil stays in it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_add isBlockAlgMat_neg
  isBlockAlgMat_congr_matEq isBlockAlgMat_scale isBlockAlgMat_id)
open RationalMatrixAlgebra (identityMat matEq_trans matMul_id_right)
open RationalMatrixScaling (scalarMat scaleMat_eq_mul_left)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E uAlg m h A : PTm n}

theorem block_pencil (t : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg m m h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg m m h (pencilAt A (m*h) t) := by
  have hs := isBlockAlgMat_scale t (isBlockAlgMat_id E uAlg m h hAlg)
  have eq := matEq_trans (Γ := Γ) (scaleMat_eq_mul_left t (identityMat (m*h)) (m*h) (m*h))
    (matMul_id_right (scalarMat t (m*h)) (m*h) (m*h))
  exact isBlockAlgMat_add (isBlockAlgMat_congr_matEq eq hs) (isBlockAlgMat_neg hA)

#print axioms block_pencil

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
