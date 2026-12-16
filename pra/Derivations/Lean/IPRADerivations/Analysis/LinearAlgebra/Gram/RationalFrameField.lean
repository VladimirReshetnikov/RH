import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack

/-! # Block linearity of the frame product matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul
  isBlockAlgMat_scale isBlockAlgMat_neg)
open RationalBlockMatrices (subst_vcatMat)
open RationalBlockRank (stack_field)
open RationalBlockTriangular (subst_matNeg)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_matMul)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d t h E a Y : PTm n}

theorem products_field (x : Coordinates n) (N : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a t d h x.constraint)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h x.negPart)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h Y) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (t+one) (t+one) h (x.products Y N h (t*h) (d*h)) := by
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have rows := stack_field (isBlockAlgMat_matMul alg hc hy)
    (isBlockAlgMat_neg (isBlockAlgMat_scale (natCode N) (isBlockAlgMat_matMul alg hn hy)))
  ipra_rw [one_mul h,dim] at rows using [subst_isBlockAlgMat,subst_vcatMat,subst_matMul,
    subst_matNeg,subst_scaleMat,subst_natCode]
  exact rows

#print axioms products_field

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
