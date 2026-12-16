import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameField

/-! # Block linearity of a pulled frame and its source columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul
  isBlockAlgMat_ratInv isBlockAlgMat_scale)
open RationalBlockMatrices (subst_vcatMat)
open RationalBlockRank (stack_field)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h g d t F Y : PTm n}

theorem pull_field (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a d d h F)
    (nz : Γ ⊢[PRAAx] nonzero (determinant F (d*h)))
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h Y) :
    Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h
      (matMul (ratInv F (d*h)) Y (d*h) (d*h) (t*h+h)) := by
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  ipra_rw [← dim] using [subst_isBlockAlgMat,subst_matMul,subst_ratInv]
  exact isBlockAlgMat_matMul comm.andE₁ (isBlockAlgMat_ratInv comm hf nz) hy

theorem source_field (x z : Coordinates n) (N : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a g d h x.pos)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h z.negPart)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h Y) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) (t+one) h
      (x.sourceColumns z Y N (g*h) h (t*h) (d*h)) := by
  have rows : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have cols : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have src := isBlockAlgMat_matMul alg (stack_field hp hn) (isBlockAlgMat_scale (natCode N) hy)
  ipra_rw [one_mul h,rows,cols] at src using [subst_isBlockAlgMat,subst_matMul,subst_vcatMat,
    subst_scaleMat,subst_natCode]
  exact src

#print axioms pull_field
#print axioms source_field

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
