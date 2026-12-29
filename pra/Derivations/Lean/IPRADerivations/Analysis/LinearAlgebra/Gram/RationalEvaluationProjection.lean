import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision

/-! # A common eigenrow on the algebra basis gives a quotient action

Use the projector P = I ⊗ uL. For each block T of a regular action
the eigenrow test gives (uL) T (uL) = (uL) T at the given precision.
Reading the two products blockwise proves P Z P = P Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at)
open RationalBlockSchur (blk subst_blk)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt transAt eqAt blocksAt blocksAtRow of_blocksAt integralRect_blk)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg blockMetric subst_blockMetric
  blk_mul_blockMetric_left blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k E u h L m Z i j : PTm n}

private theorem project_block (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let P := blockMetric (matMul u L h one h) m h
    let T := matMul P Z (m*h) (m*h) (m*h)
    Γ ⊢[PRAAx] modAt p k (blk (matMul T P (m*h) (m*h) (m*h)) i j h) (blk T i j h) h h := by
  intro P T
  have e := blk_mul_blockMetric_left (Γ := Γ) (matMul u L h one h) Z m m h i j hi hj
  have f := matEq_trans (blk_mul_blockMetric_right T (matMul u L h one h) m m h i j hi hj)
    (matMul_congr_left _ _ _ _ e)
  have a := project_regular hp alg iu il lu (integralRect_blk iz hi hj) (isBlockAlgMat_at mem hi hj) eig
  exact transAt hp (eqAt hp f) (transAt hp a (eqAt hp (matEq_symm e)))

theorem project_blocks (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L) :
    let P := blockMetric (matMul u L h one h) m h
    let T := matMul P Z (m*h) (m*h) (m*h)
    Γ ⊢[PRAAx] modAt p k (matMul T P (m*h) (m*h) (m*h)) T (m*h) (m*h) := by
  dsimp only
  apply of_blocksAt hp
  unfold blocksAt blocksAtRow
  ipra_enter [hi,hj] with [hp,alg,iu,il,lu,iz,mem,eig] using [subst_prime,subst_isCommRatAlg,
    subst_integralRect,subst_modAt,subst_matMul,subst_identityMat,subst_isBlockAlgMat,subst_basisEigenrow,
    subst_blk,subst_blockMetric]
  exact project_block hp alg iu il lu iz mem eig hi hj

theorem project_section (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L) :
    let P := matMul (inject m h u) (readRow m h L) (m*h) m (m*h)
    let T := matMul P Z (m*h) (m*h) (m*h)
    Γ ⊢[PRAAx] modAt p k (matMul T P (m*h) (m*h) (m*h)) T (m*h) (m*h) := by
  have e := inject_readRow (Γ := Γ) m h u L
  have f := matMul_congr_left Z (m*h) (m*h) (m*h) e
  exact transAt hp (eqAt hp (matEq_matMul f e)) (transAt hp
    (project_blocks hp alg iu il lu iz mem eig) (eqAt hp (matEq_symm f)))

#print axioms project_blocks
#print axioms project_section

end LeanProofs.IPRA.Analysis.RationalSplitColumn
