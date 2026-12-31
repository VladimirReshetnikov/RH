import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointConjugate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugationChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticPowers
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIsometryInverse

/-! # Inverse blocks in a cyclic basis

The adjoint switches the two block indices and applies the involution
on both sides. The same clearing works for the original and the inverse
matrix even when it has common factors with the local modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat_at isBlockAlgMat_ratInv)
open RationalBlockSchur (blk blk_congr_matEq subst_blk)
open RationalCyclicAction (commutes)
open RationalDivision (rationalEq_refl)
open RationalDoubleCoset (isometry traceBasis isometry_inverse_eq_adjoint)
open RationalIntegralBlocks (adjoint_conjugate)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_mul_left)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint_eq_rectMetricAdjoint inRegAlg blockMetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A h m i j U E a C Q J T S W B G : PTm n}

theorem RationalDoubleCoset.inverse_block (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h A)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (blk (ratInv A (U*h)) i j h)
      (matMul C (matMul (blk A j i h) C h h h) h h h) h h := by
  unfold traceBasis at b
  ipra_rcases b as ⟨_,star,_,_,_,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have eq := matEq_trans (isometry_inverse_eq_adjoint nz f)
    (matEq_symm (starAdjoint_eq_rectMetricAdjoint _ _ _ _ _ nz))
  exact matEq_trans (blk_congr_matEq eq hi hj) (adjoint_conjugate star nz f.andE₁.andE₁ hi hj)

namespace RationalQuadratic

theorem changed_conjugate (c : PTm n) (width : Γ ⊢[PRAAx] h ≐ m*two)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (star : Γ ⊢[PRAAx] matEq (outerChange (ratInv J m) C J m) G (m*two) (m*two))
    (pair : Γ ⊢[PRAAx] matEq W (matMul C (matMul B C h h h) h h h) h h) :
    let k := m*two
    Γ ⊢[PRAAx] matEq (changedBlock J c W m)
      (matMul G (matMul (changedBlock J c B m) G k k k) k k k) k k := by
  intro k
  ipra_rw [width] at pair using [subst_matEq,subst_matMul]
  have e := outer_conjugate_block (ratInv_mul_right _ _ nz) star pair
  unfold changedBlock
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) e) (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right G k k k (scaleMat_mul_right _ _ _ _ _ _))
    (scaleMat_mul_left _ _ _ _ _ _)

theorem changed_inverse (c : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C (two*m))
    (reg : Γ ⊢[PRAAx] inRegAlg E a (two*m) (matKron T (identityMat two) m m two two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (two*m) (blockMetric (companion Q) m two))
    (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (tr : Γ ⊢[PRAAx] matEq (matMul T J m m m) (matMul J S m m m) m m)
    (star : Γ ⊢[PRAAx] matEq (outerChange (ratInv J m) C J m) G (m*two) (m*two))
    (f : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C (two*m)) U (two*m) A)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let k := m*two
    let W := changedBlock J c (blk (ratInv A (U*(two*m))) i j (two*m)) m
    let D := changedBlock J c (blk A j i (two*m)) m
    Γ ⊢[PRAAx] commutes W (matKron S (identityMat two) m m two two) k ⋏
      respectsCompanion W Q m m ⋏ matEq W (matMul G (matMul D G k k k) k k k) k k := by
  have alg := b.andE₂.andE₁.andE₁
  have inv := isBlockAlgMat_ratInv alg f.andE₁.andE₁ f.andE₁.andE₂
  have g := changed_regular c alg reg q nz tr (isBlockAlgMat_at inv hi hj)
  have pair := RationalDoubleCoset.inverse_block b f hi hj
  exact .andI g.andE₁ (.andI g.andE₂ (changed_conjugate c (mul_comm two m) nz star pair))

#print axioms RationalDoubleCoset.inverse_block
#print axioms changed_conjugate
#print axioms changed_inverse

end RationalQuadratic
end LeanProofs.IPRA.Analysis
