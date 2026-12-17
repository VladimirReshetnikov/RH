import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedOrder

/-! # Detection of square-zero reductions in repeated blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (scalarOne)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq
  integralRect_matKron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S A h k i j F y : PTm n}

def leftTensor (S h k : PTm n) := matKron S (identityMat k) h h k k

ipra_subst leftTensor [subst_matKron,subst_identityMat]

theorem tensor_block (S A h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (leftTensor S h k) (blockMetric A h k) (h*k) (h*k) (h*k))
      (matKron S A h h k k) (h*k) (h*k) :=
  matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matMul_id_right _ _ _) (matMul_id_left _ _ _))

theorem tensor_square (S A h k : PTm n) :
    let B := blockMetric A h k
    Γ ⊢[PRAAx] matEq (matMul (leftTensor S h k) (matMul B B (h*k) (h*k) (h*k)) (h*k) (h*k) (h*k))
      (matKron S (matMul A A k k k) h h k k) (h*k) (h*k) := by
  intro B
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ (tensor_block S A h k)) ?_)
  exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matMul_id_right _ _ _) (matEq_refl _ _ _))

theorem tensor_square_test (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] reducedAt p F k) (is : Γ ⊢[PRAAx] integralRect p S h h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (unit : Γ ⊢[PRAAx] rationalEq (cell S i j) scalarOne)
    (iy : Γ ⊢[PRAAx] integralRect p (regRep F k y) k k) :
    let B := blockMetric (regRep F k y) h k
    let L := leftTensor S h k
    (Γ ⊢[PRAAx] bound p (matMul L (matMul B B (h*k) (h*k) (h*k)) (h*k) (h*k) (h*k))
      (h*k) (h*k) (ZT.ofNat one)) →
    (Γ ⊢[PRAAx] bound p (matMul L B (h*k) (h*k) (h*k)) (h*k) (h*k) (ZT.ofNat one)) := by
  intro B L sq
  have eq := tensor_square (Γ := Γ) S (regRep F k y) h k
  have low := recover_factor hp hi hj unit (of_equal hp (matEq_symm eq) sq)
  exact of_equal hp (tensor_block _ _ _ _) (tensor_integral_left hp is (reduced_apply red iy low))

#print axioms tensor_square
#print axioms tensor_square_test

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
