import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedRows

/-! # Pairing determinant after adjoining a dual block

Use the isotropic columns themselves in the complementary basis.
After a row permutation the pairing is block upper triangular with
an identity block. The remaining columns need no integrality here. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_vcat_left
  determinant_blockUpperTri)
open RationalBorderPairing (orthogonal_hcat_left)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_multiply_congr multiply_one_left rationalEq_recode)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalOrthogonalSplit (cross_symm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E J U W R B b k p t a : PTm n}

theorem unit_rows_abs (S : PTm n)
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant E a)) (natCode one))
    (rows : Γ ⊢[PRAAx] matEq (matMul E A a a b) B a b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (matMul A S a b a) a))
      (scalarAbs (determinant (matMul B S a b a) a)) := by
  have eq := matEq_trans (matEq_symm (matMul_assoc E A S a a b a))
    (matMul_congr_left S _ _ _ rows)
  have det := rationalEq_trans (rationalEq_symm (determinant_congr_matEq _ _ a eq))
    (determinant_matMul E (matMul A S a b a) a)
  exact rationalEq_symm (rationalEq_trans (abs_congr det) (rationalEq_trans (abs_mul _ _)
    (rationalEq_trans (rationalEq_multiply_congr unit (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)))))

theorem section_triangle (S : PTm n) (size : Γ ⊢[PRAAx] a ≐ k+t)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (bu : Γ ⊢[PRAAx] matEq (matMul B U t b k) (zeroMat t k) t k) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (vcatMat R B k t b) (hcatMat U S b k t) a b a) a)
      (determinant (matMul B S t b t) t) := by
  ipra_rw [size] using [subst_rationalEq,subst_determinant,subst_matMul]
  have eq := matEq_trans (matMul_vcat_left R B (hcatMat U S b k t) k t b (k+t))
    (matEq_vcatMat
      (matEq_trans (matMul_hcat_right R _ _ k b k t) (matEq_hcatMat ru (matEq_refl _ k t)))
      (matEq_trans (matMul_hcat_right B _ _ t b k t) (matEq_hcatMat bu (matEq_refl _ t t))))
  refine rationalEq_trans (determinant_congr_matEq _ _ _ eq)
    (rationalEq_trans (determinant_blockUpperTri _ _ _ k t) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat k) (rationalEq_refl _))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))

theorem stabilized_pairing (S : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J b))
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p) :
    let a := k+k+p
    let Z := stabilize U (readerDual J R b k) W b k p
    Γ ⊢[PRAAx] rationalEq
      (scalarAbs (determinant (pairing J Z (hcatMat U S b k (k+p)) b a) a))
      (scalarAbs (determinant (pairing J (hcatMat U W b k p) S b (k+p)) (k+p))) := by
  have orth := orthogonal_hcat_left _ _ _ _ _ _ _ _ uu (cross_symm _ _ _ _ _ _ sj uw)
  exact rationalEq_trans (unit_rows_abs _ (dual_first_abs k p) (stabilized_rows U W R k p sj nz))
    (abs_congr (section_triangle S (add_assoc k k p) ru orth))

#print axioms unit_rows_abs
#print axioms section_triangle
#print axioms stabilized_pairing

end LeanProofs.IPRA.Analysis.RationalBorderMetric
