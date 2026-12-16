import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramShear

/-! # A full orthonormal selection preserves the Gram determinant -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_multiply_congr)
open RationalLiftChainExchange (determinant_metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open private mul_unit from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramShear

variable {n : ℕ} {Γ : List (Fm PTm n)} {J e q : PTm n}

theorem full_gram (H E b : PTm n) (eq : Γ ⊢[PRAAx] e ≐ q)
    (orth : Γ ⊢[PRAAx] matEq (matMul (transpose J e q) J q e q) (identityMat q) q q) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H (matMul E J b e q) b q) q)
      (determinant (metricGram H E b e) e) := by
  ipra_rw [eq] at orth using [subst_matEq,subst_matMul,subst_transpose]
  ipra_rw [eq] using [subst_rationalEq,subst_determinant,subst_metricGram,subst_matMul]
  have sq := rationalEq_trans (determinant_matMul (Γ := Γ) (transpose J q q) J q)
    (rationalEq_multiply_congr (determinant_transpose J q) (rationalEq_refl _))
  have unit := rationalEq_trans (rationalEq_symm sq)
    (rationalEq_trans (determinant_congr_matEq _ _ _ orth) (determinant_identityMat q))
  exact rationalEq_trans (determinant_metricGram_right_factor H E J b q) (mul_unit unit)

#print axioms full_gram

end LeanProofs.IPRA.Analysis.RationalSelectedTests
