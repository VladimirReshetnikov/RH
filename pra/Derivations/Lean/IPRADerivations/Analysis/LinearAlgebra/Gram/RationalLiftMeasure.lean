import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular

/-! # Determinants of complementary rows and columns

If R kills V then [R; B] [W, V] is block lower triangular.
Its diagonal blocks are R W and B V. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat blockLowerTri matEq_hcatMat matEq_vcatMat matMul_vcat_left
  determinant_blockLowerTri)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R B W V d a b : PTm n}

theorem lift_lower (B W : PTm n) (ker : Γ ⊢[PRAAx] matEq (matMul R V a d b) (zeroMat a b) a b) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat R B a b d) (hcatMat W V d a b) (a+b) d (a+b))
      (blockLowerTri (matMul R W a d a) (matMul B W b d a) (matMul B V b d b) a b) (a+b) (a+b) := by
  refine matEq_trans (matMul_vcat_left R B _ a b d (a+b)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right R W V a d a b) (matEq_hcatMat (matEq_refl _ a a) ker)
  · exact matMul_hcat_right B W V b d a b

theorem lift_measure (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R V a d b) (zeroMat a b) a b) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (vcatMat R B a b d) d) (determinant (hcatMat W V d a b) d))
      (multiply (determinant (matMul R W a d a) a) (determinant (matMul B V b d b) b)) := by
  ipra_rw [dim] at ker using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_rationalEq,subst_multiply,subst_determinant,subst_vcatMat,
    subst_hcatMat,subst_matMul]
  exact rationalEq_trans (rationalEq_symm (determinant_matMul _ _ (a+b)))
    (rationalEq_trans (determinant_congr_matEq _ _ _ (lift_lower B W ker))
      (determinant_blockLowerTri _ _ _ a b))

#print axioms lift_lower
#print axioms lift_measure

end LeanProofs.IPRA.Analysis.RationalMetricGraph
