import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Evaluating two stacked tests on split source coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_vcat_left)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq subst_scaleMat)
open RationalMatrixAlgebra
open RationalSelectedTests (stackRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S X Y A N p h b e d U : PTm n}

theorem first_coordinate (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (src : Γ ⊢[PRAAx] matEq S (vcatMat X Y p h d) b d) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat (identityMat p) (zeroMat p h) p p h) S p b d) X p d := by
  ipra_rw [dim] at src using [subst_matEq]
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_right _ p (p+h) d src) (top X Y p h d)

theorem last_coordinate (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (src : Γ ⊢[PRAAx] matEq S (vcatMat X Y p h d) b d) :
    Γ ⊢[PRAAx] matEq (matMul (reader p h) S h b d) Y h d := by
  ipra_rw [dim] at src using [subst_matEq]
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_right _ h (p+h) d src) (bot X Y p h d)

theorem test_coordinate (dim : Γ ⊢[PRAAx] b ≐ p+h) (rows : Γ ⊢[PRAAx] e ≐ h+h)
    (src : Γ ⊢[PRAAx] matEq S (vcatMat X Y p h d) b d)
    (tests : Γ ⊢[PRAAx] matEq A (stackRows (scaleMat (natCode N) (reader p h) h b) U h b) e b) :
    Γ ⊢[PRAAx] matEq (matMul A S e b d) (vcatMat (scaleMat (natCode N) Y h d)
      (matMul (matMul (scaleMat (natCode N) (reader p h) h b) U h b b) S h b d) h h d) e d := by
  have lower := matEq_trans (scaleMat_mul_right (Γ := Γ) (natCode N) (reader p h) S h b d)
    (scaleMat_congr_matEq (rationalEq_refl _) (last_coordinate dim src))
  ipra_rw [rows] at tests using [subst_matEq]
  ipra_rw [rows] using [subst_matEq,subst_matMul,subst_vcatMat,subst_scaleMat,subst_natCode]
  exact matEq_trans (matMul_congr_left S (h+h) b d tests)
    (matEq_trans (matMul_vcat_left _ _ S h h b d) (matEq_vcatMat lower (matEq_refl _ h d)))

#print axioms first_coordinate
#print axioms last_coordinate
#print axioms test_coordinate

end LeanProofs.IPRA.Analysis.RationalMetricGraph
