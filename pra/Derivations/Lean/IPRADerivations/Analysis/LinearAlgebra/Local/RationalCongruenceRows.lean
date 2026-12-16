import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # Congruence equations as a kernel with extra coordinates

For W S = C R the columns of [S; −R] are killed by [W C].
The final coordinate columns of the latter recover C itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_left matAdd_neg_cancel)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem annihilate (W C S R p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul W S q p p) (matMul C R q q p) q p) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat W C q p q) (vcatMat S (matNeg R q p) p q p)
      q (p+q) p) (zeroMat q p) q p :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ q p q p)
    (matEq_trans (matAdd_congr_matEq eq (matMul_neg_right C R q q p)) (matAdd_neg_cancel _ _ _))

theorem recover_last (W C p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat W C q p q) (vcatMat (zeroMat p q) (identityMat q) p q q)
      q (p+q) q) C q q :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ q p q q)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right q p q W) (matMul_id_right C q q))
      (matAdd_zero_left C q q))

theorem scalar_rows (M R p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (border M q) R q q p) (scaleMat (natCode M) R q p) q p :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left R q p))

#print axioms annihilate
#print axioms recover_last
#print axioms scalar_rows

end LeanProofs.IPRA.Analysis.RationalKernelProduct
