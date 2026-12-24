import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns

/-! # An integral eigenvector from a nonzero matrix

Right multiplication by a standard column reads the eigenvalue
equation at any index. The first nonzero column gives a witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalEigenColumn

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (colOfMat stdCol matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P W d k r j : PTm n}

theorem eigen_at (eq : Γ ⊢[PRAAx] matEq (matMul P W d d k) (scaleMat r W d k) d k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (matMul P (colOfMat W j d) d d one)
      (scaleMat r (colOfMat W j d) d one) d one := by
  have read := matMul_stdCol W d k j hj
  exact ipra_chain matEq_trans [
    matMul_congr_right P d d one (matEq_symm read),
    matMul_replace_left (stdCol k j) one eq,
    scaleMat_mul_right r W (stdCol k j) d k one,
    scaleMat_congr_matEq (rationalEq_refl r) read]

theorem eigenColumn_spec (iw : Γ ⊢[PRAAx] integerRect W d k)
    (nz : Γ ⊢[PRAAx] neg (matEq W (zeroMat d k) d k))
    (eq : Γ ⊢[PRAAx] matEq (matMul P W d d k) (scaleMat r W d k) d k) :
    let γ := eigenColumn W d k
    Γ ⊢[PRAAx] integerRect γ d one ⋏ neg (vecZero γ d) ⋏
      matEq (matMul P γ d d one) (scaleMat r γ d one) d one := by
  intro γ
  have h := liveIndex_spec nz
  exact .andI (integer_column iw h.andE₁) (.andI h.andE₂ (eigen_at eq h.andE₁))

#print axioms eigen_at
#print axioms eigenColumn_spec

end LeanProofs.IPRA.Analysis.RationalEigenColumn
