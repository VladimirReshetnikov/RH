import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionSpecial

/-! # The right factor fixes common padding in the first summand -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : OrbitMap n} {X Y W M R T p b s P J t : PTm n}

private theorem mapped_padding (u : Γ ⊢[PRAAx] U.allowed W M R T p b s)
    (x : Γ ⊢[PRAAx] matEq X (stack J (zeroMat b t) (zeroMat p t) p b t) (p+(b+p)) t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul U.matrix X q q t)
      (stack J (zeroMat b t) (zeroMat p t) p b t) q t := by
  intro q
  refine matEq_trans (matMul_congr_right U.matrix q q t x)
    (matEq_trans (matMul_congr_left _ q q t u.andE₂.andE₂) ?_)
  exact shear_fixes U.corner U.column J (matMul_zero_right p b t U.row)

theorem fixed_padding (u : Γ ⊢[PRAAx] U.allowed W M R T p b s)
    (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X (p+(b+p))))
    (x : Γ ⊢[PRAAx] matEq (matMul X P (p+(b+p)) (p+(b+p)) t)
      (stack J (zeroMat b t) (zeroMat p t) p b t) (p+(b+p)) t)
    (y : Γ ⊢[PRAAx] matEq (matMul Y P (p+(b+p)) (p+(b+p)) t)
      (stack J (zeroMat b t) (zeroMat p t) p b t) (p+(b+p)) t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (rightFactor U.matrix V.matrix X Y q) P q q t) P q t :=
  rightFactor_fixes (special_nonzero u.andE₁) nz
    (matEq_trans (mapped_padding u x) (matEq_symm (mapped_padding v y)))

#print axioms fixed_padding

end LeanProofs.IPRA.Analysis.RationalSplitColumn
