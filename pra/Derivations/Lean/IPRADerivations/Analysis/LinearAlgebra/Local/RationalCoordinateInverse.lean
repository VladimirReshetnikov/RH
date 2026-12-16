import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Transporting a left inverse through an equal-width factorization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L W V Q m a s : PTm n}

theorem coordinate_inverse
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m)
    (src : Γ ⊢[PRAAx] matEq (matMul V Q a s m) W a m)
    (size : Γ ⊢[PRAAx] m ≐ s) :
    Γ ⊢[PRAAx] matEq (matMul (matMul Q L s m a) V s a s) (identityMat s) s s := by
  have left := matEq_trans (matMul_assoc L V Q m a s m)
    (matEq_trans (matMul_congr_right L m a m src) inv)
  exact matEq_trans (matMul_assoc Q L V s m a s) (right_of_equal_width size.eqSymm left)

theorem integral_square (iq : Γ ⊢[PRAAx] integerRect Q s m) (size : Γ ⊢[PRAAx] m ≐ s) :
    Γ ⊢[PRAAx] integerMatrix Q s := by
  ipra_rw [size] at iq using [subst_integerRect]
  exact iq

#print axioms coordinate_inverse
#print axioms integral_square

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
