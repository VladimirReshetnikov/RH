import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonDimension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # Dimension and nonsingularity from scaled two-sided inverses -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border border_abs)
open RationalIndependentColumns (split_width_le)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L B m h N : PTm n}

theorem scaled_left_inverse (hn : Γ ⊢[PRAAx] le one N)
    (left : Γ ⊢[PRAAx] matEq (matMul L B m h m) (border N m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (ratInv (border N m) m) L m m h) B m h m)
      (identityMat m) m m := by
  have nz := nonzero_of_abs (pw_one_le hn m) (border_abs N m)
  exact matEq_trans (matMul_assoc _ L B m m h m)
    (matEq_trans (matMul_congr_right _ m m m left) (ratInv_mul_left _ m nz))

theorem double_inverse
    (left : Γ ⊢[PRAAx] matEq (matMul L B m h m) (border two m) m m)
    (right : Γ ⊢[PRAAx] matEq (matMul B L h m h) (border two h) h h) :
    Γ ⊢[PRAAx] h ≐ m ⋏ nonzero (determinant B h) := by
  have inv := scaled_left_inverse Common.one_le_two left
  have dim := le_antisymm (split_width_le (scaled_left_inverse Common.one_le_two right))
    (split_width_le inv)
  refine .andI dim ?_
  ipra_rw [← dim] at inv using [subst_matEq,subst_matMul,subst_identityMat]
  exact nonzero_det_of_left_inverse _ B h inv

#print axioms scaled_left_inverse
#print axioms double_inverse

end LeanProofs.IPRA.Analysis.RationalCoupled
