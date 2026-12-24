import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Absolute norm of a repeated regular block

An integral block repeated n times contributes its absolute determinant
to the power n. A regular representation has normalized entries, so its
integrality follows from the block identity. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAbsoluteProduct (abs_congr)
open RationalBlockRank (absolute_power)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_identity integer_kron
  integer_regular wellFormedRect_regRep)
open RationalKroneckerProduct (matKron determinant_matKron_id_left)
open RationalMatrixAlgebra (identityMat matEq determinant_congr_matEq determinant_congr)
open RationalOrthogonalBasis (natCode_inj)
open RationalResidualBlock (integer_of_matEq)
open RationalStarAlgebraTraceForm (regRep)

variable {k : ℕ} {Γ : List (Fm PTm k)} {A B E F X Y d h n : PTm k}

theorem kronecker_weight (ia : Γ ⊢[PRAAx] integerRect A d d)
    (ib : Γ ⊢[PRAAx] integerRect B h h) (dim : Γ ⊢[PRAAx] d ≐ n * h)
    (eq : Γ ⊢[PRAAx] matEq A (matKron (identityMat n) B n n h h) d d) :
    Γ ⊢[PRAAx] weight A d ≐ pw (weight B h) n := by
  have det := rationalEq_trans (determinant_congr_matEq _ _ d eq)
    (rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) dim))
      (determinant_matKron_id_left B n h))
  exact natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight ia))
    (rationalEq_trans (abs_congr det) (absolute_power n (absolute_weight ib))))

theorem norm_kronecker (base : Γ ⊢[PRAAx] integerBasis F h)
    (iy : Γ ⊢[PRAAx] integerRect Y h one) (dim : Γ ⊢[PRAAx] d ≐ n * h)
    (eq : Γ ⊢[PRAAx] matEq (regRep E d X)
      (matKron (identityMat n) (regRep F h Y) n n h h) d d) :
    Γ ⊢[PRAAx] norm E d X ≐ pw (norm F h Y) n := by
  have ib : Γ ⊢[PRAAx] integerRect (regRep F h Y) h h := integer_regular base iy
  have block := integer_kron (integer_identity n) ib
  ipra_rw [← dim] at block using [subst_integerRect]
  have ia := integer_of_matEq (wellFormedRect_regRep E d X) eq block
  exact kronecker_weight ia ib dim eq

#print axioms kronecker_weight
#print axioms norm_kronecker

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
