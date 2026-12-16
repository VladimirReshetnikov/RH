import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackPartition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # No congruences require no change of columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (subst_integerRow)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_zero)
open RationalKernelProduct (levelRestriction)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matEq_zero_rows)
open RationalStackPartition (empty_bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_empty (W p : PTm n) : Γ ⊢[PRAAx] integerRect W zero p := by
  unfold integerRect
  ipra_enter [hi] using [subst_integerRow]
  exact lt_irrefl _ _ (lt_of_lt_of_le hi (zero_le _))

theorem empty (W p M : PTm n) :
    Γ ⊢[PRAAx] levelRestriction M (identityMat p) p zero W (zeroMat zero p) (identityMat p) zero ⋏
      integerRect (zeroMat zero p) zero p := by
  refine .andI ?_ (integer_zero zero p)
  refine .andI (le_refl _) (.andI (integer_identity p) (.andI (integer_empty W p)
    (.andI ?_ (.andI (matEq_zero_rows _ _ p) ?_))))
  · ipra_rw [add_zero p] using [subst_integerRect]
    exact integer_identity p
  ipra_rw [add_zero p] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_id_left _ p p) (empty_bottom _ _ p p)

#print axioms empty

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
