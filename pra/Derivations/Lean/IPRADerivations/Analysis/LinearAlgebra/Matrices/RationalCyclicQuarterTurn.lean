import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldCycle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # The half-turn of a fixed-point-free cyclic action

If an involution has no fixed vector other than zero, cancellation of
the difference from the identity gives minus the identity. In particular,
an action of exact period four with free powers squares to minus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_neg_right)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq matSub_anti)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E a U m : PTm n}

theorem negative_involution
    (sq : Γ ⊢[PRAAx] matEq (matMul A A m m m) (identityMat m) m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matSub A (identityMat m) m m) m)) :
    Γ ⊢[PRAAx] matEq A (matNeg (identityMat m) m m) m m := by
  apply RationalKernelProduct.cancel_left nz
  exact ipra_chain matEq_trans [
    matMul_sub_left _ _ _ _ _ _,
    matSub_congr_matEq sq (matMul_id_left _ _ _),
    matSub_anti A (identityMat m) m m,
    matEq_symm (matNeg_congr_matEq (matMul_id_right _ _ _)),
    matEq_symm (matMul_neg_right _ _ _ _ _)]

theorem quarter_turn (cycle : Γ ⊢[PRAAx] integralCycle E a U m (num 4)) :
    Γ ⊢[PRAAx] matEq (matMul U U m m m) (matNeg (identityMat m) m m) m m := by
  have period := cycle.andE₂.andE₂.andE₁
  have four : Γ ⊢[PRAAx] two+two ≐ num 4 := by ipra_ring
  ipra_rw [← four] at period using [subst_power,subst_matEq]
  have nz := freePowers_at cycle.andE₂.andE₂.andE₂ Common.one_le_two (le_succ_self (succ two))
  have sq := matEq_trans (matEq_symm (power_add U m two two)) period
  refine matEq_trans ?_ (negative_involution sq nz)
  ipra_rw [power_succ U m one, power_succ U m zero, power_zero] using [subst_matEq,subst_matMul]
  exact matEq_symm (matMul_congr_right U m m m (matMul_id_right U m m))

#print axioms negative_involution
#print axioms quarter_turn

end LeanProofs.IPRA.Analysis.RationalCyclicAction
