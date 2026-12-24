import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # An integral inverse for a periodic matrix

The power just before a positive period is an inverse on both sides.
It is integral whenever the original matrix is integral. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_succ commutes commute_power)
open RationalIntegralBlocks (integerRect integer_power)
open RationalMatrixAlgebra (matEq matEq_refl matEq_of_eq matEq_trans matEq_symm matMul identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S d N : PTm n}

def backAction (S d N : PTm n) := power S d (pred N)

ipra_subst backAction [subst_power,PTm.subst_pred]

theorem back_integer (N : PTm n) (is' : Γ ⊢[PRAAx] integerRect S d d) :
    Γ ⊢[PRAAx] integerRect (backAction S d N) d d :=
  integer_power (pred N) is'

theorem back_right (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul S (backAction S d N) d d d) (identityMat d) d d := by
  have step : Γ ⊢[PRAAx] power S d N ≐ power S d (succ (pred N)) := by
    ipra_rw [← Common.pos_of_one_le hn] using [subst_power]
  exact matEq_trans (matEq_symm (matEq_of_eq (step.eqTrans (power_succ S d (pred N))))) period

theorem back_left (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul (backAction S d N) S d d d) (identityMat d) d d := by
  have c : Γ ⊢[PRAAx] commutes S (power S d (pred N)) d :=
    commute_power (pred N) (matEq_refl _ _ _)
  exact matEq_trans (matEq_symm c) (back_right hn period)

#print axioms subst_backAction
#print axioms back_integer
#print axioms back_right
#print axioms back_left

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
