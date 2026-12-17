import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareZeroTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Trace tests against commuting integral matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (commutes commute_mul)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalPrimeSumFloor (atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C p m : PTm n} {s : ZT n}

theorem square_product (hp : Γ ⊢[PRAAx] prime p) (c : Γ ⊢[PRAAx] commutes A B m)
    (b : Γ ⊢[PRAAx] integralRect p B m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul A A m m m) m m s) :
    Γ ⊢[PRAAx] bound p (matMul (matMul A B m m m) (matMul A B m m m) m m m) m m s := by
  refine of_equal hp ?_ (integral_right hp (integral_right hp sq b) b)
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ ?_)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm c)) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

theorem trace_test (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul A A m m m) m m (ZT.ofNat one))
    (b : Γ ⊢[PRAAx] integralRect p B m m) (ab : Γ ⊢[PRAAx] commutes A B m)
    (c : Γ ⊢[PRAAx] integralRect p C m m) (ac : Γ ⊢[PRAAx] commutes A C m) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (matTrace (matMul C (matMul A B m m m) m m m) m) := by
  have bc := integralRect_matMul _ _ _ _ _ _ hp b c
  have abc := integralRect_matMul _ _ _ _ _ _ hp a bc
  have t := square_zero_trace hp abc (square_product hp (commute_mul ab ac) bc sq)
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq ((matTrace_mul_cyclic _ _ _ _).eqTrans
    (matTrace_congr_matEq (matMul_assoc _ _ _ _ _ _ _)))) t

#print axioms square_product
#print axioms trace_test

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
