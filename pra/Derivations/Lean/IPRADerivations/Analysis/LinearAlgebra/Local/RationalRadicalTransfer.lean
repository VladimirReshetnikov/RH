import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Transferring divisibility through a commuting approximation -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd)
open RationalDivision (rationalEq_of_eq)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_add)
open RationalCyclicAction (commutes)
open RationalLocalTiltingDescent (matSub_sub_cancel)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub matMul_sub_left matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S A B C m k r : PTm n} {s : ZT n}

theorem sum_bound (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] bound p A m k s)
    (b : Γ ⊢[PRAAx] bound p B m k s) : Γ ⊢[PRAAx] bound p (matAdd A B m k) m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,b] using [subst_prime,subst_bound,subst_atLeast,subst_cell,subst_matAdd]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj))
    (atLeast_add hp (cell_bound a hi hj) (cell_bound b hi hj))

theorem from_difference (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] bound p (matSub A B m k) m k s)
    (b : Γ ⊢[PRAAx] bound p B m k s) : Γ ⊢[PRAAx] bound p A m k s :=
  of_equal hp (matEq_symm (matAdd_sub_cancel _ _ _ _)) (sum_bound hp diff b)

theorem transfer (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] bound p A m k s)
    (diff : Γ ⊢[PRAAx] bound p (matSub A B m k) m k s) :
    Γ ⊢[PRAAx] bound p B m k s :=
  of_equal hp (matEq_symm (matSub_sub_cancel _ _ _ _)) (difference hp h diff)

theorem transfer_right (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] bound p (matSub A B m k) m k s)
    (i : Γ ⊢[PRAAx] integralRect p C k r)
    (h : Γ ⊢[PRAAx] bound p (matMul A C m k r) m r s) :
    Γ ⊢[PRAAx] bound p (matMul B C m k r) m r s :=
  transfer hp h (of_equal hp (matEq_symm (matMul_sub_left _ _ _ _ _ _)) (integral_right hp diff i))

/-- If S(A−B) and SA² vanish to the required precision, so does SB².
Only A and B have to commute. -/
theorem transfer_square (hp : Γ ⊢[PRAAx] prime p)
    (i : Γ ⊢[PRAAx] integralRect p A m m) (j : Γ ⊢[PRAAx] integralRect p B m m)
    (c : Γ ⊢[PRAAx] commutes A B m)
    (diff : Γ ⊢[PRAAx] bound p (matMul S (matSub A B m m) k m m) k m s)
    (h : Γ ⊢[PRAAx] bound p (matMul S (matMul A A m m m) k m m) k m s) :
    Γ ⊢[PRAAx] bound p (matMul S (matMul B B m m m) k m m) k m s := by
  have d := of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _)) diff
  have ba := transfer_right hp d i (of_equal hp (matMul_assoc _ _ _ _ _ _ _) h)
  have ab := matEq_trans (matMul_assoc S A B k m m m)
    (matEq_trans (matMul_congr_right _ _ _ _ c) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
  exact of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (transfer_right hp d j (of_equal hp ab ba))

#print axioms transfer
#print axioms transfer_square

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
