import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicStride

/-! # Powers preserve entrywise congruence of integral matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matAdd_assoc matAdd_congr_matEq)
open RationalCyclicAction (power subst_power power_integral power_zero power_succ)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self matSub_congr_matEq matAdd_sub_cancel
  matMul_sub_left matMul_sub_right)
open RationalPrimeSumFloor (subst_atLeast)
open RationalPrimeValuationOrder (atLeast_of_rationalEq_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B C D h m k : PTm n}

def sameMod (p A B m k : PTm n) :=
  bound p (matSub A B m k) m k (ZT.ofNat one)

ipra_subst sameMod [subst_bound,subst_matSub]

theorem zero_bound (p m k : PTm n) (s : ZT n) :
    Γ ⊢[PRAAx] bound p (zeroMat m k) m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] using [subst_atLeast,subst_cell,subst_zeroMat]
  exact atLeast_of_rationalEq_zero _ _ _ (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj))

theorem same_of_equal (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] sameMod p A B m k :=
  of_equal hp (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ _ _))
    (zero_bound _ _ _ _)

theorem same_trans (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] sameMod p A B m k)
    (bc : Γ ⊢[PRAAx] sameMod p B C m k) : Γ ⊢[PRAAx] sameMod p A C m k := by
  refine of_equal hp (sub_of_sum ?_) (sum_bound hp ab bc)
  exact matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_sub_cancel _ _ _ _)) (matAdd_sub_cancel _ _ _ _))

theorem same_mul (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] integralRect p B m h)
    (c : Γ ⊢[PRAAx] integralRect p C h k)
    (ab : Γ ⊢[PRAAx] sameMod p A B m h) (cd : Γ ⊢[PRAAx] sameMod p C D h k) :
    Γ ⊢[PRAAx] sameMod p (matMul A C m h k) (matMul B D m h k) m k :=
  same_trans hp (of_equal hp (matEq_symm (matMul_sub_left _ _ _ _ _ _)) (integral_right hp ab c))
    (of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _)) (integral_left hp b cd))

theorem same_power (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A h h) (b : Γ ⊢[PRAAx] integralRect p B h h)
    (ab : Γ ⊢[PRAAx] sameMod p A B h h) :
    Γ ⊢[PRAAx] sameMod p (power A h j) (power B h j) h h := by
  ipra_binduct j using [subst_sameMod,subst_power]
  · ipra_rw [power_zero,power_zero] using [subst_sameMod]
    exact same_of_equal hp (matEq_refl _ _ _)
  · ipra_step [ih] with [hp,a,b,ab] using [subst_prime,subst_integralRect,subst_sameMod,subst_power]
    ipra_rw [power_succ,power_succ] using [subst_sameMod]
    exact same_mul hp b (power_integral _ _ _ _ hp a) ab ih

#print axioms same_trans
#print axioms same_mul
#print axioms same_power

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
