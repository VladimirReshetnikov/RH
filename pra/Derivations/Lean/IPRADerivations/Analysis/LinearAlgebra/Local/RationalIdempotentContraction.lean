import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSylvesterContraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Off-diagonal maps between complementary idempotents vanish locally -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalBlockTriangular (zeroMat matMul_zero_right matAdd_assoc matAdd_comm matAdd_congr_matEq)
open RationalCyclicAction (commutes commute_mul flip)
open RationalIndependentColumns (idempotent complement complement_killed commute_complement)
open RationalLocalTiltingDescent (matSub_common_right matSub_sub_cancel)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matMul_sub_right
  matSub_zero_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

variable {P D M : PTm n}

theorem congruent_complement (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] bound p (matSub P A m m) m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (matSub (complement P m) (complement A m) m m) m m (ZT.ofNat one) := by
  have e : Γ ⊢[PRAAx] matEq (matSub (complement P m) (complement A m) m m) (matSub A P m m) m m := by
    refine matEq_trans (matAdd_assoc _ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm _ _ _ _)) ?_
    refine matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) ?_
    exact matSub_congr_matEq (matSub_sub_cancel _ _ _ _) (matEq_refl _ _ _)
  have rev := matEq_trans e (matEq_symm (matSub_common_right A P A m m))
  have z : Γ ⊢[PRAAx] bound p (matSub A A m m) m m (ZT.ofNat one) := by
    unfold bound boundRow
    ipra_enter [hi,hj] using [subst_cell,subst_atLeast,RationalMatrixTraceAndProjectors.subst_matSub]
    exact atLeast_of_rationalEq_zero _ _ _ (rationalEq_of_eq
      ((RationalMatrixTraceAndProjectors.matSub_at _ _ _ _ _ _ hi hj).eqTrans
        (RationalDivision.subtract_self _)))
  have sub := difference hp z near
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,sub,rev] using [subst_prime,subst_bound,subst_matEq,
    subst_cell,subst_atLeast,RationalMatrixTraceAndProjectors.subst_matSub]
  exact floor_of_equal _ _ _ _ hp (matEq_at rev hi hj) (cell_bound sub hi hj)

theorem separated (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] bound p (matSub P A m m) m m (ZT.ofNat one))
    (comm : Γ ⊢[PRAAx] commutes A D m)
    (fix : Γ ⊢[PRAAx] matEq (matMul P D m m m) D m m)
    (kill : Γ ⊢[PRAAx] matEq (matMul D P m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq D (zeroMat m m) m m := by
  apply contraction hp near near
  apply matEq_symm
  refine matEq_trans (matSub_congr_matEq (matMul_sub_left _ _ _ _ _ _)
    (matMul_sub_right _ _ _ _ _ _)) ?_
  refine matEq_trans (matSub_congr_matEq (matSub_congr_matEq fix comm)
    (matSub_congr_matEq kill (matEq_refl _ _ _))) ?_
  exact matEq_trans (matSub_common_right _ _ _ _ _) (matSub_zero_right _ _ _)

theorem off_diagonal (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] bound p (matSub P A m m) m m (ZT.ofNat one))
    (e : Γ ⊢[PRAAx] idempotent P m) (ap : Γ ⊢[PRAAx] commutes A P m)
    (am : Γ ⊢[PRAAx] commutes A M m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P M m m m) (complement P m) m m m) (zeroMat m m) m m := by
  have comm := commute_mul (commute_mul ap am) (commute_complement ap)
  apply separated hp near comm
  · exact RationalIndependentColumns.fixes_product _ (RationalIndependentColumns.fixes_product _ e)
  · have killed := matEq_trans (matEq_symm (commute_complement (matEq_refl (matMul P P m m m) m m)))
      (complement_killed e)
    exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ killed) (matMul_zero_right _ _ _ _))

#print axioms congruent_complement
#print axioms off_diagonal

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
