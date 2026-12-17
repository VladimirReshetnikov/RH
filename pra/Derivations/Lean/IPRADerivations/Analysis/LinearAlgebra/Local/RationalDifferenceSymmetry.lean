import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Symmetry of the valuation bound on a matrix difference -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_neg_cancel matAdd_assoc
  matAdd_comm matAdd_zero_right matNeg subst_matNeg matNeg_at)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B C m k : PTm n} {s : ZT n}

theorem sub_of_sum (e : Γ ⊢[PRAAx] matEq (matAdd A B m k) C m k) :
    Γ ⊢[PRAAx] matEq (matSub C B m k) A m k :=
  matEq_trans (matAdd_congr_matEq (matEq_symm e) (matEq_refl (matNeg B m k) m k))
    (matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _)
      (matAdd_neg_cancel _ _ _)) (matAdd_zero_right _ _ _)))

theorem neg_bound (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] bound p A m k s) :
    Γ ⊢[PRAAx] bound p (matNeg A m k) m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a] using [subst_prime,subst_bound,subst_atLeast,subst_matNeg,subst_cell]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matNeg_at _ _ _ _ _ hi hj))
    (atLeast_negative hp (cell_bound a hi hj))

theorem reverse_difference (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p (matSub A B m k) m k s) :
    Γ ⊢[PRAAx] bound p (matSub B A m k) m k s := by
  refine of_equal hp (sub_of_sum ?_) (neg_bound hp a)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (matAdd_sub_cancel A B m k))) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (matEq_trans (matAdd_comm _ _ _ _) (matAdd_neg_cancel _ _ _))
      (matEq_refl _ _ _)) (RationalBlockTriangular.matAdd_zero_left _ _ _))

#print axioms reverse_difference

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
