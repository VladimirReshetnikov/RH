import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Subtracting two rounded multiples of a column

When the correction columns agree modulo Q, their difference
contributes a multiple of J Q to the difference of the remainders. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j d V R S J C D Q Z : PTm n}

theorem combine (hij : Γ ⊢[PRAAx] lt i j)
    (hr : Γ ⊢[PRAAx] matEq R
      (matAdd (scaleMat (natCode i) V d one) (scaleMat (natCode J) C d one) d one) d one)
    (hs : Γ ⊢[PRAAx] matEq S
      (matAdd (scaleMat (natCode j) V d one) (scaleMat (natCode J) D d one) d one) d one)
    (diff : Γ ⊢[PRAAx] matEq (matSub D C d one) (scaleMat (natCode Q) Z d one) d one) :
    Γ ⊢[PRAAx] matEq (matSub S R d one)
      (matAdd (scaleMat (natCode (monus j i)) V d one)
        (scaleMat (natCode (J*Q)) Z d one) d one) d one := by
  have split := matEq_trans (nat_scale_congr V d one (eq_add_of_le (le_of_lt hij)))
    (matEq_symm (nat_scale_add i (monus j i) V d one))
  have step := matEq_trans hs (matAdd_congr_matEq split (matEq_refl _ _ _))
  have correction := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode J)) diff)
    (nat_scale_mul J Q Z d one)
  refine matEq_trans ?_ (matAdd_congr_matEq (matEq_refl _ _ _) correction)
  ipra_mat_expr [step,hr]

#print axioms combine

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
