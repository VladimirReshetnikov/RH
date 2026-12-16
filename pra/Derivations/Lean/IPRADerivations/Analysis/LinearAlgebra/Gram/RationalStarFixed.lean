import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference

/-! # Fixed elements of a rational star algebra

The product of an element and its conjugate is fixed by the involution.
Multiplication by a fixed element therefore commutes with conjugation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq)
open RationalSelectedTests (algMul_left_comm algStar_mul)
open RationalStarAlgebraTraceForm (isStarAlg isCommRatAlg algMul algStar algStar_invol
  regRep regRep_algStar regRep_congr_matEq algCoords_regRep isStarAlg_invol_C)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h D : PTm n}

theorem algMul_comm (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) (x y : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E h x y) (algMul E h y x) h one := by
  have right (z : PTm n) := algCoords_regRep E a h z comm.andE₁
  exact matEq_trans (matMul_congr_right _ h h one (matEq_symm (right y)))
    (matEq_trans (algMul_left_comm comm x y a) (matMul_congr_right _ h h one (right x)))

theorem star_product_fixed (star : Γ ⊢[PRAAx] isStarAlg E a C h) (x : PTm n) :
    Γ ⊢[PRAAx] matEq (algStar C h (algMul E h x (algStar C h x)))
      (algMul E h x (algStar C h x)) h one :=
  matEq_trans (algStar_mul star x (algStar C h x))
    (matEq_trans (matMul_congr_right _ h h one (algStar_invol E a C h x star))
      (algMul_comm star.andE₁ _ x))

theorem commute_of_fixed (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (fixed : Γ ⊢[PRAAx] matEq (algStar C h D) D h one) :
    Γ ⊢[PRAAx] matEq (matMul C (regRep E h D) h h h) (matMul (regRep E h D) C h h h) h h := by
  let R := matMul (regRep E h D) C h h h
  have conj := matEq_trans (matEq_symm (regRep_congr_matEq (E := E) fixed)) (regRep_algStar E a C h D star)
  exact matEq_trans (matMul_congr_right C h h h conj)
    (matEq_trans (matEq_symm (matMul_assoc C C R h h h h))
      (matEq_trans (matMul_congr_left R h h h (isStarAlg_invol_C star)) (matMul_id_left R h h)))

theorem star_fixed (star : Γ ⊢[PRAAx] isStarAlg E a C h) (δ ε N : PTm n) :
    let D := matSub (algMul E h δ (algStar C h δ))
      (scaleMat (natCode (pw N two)) (algMul E h ε (algStar C h ε)) h one) h one
    Γ ⊢[PRAAx] matEq (algStar C h D) D h one ⋏
      matEq (matMul C (regRep E h D) h h h) (matMul (regRep E h D) C h h h) h h := by
  intro D
  have fixed : Γ ⊢[PRAAx] matEq (algStar C h D) D h one := by
    refine matEq_trans (matMul_sub_right C _ _ h h one) (matSub_congr_matEq (star_product_fixed star δ) ?_)
    exact matEq_trans (scaleMat_mul_left _ C _ h h one)
      (scaleMat_congr_matEq (rationalEq_refl _) (star_product_fixed star ε))
  exact .andI fixed (commute_of_fixed star fixed)

#print axioms star_product_fixed
#print axioms commute_of_fixed
#print axioms star_fixed

end LeanProofs.IPRA.Analysis.RationalCoupled
