import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation

/-! # Transporting a matrix product through matching tests

If the two tests agree, a product rule passes to the retained
actions. On a miss the zero matrix absorbs the multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open RationalBlockTriangular (matMul_zero_right matMul_zero_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2}
  {i k z j b X s y : PTm n}

theorem kept_mul_left
    (test : Γ ⊢[PRAAx] eqb (inst2 t k z) j ≐ eqb (inst2 t i z) b)
    (prod : Γ ⊢[PRAAx] matEq (inst2 A k y) (matMul X (inst2 A i y) s s s) s s) :
    Γ ⊢[PRAAx] matEq (inst2 (kept t A) k (arguments j s z y))
      (matMul X (inst2 (kept t A) i (arguments b s z y)) s s s) s s := by
  ipra_cases (eq_or_ne (inst2 t i z) b) as [hit,miss] with [test,prod]
  · have kHit := Common.eq_of_eqb (test.eqTrans (eqb_of_eq hit))
    ipra_rw [kept_hit A s y kHit,kept_hit A s y hit] using [subst_matEq,subst_matMul]
    exact prod
  have kMiss := Common.ne_of_eqb_zero (test.eqTrans (eqb_of_ne miss))
  ipra_rw [kept_miss A s y kMiss,kept_miss A s y miss] using [subst_matEq,subst_matMul]
  exact matEq_symm (matMul_zero_right s s s X)

theorem kept_mul_right
    (test : Γ ⊢[PRAAx] eqb (inst2 t k z) j ≐ eqb (inst2 t i z) b)
    (prod : Γ ⊢[PRAAx] matEq (inst2 A k y) (matMul (inst2 A i y) X s s s) s s) :
    Γ ⊢[PRAAx] matEq (inst2 (kept t A) k (arguments j s z y))
      (matMul (inst2 (kept t A) i (arguments b s z y)) X s s s) s s := by
  ipra_cases (eq_or_ne (inst2 t i z) b) as [hit,miss] with [test,prod]
  · have kHit := Common.eq_of_eqb (test.eqTrans (eqb_of_eq hit))
    ipra_rw [kept_hit A s y kHit,kept_hit A s y hit] using [subst_matEq,subst_matMul]
    exact prod
  have kMiss := Common.ne_of_eqb_zero (test.eqTrans (eqb_of_ne miss))
  ipra_rw [kept_miss A s y kMiss,kept_miss A s y miss] using [subst_matEq,subst_matMul]
  exact matEq_symm (matMul_zero_left s s s X)

#print axioms kept_mul_left
#print axioms kept_mul_right

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
