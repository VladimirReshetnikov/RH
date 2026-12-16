import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Differences of matrix lifts with a common reduction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (integralRect_matAdd integralRect_matNeg matAdd matAdd_assoc
  matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_right matNeg)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq
  matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matSub_common_left (E X Y m n' : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd E X m n') (matAdd E Y m n') m n')
      (matSub X Y m n') m n' := by
  let D := matSub X Y m n'
  let B := matAdd E Y m n'
  have rearrange := matEq_trans (matAdd_congr_matEq (matEq_refl (Γ := Γ) D m n')
      (matAdd_comm E Y m n'))
    (matEq_trans (matEq_symm (matAdd_assoc D Y E m n'))
      (matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel X Y m n') (matEq_refl E m n'))
        (matAdd_comm X E m n')))
  exact matEq_trans (matSub_congr_matEq (matEq_symm rearrange) (matEq_refl B m n'))
    (matEq_trans (matAdd_assoc D B (matNeg B m n') m n')
      (matEq_trans (matAdd_congr_matEq (matEq_refl D m n') (matAdd_neg_cancel B m n'))
        (matAdd_zero_right D m n')))

theorem difference_of_common_reduction (F F' E C C' a M : PTm n)
    (h : Γ ⊢[PRAAx] matEq F (matAdd E (scaleMat (natCode M) C a a) a a) a a)
    (h' : Γ ⊢[PRAAx] matEq F' (matAdd E (scaleMat (natCode M) C' a a) a a) a a) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (matSub C' C a a) a a) (matSub F' F a a) a a :=
  matEq_trans (RationalLocalExceptional.scaleMat_add (natCode M) C' (matNeg C a a) a a)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ a a) (RationalLocalExceptional.scaleMat_neg _ C a a))
      (matEq_symm (matEq_trans (matSub_congr_matEq h' h) (matSub_common_left E _ _ a a))))

/-- Multiplying the difference of two lifts by a right inverse of the first
turns the difference into a congruence to the identity. -/
theorem level_difference (F F' R B a M : PTm n)
    (right : Γ ⊢[PRAAx] matEq (matMul F' R a a a) (identityMat a) a a)
    (diff : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) B a a) (matSub F' F a a) a a) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (matMul B R a a a) a a)
      (matSub (identityMat a) (matMul F R a a a) a a) a a :=
  matEq_trans (matEq_symm (scaleMat_mul_right (natCode M) B R a a a))
    (matEq_trans (matMul_congr_left R a a a diff)
      (matEq_trans (matMul_sub_left F' F R a a a)
        (matSub_congr_matEq right (matEq_refl (matMul F R a a a) a a))))

theorem integral_level_correction (p C C' R a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integralRect p C a a)
    (hc' : Γ ⊢[PRAAx] integralRect p C' a a)
    (hr : Γ ⊢[PRAAx] integralRect p R a a) :
    Γ ⊢[PRAAx] integralRect p (matMul (matSub C' C a a) R a a a) a a :=
  integralRect_matMul p _ R a a a hp
    (integralRect_matAdd p C' _ a a hp hc' (integralRect_matNeg p C a a hp hc)) hr

#print axioms difference_of_common_reduction
#print axioms level_difference
#print axioms integral_level_correction

end LeanProofs.IPRA.Analysis.RationalMetricPairing
