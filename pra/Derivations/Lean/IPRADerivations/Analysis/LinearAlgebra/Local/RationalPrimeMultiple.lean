import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNilpotentClearing

/-! # Divisibility through a matrix factor of the prime scalar -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalCyclicAction (commutes commute_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalLocalModuleLength (pPow pInvPow subst_pPow scaleMat_pInvPow_pPow)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p T S A m k e : PTm n}

def primeMultiple (p S T m : PTm n) :=
  matEq (matMul S T m m m) (scaleMat (pPow p one) (identityMat m) m m) m m

ipra_subst primeMultiple [subst_matEq,subst_matMul,subst_scaleMat,subst_pPow,subst_identityMat]

theorem prime_action (A k : PTm n) (st : Γ ⊢[PRAAx] primeMultiple p S T m) :
    Γ ⊢[PRAAx] matEq (matMul S (matMul T A m m k) m m k) (scaleMat (pPow p one) A m k) m k :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matEq_trans (matMul_congr_left _ _ _ _ st)
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))))

theorem prime_bound (hp : Γ ⊢[PRAAx] prime p) (st : Γ ⊢[PRAAx] primeMultiple p S T m)
    (i : Γ ⊢[PRAAx] integralRect p A m k) :
    Γ ⊢[PRAAx] bound p (matMul S (matMul T A m m k) m m k) m k (ZT.ofNat one) :=
  of_equal hp (prime_action _ _ st) (scaled_bound one hp i)

theorem prime_cancel (hp : Γ ⊢[PRAAx] prime p) (st : Γ ⊢[PRAAx] primeMultiple p S T m)
    (b : Γ ⊢[PRAAx] bound p (matMul S (matMul T A m m k) m m k) m k (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p A m k (ZT.ofNat zero) :=
  cancel_scale hp (of_equal hp (matEq_symm (prime_action _ _ st)) b)

theorem nilpotent_of_multiple (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] primeMultiple p S T m) (ts : Γ ⊢[PRAAx] primeMultiple p T S m)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T m e) (c : Γ ⊢[PRAAx] commutes T A m)
    (wf : Γ ⊢[PRAAx] wellFormedRect A m m)
    (b : Γ ⊢[PRAAx] bound p (matMul S A m m m) m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] nilpotentAt p A m e := by
  have comm : Γ ⊢[PRAAx] commutes T S m := matEq_trans ts (matEq_symm st)
  have d := divide_integral hp b
  refine nilpotent_product hp nil d ?_ wf ?_
  · exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (commute_mul comm c))
        (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)))
  · exact matEq_symm (matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (prime_action _ _ ts))
        (scaleMat_pInvPow_pPow _ _ _ _ _ hp)))

#print axioms prime_bound
#print axioms prime_cancel
#print axioms nilpotent_of_multiple

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
