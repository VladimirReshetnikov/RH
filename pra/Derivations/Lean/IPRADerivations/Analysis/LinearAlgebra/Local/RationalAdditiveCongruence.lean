import IPRADerivations.Foundations.NumeralArithmetic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryFrobenius

/-! # Matrix congruences for addition and fixed scalar coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra exports


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matAdd_assoc matAdd_comm zeroMat matMul_zero_right)
open RationalCyclicAction (exchange)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub matMul_sub_right)
open RationalLocalExceptional (matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D h p U : PTm n}

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_addition)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add)
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq subst_scaleMat)
open RationalNaturalScaling (scalar_add)

theorem same_add (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] sameMod p A B h h) (cd : Γ ⊢[PRAAx] sameMod p C D h h) :
    Γ ⊢[PRAAx] sameMod p (matAdd A C h h) (matAdd B D h h) h h := by
  refine of_equal hp (sub_of_sum ?_) (sum_bound hp ab cd)
  exact matEq_trans (exchange _ _ _ _ _ _)
    (matAdd_congr_matEq (matAdd_sub_cancel _ _ _ _) (matAdd_sub_cancel _ _ _ _))

theorem same_sub_of_add (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] sameMod p (matAdd A B h h) C h h) :
    Γ ⊢[PRAAx] sameMod p A (matSub C B h h) h h := by
  have e := same_add hp eq (same_of_equal hp (matEq_refl (RationalBlockTriangular.matNeg B h h) h h))
  exact same_trans hp (same_of_equal hp (matEq_symm (sub_of_sum (matEq_refl _ _ _)))) e

theorem same_left (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U h h)
    (ab : Γ ⊢[PRAAx] sameMod p A B h h) :
    Γ ⊢[PRAAx] sameMod p (matMul U A h h h) (matMul U B h h h) h h :=
  of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _)) (integral_left hp u ab)

def scalarId (h : PTm n) (a : ℕ) := scaleMat (natCode (num a)) (identityMat h) h h

theorem scalarId_add (h : PTm n) (a b : ℕ) :
    Γ ⊢[PRAAx] matEq (matAdd (scalarId h a) (scalarId h b) h h) (scalarId h (a+b)) h h := by
  unfold scalarId
  ipra_rw [← num_addition a b] using [subst_matEq,subst_scaleMat,subst_natCode]
  exact matEq_trans (scalar_add _ _ _ _ _) (scaleMat_congr_matEq
    (rationalEq_of_eq (natCode_add _ _)) (matEq_refl _ _ _))

theorem scalarId_reduce {q a b c : ℕ} (h : PTm n) (hp : Γ ⊢[PRAAx] prime (num q))
    (eq : a+b = c ∨ a+b = q+c) :
    Γ ⊢[PRAAx] sameMod (num q) (matAdd (scalarId h a) (scalarId h b) h h) (scalarId h c) h h := by
  refine same_trans hp (same_of_equal hp (scalarId_add _ _ _)) ?_
  rcases eq with e | e
  · rw [e]
    exact same_of_equal hp (matEq_refl _ _ _)
  rw [e]
  have val := scaled_bound one hp (integralRect_identityMat _ h hp)
  ipra_rw [pPow_one] at val using [subst_bound,subst_scaleMat]
  exact of_equal hp (sub_of_sum (scalarId_add _ _ _)) val

#print axioms same_add
#print axioms same_sub_of_add
#print axioms scalarId_reduce

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
