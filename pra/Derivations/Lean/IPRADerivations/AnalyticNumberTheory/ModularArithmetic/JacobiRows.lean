import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiWeightedKernel
import IPRADerivations.Foundations.SumTwoEdges

/-! # Summing the Jacobi kernel along the rows

The first two rows are constant. Every remaining row takes each
residue exactly once, so all those rows have the same weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.SumTwoEdges (middle_constant)
open NaturalAffinePermutation (sum_eq_of_affine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r j : PTm n}

theorem permuted_row (f : PTm 2) (j z : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hr : Γ ⊢[PRAAx] le two r) (small : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f)) r (pairT q (data q j z)) ≐ ap2 (sumF f) q z := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqSymm (sum_eq_of_affine f _ q (pw r j * r)
    (argument q j r) z _ (le_trans Common.one_le_two hq.andE₁) (argument_unit j hq hr small) ?_))
  ipra_enter [_hi] using [subst_data,subst_argument,subst_pairT,pw,subst_ap2]
  refine Prf.eqSymm ((row_at _ _ _ _ _ _).eqTrans ?_)
  exact congrInst2 f (rem_of_eq (affine _ _ _ _)) (.eqRefl _)

theorem first_row (f : PTm 2) (q z : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (off : Γ ⊢[PRAAx] inst2 f zero z ≐ zero) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f)) zero (pairT q (data q j z)) ≐ zero := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (mul_zero q))
  ipra_sum_const [_hi] with [hj,off] using [subst_data,subst_inst2]
  refine (row_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ off)
  exact congrInst2 f ((rem_of_eq (zero_row _ _ hj)).eqTrans (rem_zero _)) (.eqRefl _)

theorem second_row (f : PTm 2) (j z : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f)) one (pairT q (data q j z)) ≐ q * inst2 f one z := by
  refine (oB_at _ _ _ _).eqTrans ?_
  ipra_sum_const [_hi] with [hq] using [subst_data,subst_inst2,Fermat.subst_prime]
  exact (row_at _ _ _ _ _ _).eqTrans (congrInst2 f (one_row _ _ hq) (.eqRefl _))

theorem rows (f : PTm 2) (z : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hj : Γ ⊢[PRAAx] le one j) (off : Γ ⊢[PRAAx] inst2 f zero z ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (matrix f))) q (pairT q (data q j z)) ≐
      q * inst2 f one z + monus q two * ap2 (sumF f) q z := by
  refine (middle_constant _ _ (ap2 (sumF f) q z) hq.andE₁ ?_).eqTrans
    (congrAdd ((congrAdd (first_row f q z hj off) (second_row f j z hq)).eqTrans (zero_add _)) (.eqRefl _))
  ipra_enter [hr,small] with [hq] using [Fermat.subst_prime,subst_data,subst_pairT,subst_ap2]
  exact permuted_row f _ _ hq hr small

#print axioms permuted_row
#print axioms first_row
#print axioms second_row
#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
