import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiColumns
import IPRADerivations.Foundations.SingleIndexSums

/-! # Jacobi products before applying a character

Sum the affine kernel in the two orders. For each nonzero residue
the count of products plus two power counts is q−2, with q extra
hits at one. The weighted version simultaneously covers all these
coefficients and permits arbitrary natural weights vanishing at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.SingleIndexSums (single_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q j t : PTm n}

theorem product_identity (f : PTm 2) (z : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hj : Γ ⊢[PRAAx] le one j) (off : Γ ⊢[PRAAx] inst2 f zero z ≐ zero) :
    Γ ⊢[PRAAx] powerTotal f q (succ j) z + powerTotal f q j z + productTotal f q j z ≐
      q * inst2 f one z + monus q two * ap2 (sumF f) q z :=
  (columns f j z hq).eqSymm.eqTrans ((fubini (matrix f) q q (data q j z)).eqSymm.eqTrans
    (rows f z hq hj off))

def hit : PTm 2 := eqb (var 1) (var 0)

theorem hit_at (a t : PTm n) : inst2 hit a t = eqb t a := by
  simp [inst2,hit]

theorem product_count (hq : Γ ⊢[PRAAx] prime q) (hj : Γ ⊢[PRAAx] le one j)
    (ht : Γ ⊢[PRAAx] le one t) (small : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] powerTotal hit q (succ j) t + powerTotal hit q j t + productTotal hit q j t ≐
      q * eqb t one + monus q two := by
  have off : Γ ⊢[PRAAx] inst2 hit zero t ≐ zero := by
    rw [hit_at]
    exact eqb_of_ne (.impI ((Common.ne_of_lt ht).wk.impE Prf.hyp0.eqSymm))
  have total : Γ ⊢[PRAAx] ap2 (sumF hit) q t ≐ one := by
    refine single_sum hit _ t _ _ small ?_
    ipra_enter [_hi]
    rw [hit_at]
    exact Common.mul_one_right' _
  refine (product_identity hit t hq hj off).eqTrans ?_
  rw [hit_at]
  exact congrAdd (.eqRefl _) ((congrMul (.eqRefl _) total).eqTrans (Common.mul_one_right _))

#print axioms product_identity
#print axioms hit_at
#print axioms product_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
