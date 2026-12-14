import IPRADerivations.Algebra.FiniteSeries.ScalarSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NumeralOrder

/-! # Scalar separation from a numeral certificate

The five residues of the positive powers of 3 below exponent 6
modulo 7 are 3, 2, 6, 4, 5. Their separation persists at every
positive precision in the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open Primes (prime)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_lift_numeral (p a : ℕ) (k F R S : PTm n)
    (hp : Γ ⊢[PRAAx] prime (num p)) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p) k) F))
    (pos : 1 ≤ p) (cert : ∀ j, j < p - 1 → 0 < j → a ^ j % p ≠ 1) :
    Γ ⊢[PRAAx] primitiveResidue (num p) k F R S
      (primeLift (num p) k F R S (num a)) (pred (pw (num p) one)) := by
  have size : Γ ⊢[PRAAx] pred (pw (num p : PTm n) one) ≐ num (p - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    exact (congrPred (pw_one _)).eqTrans (pred_succ (num r))
  ipra_rw [size] using [subst_primitiveResidue]
  exact prime_lift_primitive_residue _ _ _ _ _ _ _ hp hk hF hR
    (ModularArithmetic.numeral_order_lower a p (p - 1) pos cert)

theorem prime_lift_three_seven (k F R S : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 7) k) F)) :
    Γ ⊢[PRAAx] primitiveResidue (num 7) k F R S
      (primeLift (num 7) k F R S (num 3)) (pred (pw (num 7) one)) :=
  prime_lift_numeral 7 3 k F R S (prime_num 7 2 (by decide) (by decide) (by decide))
    hk hF hR (by decide) (by decide)

#print axioms prime_lift_numeral
#print axioms prime_lift_three_seven

end LeanProofs.IPRA.Algebra.FiniteSeries
