import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical

/-! Track the ratio of the two Euler products without
division. If k primes have occurred before a new prime i,
then i ≥ k+2. Multiplying by i/(i-1) raises the bound
on the ratio from k+1 to k+2. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors

open_ipra exports
open EulerProduct (eB pB F₁ F₂ inst2_e inst2_pB inst2_F₁ inst2_F₂ PP euler_product_at)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bounds (i k U V : PTm n) :=
  ((k ≐ zero) ⋎ le (k+two) i) ⋏ le (pw two k) U ⋏ le U ((k+one)*V)

ipra_subst bounds

theorem skip (i k U V : PTm n) (h : Γ ⊢[PRAAx] bounds i k U V) :
    Γ ⊢[PRAAx] bounds (succ i) k U V := by
  refine .andI ?_ h.andE₂
  ipra_cases h.andE₁ as [a,b]
  · exact .orI₁ a
  · exact .orI₂ (by ipra_le! with [b])

theorem include_prime (i k U V : PTm n) (h : Γ ⊢[PRAAx] bounds i k U V)
    (hi : Γ ⊢[PRAAx] le two i) :
    Γ ⊢[PRAAx] bounds (succ i) (succ k) (U*i) (V*monus i one) := by
  have gap : Γ ⊢[PRAAx] le (k+two) i := by
    ipra_cases h.andE₁ as [z,l] with [hi]
    · ipra_rw [z,zero_add]
      exact hi
    · exact l
  refine .andI (.orI₂ (by ipra_le! with [gap])) (.andI ?_ ?_)
  · exact le_congr (pw_succ two k).eqSymm (.eqRefl _) (Common.mul_le_mul h.andE₂.andE₁ hi)
  · have e := eq_add_of_le (le_trans Common.one_le_two hi)
    have fee : Γ ⊢[PRAAx] le ((k+one)*i) ((succ k+one)*monus i one) := by
      ipra_rw [e] at gap
      refine le_congr (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _) ?_
      ipra_le sl gap
    ipra_le 𝔞 i*sl h.andE₂.andE₂ + 𝔞 V*sl fee

theorem alternatives (i N : PTm n) :
    Γ ⊢[PRAAx] (inst2 eB i N ≐ zero) ⋎ (inst2 eB i N ≐ one ⋏ le two i) := by
  rw [inst2_e]
  ipra_cases (Valuation.isP_01 i) as [z,p]
  · exact .orI₁ (mul_eq_zero_of_left z)
  · ipra_cases (eq_or_ne (rem N i) zero) as [d,d] with [p]
    · exact .orI₂ (.andI ((congrMul p (eqb_of_eq d)).eqTrans (one_mul _))
        (Valuation.prime_of_isP p).andE₁)
    · exact .orI₁ (mul_eq_zero_of_right (eqb_of_ne d))

#print axioms include_prime
#print axioms alternatives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors
