import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderCertificates

/-! # Apply a factorial quotient to a weighted balance

If q divides N!, the two weights coincide. In the remaining case
the charge vanishes, so rounding down the saving still gives a bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Primes

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The charge U is supported below N. The saving S can have a tail. -/
theorem factorial_weighted_balance {q N a m c v G C S T U : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (scale : Γ ⊢[PRAAx] a*m ≐ c*v*q)
    (balance : Γ ⊢[PRAAx] a*G + c*fact N*(C+v*S) ≐ c*fact N*v*(T+U))
    (off : Γ ⊢[PRAAx] le N q ⟶ U ≐ zero) :
    Γ ⊢[PRAAx] le (a*(G+m*quo (fact N) q*S) + c*fact N*C)
      (c*fact N*v*T + a*(m*quo (fact N) q*U)) := by
  have exactCharge : Γ ⊢[PRAAx] q*quo (fact N) q*U ≐ fact N*U := by
    ipra_rcases le_total q N as small | large with [hq,off]
    · exact congrMul (factorial_quotient q N hq small) (.eqRefl _)
    · have z := off.impE large
      exact (mul_eq_zero_of_right z).eqTrans (mul_eq_zero_of_right z).eqSymm
  have bound := Division.mul_quo_le (x := fact N) (Common.pos_of_one_le hq)
  ipra_le 𝔞 (c*v*S)*sl bound with -natEq balance + 𝔞 (c*v)*natEq exactCharge +
    (𝔞 U - 𝔞 S)*𝔞 (quo (fact N) q)*natEq scale

#print axioms factorial_weighted_balance

end LeanProofs.IPRA.AnalyticNumberTheory.Primes
