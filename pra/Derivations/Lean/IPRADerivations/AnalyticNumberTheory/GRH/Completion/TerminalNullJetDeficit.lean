import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetResidue

/-! The extra p-adic order supplied by a coefficient can cover a
deficit of the degree exponent at a lower jet degree. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open Primes (prime)
open TerminalJetDivisibility (degreeExponent degree_le_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_deficit (p H a b cost d N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le b d)
    (hc : Γ ⊢[PRAAx] le (N*L) cost)
    (low : Γ ⊢[PRAAx] lt (monus p one*(H+cost)) (b+monus p one*a)) :
    Γ ⊢[PRAAx] le (succ H) (degreeExponent p L N d + a) := by
  have bound := le_trans hd (degree_le_exponent p L N d hp.andE₁)
  ipra_cases (lt_or_le H (degreeExponent p L N d + a)) as [yes,no] with [bound,hc,low]
  · exact yes
  refine le_lt_absurd _ (le_trans (add_le_add_right (monus p one*a) bound) ?_) low
  exact le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (monus p one) (Common.add_le_add no hc))

#print axioms lower_deficit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
