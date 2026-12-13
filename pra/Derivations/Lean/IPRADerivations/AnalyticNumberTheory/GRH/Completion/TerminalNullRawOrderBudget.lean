import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGridProductScalar

/-! Retain the common root residue of the degree and the raw exponential order. Charge the entire shift before integer division. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (scales rootExponent factorialCost)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (V D I m g t w a y : PTm n) :=
  le (V*I*m + V*D*a) (V*g + I*t + V*D*(w+y))
ipra_subst budget

theorem scaled_bound (p V D I C d m s q r g t w a y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (scale : Γ ⊢[PRAAx] scales p D I C)
    (degree : Γ ⊢[PRAAx] d ≐ D*s + r)
    (order : Γ ⊢[PRAAx] D*q + r ≐ (p+one)*m + g)
    (h : Γ ⊢[PRAAx] budget V D I m g t w a y) :
    Γ ⊢[PRAAx] le (V*D*(s+factorialCost p m+a)) (V*d + I*t + V*D*(w+q+y)) := by
  have cost := TerminalJetExponential.covers p D I C m hp scale
  unfold rootExponent at cost
  unfold budget at h
  ipra_le sl h + 𝔞 V * sl cost with 𝔞 V * natEq degree + 𝔞 V * natEq order

theorem rounded_bound (p J D I C d m s q r g t w a y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (scale : Γ ⊢[PRAAx] scales p D I C)
    (degree : Γ ⊢[PRAAx] d ≐ D*s + r)
    (order : Γ ⊢[PRAAx] D*q + r ≐ (p+one)*m + g)
    (h : Γ ⊢[PRAAx] budget (pw p J) D I m g t w a y) :
    Γ ⊢[PRAAx] le (s+factorialCost p m+a) (shiftPrice p J D I d w t+q+y) := by
  have hv := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hv scale.andE₁)
  have bound := scaled_bound p (pw p J) D I C d m s q r g t w a y hp scale degree order h
  refine le_congr (.eqRefl _) ?_ (Division.le_quo_of_mul_le pos bound)
  refine (Division.div_mod_add_mul pos).andE₁.eqTrans ?_
  unfold shiftPrice
  ipra_ring

#print axioms scaled_bound
#print axioms rounded_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder
