import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLoss
import IPRADerivations.Core.OrderTactics

/-! Pay a local loss by the reciprocal of its chosen quotient.
The cancellation works on the original integer coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeLossCharge

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Common (pos_of_one_le)
open TerminalOriginalPrimeLoss (liftMultiplier numerator ordinary_at smallNonsplit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitCharge (f a L V : PTm n) := num 8*f*a*(L*L)*V

/-- The actual small nonsplit row is paid by one harmonic term at
(c) as soon as the logarithm and the lift multiplier are bounded. -/
theorem ordinary_charge (d p N P m f a b L F W V c : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le p N)
    (hc : Γ ⊢[PRAAx] le one c) (inside : Γ ⊢[PRAAx] le c N)
    (chosen : Γ ⊢[PRAAx] smallNonsplit d p N ≐ one)
    (logBound : Γ ⊢[PRAAx] le W V)
    (route : Γ ⊢[PRAAx] le (liftMultiplier m p*c) (two*p)) :
    Γ ⊢[PRAAx] le (numerator d p N P m f a b L F*W) (unitCharge f a L V*quo (fact N) c) := by
  let H := fact N
  let K := num 4*H*f*a*(L*L)
  let T := unitCharge f a L V
  let loss := numerator d p N P m f a b L F
  have exactP := ordinary_at d p N P m f a b L F hp hN chosen
  have cpos := pos_of_one_le hc
  have divides := Primes.dvd_fact (le_congr cpos (.eqRefl _) inside)
  have exactC : Γ ⊢[PRAAx] c*quo H c ≐ H :=
    (congrMul cpos (congrAp2 quoF (.eqRefl H) cpos)).eqTrans (eq_of_dvd divides).eqSymm
  have scale := LeanProofs.IPRA.Common.mul_le_mul (mul_le_mul_left K route) logBound
  have readLeft : Γ ⊢[PRAAx] (K*(liftMultiplier m p*c))*W ≐ p*(c*(loss*W)) := by
    ipra_lc [K,H,loss] -𝔞 (c*W)*natEq exactP
  have readRight : Γ ⊢[PRAAx] (K*(two*p))*V ≐ p*(c*(T*quo H c)) := by
    ipra_lc [K,H,T,unitCharge] -𝔞 (p*unitCharge f a L V)*natEq exactC
  exact mul_le_cancel_at cpos (mul_le_cancel_at (pos_of_one_le hp) (le_congr readLeft readRight scale))

#print axioms ordinary_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeLossCharge
