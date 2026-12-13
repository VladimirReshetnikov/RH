import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalPlaces

/-! At denominator p−1, the principal row costs at most two factorials
per lift and raw slot. Each place in the loss refunds at least the same
amount times the squared logarithm reserve and the lift multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PolynomialBisection (zle_scale_cancel)
open RationalPrimeValuation (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem loss_credit (p F f a L Z b Y t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (loss : Γ ⊢[PRAAx] p*Y ≐ num 4*F*f*a*(L*L)*b)
    (logs : Γ ⊢[PRAAx] le (t*Z) L) :
    Γ ⊢[PRAAx] le (two*F*a*(f*(t*t)*b)*(Z*Z)) (monus p one*Y) := by
  have pos := le_trans Common.one_le_two hp
  have split := eq_add_of_le pos
  have u : Γ ⊢[PRAAx] le p (two*monus p one) := by
    ipra_le sl hp with -2*natEq split
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 (two*p*F*f*a*b)*sl (Common.mul_le_mul logs logs) +
    𝔞 (two*F*f*a*b*(L*L))*sl u with 𝔞 (monus p one)*natEq loss

theorem principal_of_paid (A r m X H Y F h : PTm n) (v R : ZT n)
    (paid : Γ ⊢[PRAAx] le (m*X*H) Y)
    (integral : Γ ⊢[PRAAx] zle (-(ZT.ofNat h*R)) (ZT.ofNat (F*A)*v)) :
    Γ ⊢[PRAAx] principalBound A r m X H Y F h v R := by
  unfold principalBound
  ipra_zle 𝔞 H*zsl integral + 𝔞 (h*A*r)*sl paid

def residualBound (A r m F h a c f b t s : PTm n) (v R : ZT n) :=
  zle (ZT.ofNat h*(ZT.ofNat (A*r*(two*F*a))*
    (ZT.ofNat (m*c)-ZT.ofNat (f*(t*t)*b))-ZT.ofNat s*R)) (ZT.ofNat (s*F*A)*v)

theorem principal_of_residual (A r m X H Y F h a c f b t s : PTm n) (v R : ZT n)
    (hs : Γ ⊢[PRAAx] le one s)
    (gain : Γ ⊢[PRAAx] le (s*X) (two*F*c*a))
    (credit : Γ ⊢[PRAAx] le (two*F*a*(f*(t*t)*b)*H) (s*Y))
    (cost : Γ ⊢[PRAAx] residualBound A r m F h a c f b t s v R) :
    Γ ⊢[PRAAx] principalBound A r m X H Y F h v R := by
  unfold principalBound
  unfold residualBound at cost
  apply zle_scale_cancel hs
  ipra_zle 𝔞 H*zsl cost + 𝔞 (h*A*r*m*H)*sl gain + 𝔞 (h*A*r)*sl credit

theorem residual_of_integral (A r m F h a c f b t s : PTm n) (v R : ZT n)
    (budget : Γ ⊢[PRAAx] le (m*c) (f*(t*t)*b))
    (integral : Γ ⊢[PRAAx] zle (-(ZT.ofNat h*R)) (ZT.ofNat (F*A)*v)) :
    Γ ⊢[PRAAx] residualBound A r m F h a c f b t s v R := by
  unfold residualBound
  ipra_zle 𝔞 s*zsl integral + 𝔞 (h*A*r*(two*F*a))*sl budget

#print axioms loss_credit
#print axioms principal_of_paid
#print axioms principal_of_residual
#print axioms residual_of_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
