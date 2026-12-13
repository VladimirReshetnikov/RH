import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalParityCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalResidual

/-! Keep the full parity denominator and the exact cleared loss. This gives
a sharper sufficient local valuation at the small nonsplit primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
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

def parityResidual (A r m F h a c f b t p D : PTm n) (v R : ZT n) :=
  zle (ZT.ofNat h*(ZT.ofNat (A*r*(two*F*a))*
    (ZT.ofNat (p*p*m*c)-ZT.ofNat (two*D*f*(t*t)*b))-ZT.ofNat (p*D)*R))
    (ZT.ofNat (p*D*F*A)*v)

theorem principal_of_parity (A r m X Z L Y F h a c f b t p D : PTm n) (v R : ZT n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one D)
    (gain : Γ ⊢[PRAAx] le (D*X) (two*p*F*c*a))
    (loss : Γ ⊢[PRAAx] p*Y ≐ num 4*F*f*a*(L*L)*b)
    (logs : Γ ⊢[PRAAx] le (t*Z) L)
    (cost : Γ ⊢[PRAAx] parityResidual A r m F h a c f b t p D v R) :
    Γ ⊢[PRAAx] principalBound A r m X (Z*Z) Y F h v R := by
  have credit : Γ ⊢[PRAAx] le (num 4*F*f*a*((t*Z)*(t*Z))*b) (p*Y) :=
    le_congr (.eqRefl _) loss.eqSymm
      (mul_le_mul_right _ (mul_le_mul_left _ (Common.mul_le_mul logs logs)))
  unfold principalBound
  unfold parityResidual at cost
  apply zle_scale_cancel (Common.one_le_mul _ _ hp hd)
  ipra_zle 𝔞 (Z*Z)*zsl cost + 𝔞 (h*A*r*m*p*(Z*Z))*sl gain + 𝔞 (h*A*r*D)*sl credit

theorem parity_residual_at {Δ : List (Fm PTm 1)} (z : SourceData) (R : ZB)
    (A h r c t p Q : PTm 1)
    (hp : Δ ⊢[PRAAx] le two p) (hq : Δ ⊢[PRAAx] le two z.modulus)
    (read : Δ ⊢[PRAAx] z.conductor ≐ c*z.modulus)
    (logs : Δ ⊢[PRAAx] le (t*z.baseLogDen) z.baseLogNum)
    (chosen : Δ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (cost : Δ ⊢[PRAAx] parityResidual A r z.lifts (fact z.far) h (z.near*z.base) c
      z.placeCount (liftMultiplier z.lifts p) t p (monus p one*(p+one))
      (value p Q) (R.val p (var 0))) :
    Δ ⊢[PRAAx] principalAt z R A h r p Q (var 0) := by
  have pos := le_trans Common.one_le_two hp
  have hd := Common.one_le_mul _ _ (Common.one_le_monus_of_lt one p hp)
    (le_trans pos (le_add_right p one))
  have gain := principal_parity_at z p (var 0) c hp
  have loss := small_loss z p (var 0) pos
  simp only [at_variable] at gain loss
  simp only [principalAt,at_variable]
  exact principal_of_parity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    pos hd (gain hq read) (loss chosen) logs cost

#print axioms principal_of_parity
#print axioms parity_residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
