import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmGap

/-! A ceiling at a signed numerator a has logarithm at most
(a+1)/D. The ceiling at a+2 is therefore strictly larger, even
after normalizing the two rational bounds for the Gram estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMargin

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGeneratorMargin (strict)
open TerminalGramProducer (ratio)
open TerminalRateCeiling (top bottom paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raised (a : ZT n) := a+ZT.ofNat two
def cap (D : PTm n) (a : ZT n) := ratio (top D a) (bottom D a)

theorem gap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (top D a*bottom D (raised a)) (top D (raised a)*bottom D a) :=
  RationalLogarithmRate.gap D a hD

theorem strict_cap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] strict (cap D a) (cap D (raised a)) :=
  RationalValueBounds.strict_fractions (paid D a hD).andE₁.andE₂ (paid D (raised a) hD).andE₁.andE₂
    (gap D a hD)

#print axioms gap
#print axioms strict_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMargin
