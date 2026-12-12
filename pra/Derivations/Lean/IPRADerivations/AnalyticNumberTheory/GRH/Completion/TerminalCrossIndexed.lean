import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSource

/-! Use the archimedean and finite tests on one determinant, with
independent index powers for the two local factors. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data

open_ipra
open TerminalIndexedSource (Programs)

variable {Γ : List (Fm PTm 1)} (a : Data) (r : PTm 1) (b : ZT 1) (p : Price) (z : Programs)

def indexedPrices :=
  (a.model.norm.ceiling r b).guards ⋏ a.tests ⋏
    a.remainders r b p.precision p.selectedNum p.selectedDen p.auxiliaryNum p.auxiliaryDen p.power ⋏
    a.indexedChecks r z

theorem at_indexed (hr : Γ ⊢[PRAAx] le one r) (e : Γ ⊢[PRAAx] a.indexedPrices r b p z) :
    let w := a.model.norm.ceiling r b
    Γ ⊢[PRAAx] w.guards ⋏ w.nonzero ⋏ w.determinant ⋏ w.places := by
  unfold indexedPrices at e
  ipra_rcases e as ⟨guards,tests,rem,primes⟩
  have h := a.at_remainders r b p.precision p.selectedNum p.selectedDen
    p.auxiliaryNum p.auxiliaryDen p.power hr guards tests rem
  have place := a.places_of_indexed r b z guards rem.andE₂.andE₁ h.andE₁ primes
  exact .andI guards (.andI h.andE₁ (.andI h.andE₂ place))

#print axioms at_indexed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data
