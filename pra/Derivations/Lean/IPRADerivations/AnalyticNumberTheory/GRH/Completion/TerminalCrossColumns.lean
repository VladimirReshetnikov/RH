import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedSource

/-! Joint price for the same pair of polynomial tables. The
archimedean remainder estimates give nonvanishing and the bound
on the number of selected columns needed at every finite prime. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data

open_ipra
open TerminalWeightedSource (Programs)

variable {Γ : List (Fm PTm 1)} (a : Data) (r : PTm 1) (b : ZT 1) (p : Price) (z : Programs)

def columnPrices :=
  (a.model.norm.ceiling r b).guards ⋏ a.tests ⋏
    a.remainders r b p.precision p.selectedNum p.selectedDen p.auxiliaryNum p.auxiliaryDen p.power ⋏
    a.columnChecks r z

theorem at_columns (hr : Γ ⊢[PRAAx] le one r) (e : Γ ⊢[PRAAx] a.columnPrices r b p z) :
    let w := a.model.norm.ceiling r b
    Γ ⊢[PRAAx] w.guards ⋏ w.nonzero ⋏ w.determinant ⋏ w.places := by
  unfold columnPrices at e
  ipra_rcases e as ⟨guards,tests,rem,primes⟩
  have h := a.at_remainders r b p.precision p.selectedNum p.selectedDen
    p.auxiliaryNum p.auxiliaryDen p.power hr guards tests rem
  have place := a.places_of_columns r b z guards rem.andE₂.andE₁ h.andE₁ primes
  exact .andI guards (.andI h.andE₁ (.andI h.andE₂ place))

#print axioms at_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data
