import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStrict

/-! Test both kinds of places on coefficients of the same polynomial
pair. At infinity use strict bounds for reduced powers of the column
entries. At finite primes test integrality in the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair

open_ipra

structure Price where
  precision : PTm 1
  selectedNum : PTm 1
  selectedDen : PTm 1
  auxiliaryNum : PTm 1
  auxiliaryDen : PTm 1
  power : PTm 1

namespace Data

variable {Γ : List (Fm PTm 1)} (a : Data) (r : PTm 1) (b : ZT 1) (p : Price)

def coefficients :=
  (a.model.norm.ceiling r b).guards ⋏ a.tests ⋏
    a.remainders r b p.precision p.selectedNum p.selectedDen p.auxiliaryNum p.auxiliaryDen p.power ⋏
    a.model.basisChecks r b

theorem at_coefficients (hr : Γ ⊢[PRAAx] le one r) (e : Γ ⊢[PRAAx] a.coefficients r b p) :
    let z := a.model.norm.ceiling r b
    Γ ⊢[PRAAx] z.guards ⋏ z.nonzero ⋏ z.determinant ⋏ z.places := by
  unfold coefficients at e
  ipra_rcases e as ⟨guards,tests,rem,primes⟩
  have h := a.at_remainders r b p.precision p.selectedNum p.selectedDen
    p.auxiliaryNum p.auxiliaryDen p.power hr guards tests rem
  exact .andI guards (.andI h.andE₁ (.andI h.andE₂ (a.model.places_on_basis r b guards h.andE₁ primes)))

#print axioms at_coefficients

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair
