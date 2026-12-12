import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalFullAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSelectedRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoefficients

/-! A sufficient scalar comparison entirely on the original
action, the polynomial tables and coefficient bounds. The
finite places may all use the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalActionComparison (Full selected_range stack_checks)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)
open ScalarElevenCofinal (scalarAtCutoff11)

structure Data where
  full : Full
  pair : TerminalCrossPair.Data
  price : TerminalCrossPair.Price
  logScale : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t : PTm 1) (a : Data)

def checks :=
  let cols := a.full.action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  le one a.logScale ⋏ a.full.tests (base S cutoffCoordinate t) ⋏ a.pair.coefficients r b a.price

theorem scalar
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] le one a.logScale ⋏ scalarAtCutoff11 S t a.logScale := by
  unfold checks at h
  ipra_rcases h as ⟨hm,full,coeffs⟩
  have act := a.full.action_tests _ full
  have rank := selected_range S t a.logScale a.full.action sources large hm act
  have prices := a.pair.at_coefficients _ _ a.price rank.andE₁ coeffs
  have orbit := TerminalProjectorComparison.orbit_of_places S t a.logScale a.full.action.stack
    a.pair.model.norm sources large (.andI hm (.andI (stack_checks S t _ _ act) prices))
  exact TerminalOrbitComparison.scalar S t _ _ _ _ _ _ sources large orbit

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientComparison
