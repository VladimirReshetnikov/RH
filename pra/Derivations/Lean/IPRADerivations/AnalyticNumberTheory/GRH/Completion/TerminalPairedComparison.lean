import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalFullAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSelectedRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPair

/-! Use the full translate system and two rectangular polynomial
tables for the ordinary comparison. Compute the selected rank
and use the largest selected price after charging the auxiliary
columns. The row inspections use the actual computed price. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPairedComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalActionComparison (Full selected_range)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)

structure Data where
  full : Full
  pair : TerminalCrossPair.Data
  lattice : PTm 1
  logScale : PTm 1
  precision : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t : PTm 1) (a : Data)

def checks :=
  let cols := a.full.action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  let z := a.pair.model.norm.ceiling r b
  le one a.logScale ⋏ a.full.tests (base S cutoffCoordinate t) ⋏
    z.guards ⋏ a.pair.tests ⋏ a.pair.rows r b a.precision ⋏ z.latticeTests a.lattice

theorem comparison
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] TerminalProjectorComparison.checks S t a.logScale
      a.full.action.stack a.pair.model.norm a.lattice := by
  unfold checks at h
  ipra_rcases h as ⟨hm,full,guards,poly,rows,localTests⟩
  have act := a.full.action_tests _ full
  have rank := selected_range S t a.logScale a.full.action sources large hm act
  have cap := a.pair.at_price _ _ a.precision rank.andE₁ guards poly rows
  exact TerminalActionComparison.comparison S t _ _ _ _
    (.andI hm (.andI act (.andI guards (.andI cap.andE₁ (.andI cap.andE₂ localTests)))))

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPairedComparison
