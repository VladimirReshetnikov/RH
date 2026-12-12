import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalResidueAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSelectedRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossIndexed

/-! Use the common residue character calculation and independent
local index powers at the selected rank. The polynomial pair and
the signed target are shared by all the local alternatives. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalResidueComparison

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
  residues : TerminalResidueAction.Data
  pair : TerminalCrossPair.Data
  price : TerminalCrossPair.Price
  programs : TerminalIndexedSource.Programs
  logScale : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t : PTm 1) (a : Data)

def checks :=
  let B := base S cutoffCoordinate t
  let cols := (a.residues.full.scaled B).action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  le one a.logScale ⋏ a.residues.checks B ⋏ a.pair.indexedPrices r b a.price a.programs

theorem scalar
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] le one a.logScale ⋏ scalarAtCutoff11 S t a.logScale := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨hm,levels,columns⟩
  let B := base S cutoffCoordinate t
  let full := a.residues.full.scaled B
  have test := a.residues.full.of_levels B a.residues.levels (Full.six S _ t sources large)
    (a.residues.level_tests B levels)
  have act := full.action_tests B test
  have rank := selected_range S t a.logScale full.action sources large hm act
  have prices := a.pair.at_indexed _ _ a.price a.programs rank.andE₁ columns
  have orbit := TerminalProjectorComparison.orbit_of_places S t a.logScale full.action.stack
    a.pair.model.norm sources large (.andI hm (.andI (stack_checks S t _ _ act) prices))
  exact TerminalOrbitComparison.scalar S t _ _ _ _ _ _ sources large orbit

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalResidueComparison
