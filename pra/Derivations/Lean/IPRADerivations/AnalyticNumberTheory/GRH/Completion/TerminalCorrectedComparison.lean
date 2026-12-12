import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLevelAction

/-! The ordinary comparison with one corrected rational norm. The
degree of its field is independent of the rank of the selected
columns. The rank controls both the price and the local gains. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalActionComparison (Full stack_checks)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)
open ScalarElevenCofinal (scalarAtCutoff11)

structure Data where
  full : Full
  levels : Full.Levels
  norm : TerminalCorrectedHeight.Data
  price : TerminalCorrectedHeight.Price
  logScale : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t : PTm 1) (a : Data)

def checks :=
  let B := base S cutoffCoordinate t
  let cols := (a.full.scaled B).action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  le one a.logScale ⋏ a.full.levelTests B a.levels ⋏ a.norm.checks r b a.price

theorem scalar
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] le one a.logScale ⋏ scalarAtCutoff11 S t a.logScale := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨hm,levels,tests⟩
  let B := base S cutoffCoordinate t
  let full := a.full.scaled B
  let cols := full.action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  have test := a.full.of_levels B a.levels (Full.six S _ t sources large) levels
  have act := full.action_tests B test
  let z := full.action.stack
  have orbit := SpreadProjectorOrbit.orbit S cutoffCoordinate t a.logScale z.coordinates z.entry
    z.reference z.perm z.inverse z.lastGroup z.dimension z.blocks z.interior z.factors
    z.scale z.parameter sources.andE₁ sources.andE₂ large (stack_checks S t _ _ act)
  have price := a.norm.estimates r b a.price tests
  exact TerminalOrbitComparison.scalar S t a.logScale cols (a.norm.height r) zero zero zero
    sources large (.andI hm (.andI orbit price))

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedComparison
