import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalColumnComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedFixed

/-! The local witnesses and the common polynomial are computed
from the determinant data. The only additional finite-prime tests
are valuation inequalities on its coefficients and integrality
of the field polynomial at active primes. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalValuationComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalActionComparison (Full)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)

structure Data where
  full : Full
  levels : Full.Levels
  pair : TerminalCrossPair.Data
  price : TerminalCrossPair.Price
  logScale : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t : PTm 1) (a : Data)

def rank :=
  let B := base S cutoffCoordinate t
  selected S t a.logScale (a.full.scaled B).action.stack.columns

def columns : TerminalColumnComparison.Data :=
  ⟨a.full, a.levels, a.pair, a.price, (a.pair.singlePrograms (rank S t a)).columns, a.logScale⟩

def checks :=
  let B := base S cutoffCoordinate t
  let cols := (a.full.scaled B).action.stack.columns
  let r := rank S t a
  let b := target S t a.logScale cols zero zero zero
  let p := a.price
  le one a.logScale ⋏ a.full.levelTests B a.levels ⋏
    (a.pair.model.norm.ceiling r b).guards ⋏ a.pair.tests ⋏
    a.pair.remainders r b p.precision p.selectedNum p.selectedDen p.auxiliaryNum p.auxiliaryDen p.power ⋏
    a.pair.valuationChecks r

theorem at_columns (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] TerminalColumnComparison.checks S t (columns S t a) := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨hm,levels,guards,tests,estimates,localTests⟩
  have primes := a.pair.columns_of_valuations (rank S t a) guards.andE₁ localTests
  exact .andI hm (.andI levels (.andI guards (.andI tests (.andI estimates primes))))

#print axioms at_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalValuationComparison
