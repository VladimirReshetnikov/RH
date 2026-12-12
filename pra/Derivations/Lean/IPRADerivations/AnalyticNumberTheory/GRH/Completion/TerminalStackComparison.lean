import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalLattice

/-! Common inputs to the finite rank and height comparisons. The two
sides use the rank computed by pivot search on the selected translates.
The prime tests and determinant ceiling refer to the same norm matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStackComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGramEntries (Coordinates)
open SpreadGramOrbit (moment)
open SpreadGreedyGram (numerator)
open SpreadGreedyStack (datum rankBody score)
open SpreadRamifiedOrbit (count)
open TerminalOrbitCeiling (Data target)
open TerminalOrbitComparison (Columns)

structure Stack where
  projection : Coordinates
  entry : PTm 3
  reference : PTm 2
  perm : PTm 2
  inverse : PTm 2
  lastGroup : PTm 1
  dimension : PTm 1
  blocks : PTm 1
  interior : PTm 1
  factors : PTm 1
  scale : PTm 1
  ambient : PTm 1
  parameter : PTm 1

def Stack.columns (a : Stack) : Columns :=
  let d := count a.blocks (succ a.interior) a.factors
  let s := count a.blocks a.interior a.factors
  let y := datum a.lastGroup d a.dimension s a.parameter
  ⟨score a.entry,rankBody a.entry,numerator a.projection (rankBody a.entry),
    a.dimension,a.blocks,a.interior,a.factors,a.scale,moment a.reference d y,y⟩

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M : PTm 1) (a : Stack) (z : Data)

def checks (W H gp gm : PTm 1) :=
  le one M ⋏
    SpreadStackOrbit.checks S cutoffCoordinate t M a.projection a.entry a.reference
      a.perm a.inverse a.lastGroup a.dimension a.blocks a.interior a.factors a.scale a.ambient a.parameter ⋏
    z.guards ⋏ z.full ⋏ z.determinant ⋏ z.latticeTests W ⋏
    z.price (target S t M a.columns H gp gm)

theorem orbit (W H gp gm : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t M a z W H gp gm) :
    Γ ⊢[PRAAx] TerminalOrbitComparison.checks S t M a.columns z.height H gp gm := by
  unfold checks at h
  ipra_rcases h as ⟨hM,stack,guards,full,cap,localTests,price⟩
  have obs := SpreadStackOrbit.orbit S cutoffCoordinate t M a.projection a.entry a.reference
    a.perm a.inverse a.lastGroup a.dimension a.blocks a.interior a.factors a.scale a.ambient a.parameter
    sources.andE₁ sources.andE₂ large stack
  exact z.checks S t M a.columns H gp gm hM obs guards full cap
    (z.places_of_lattices W full localTests) price

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStackComparison
