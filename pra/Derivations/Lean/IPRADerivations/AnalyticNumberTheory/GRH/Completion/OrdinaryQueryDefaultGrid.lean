import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridTable

/-! # Ordinary grid data with a single free natural parameter

The query fixes both primes, the block dimension and the place count.
Generating the span from the grid then fixes the row and column counts.
The seed step increments the input bound and the frame power, so starting
with power zero gives power one. All other unused input terms are zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalGainArchCofinal (level)
open TerminalRateAccount (schedule remainderAt)

private def emptyGrid : GaussianWitness := by
  repeat' first
    | exact zero
    | exact ZT.ofNat zero
    | exact fun _ : Bool => zero
    | exact false
    | constructor

def forGrid (M : PTm 1) : GaussianWitness :=
  { emptyGrid with data := { emptyGrid.data with M := M } }

def gridSpan (r : Request) := querySpan r emptyGrid.data.projection.span
def gridColumns (r : Request) := (emptyGrid.cosetSource r).s

theorem grid_dimensions (u : GaussianWitness) (r : Request) (P : PTm 2) (z : PTm 1) :
    let e := gridSpan r
    let s := gridColumns r
    let w := u.denominatorProjection r (u.gridTable r P z) (u.gridDivisor r)
    let a := w.projection.span
    a.N = e.N ∧ a.rows = two * e.N ∧ a.cols = (s*two)*e.N ∧ w.projection.width = s*two ∧
      w.M = succ u.data.M ∧ w.frame.power = succ u.data.frame.power :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (M : PTm 1) (r : Request) (P : PTm 2) (z : PTm 1)

def gridSchedule :=
  let u := forGrid M
  let w := (u.denominatorProjection r (u.gridTable r P z) (u.gridDivisor r)).orbit
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let x := cutoffCoordinate
  schedule S x t (succ M) (level S x t D) D (w.selectedRank S t D) (w.directChart S t D)

theorem grid_remainder :
    let u := forGrid M
    let c := gridSchedule M r P z
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    u.denominatorRemainder r (u.gridTable r P z) (u.gridDivisor r) =
      remainderAt S t (succ M) (fieldDiscriminant S) c.mesh c.horizon :=
  rfl

#print axioms forGrid
#print axioms grid_dimensions
#print axioms grid_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
