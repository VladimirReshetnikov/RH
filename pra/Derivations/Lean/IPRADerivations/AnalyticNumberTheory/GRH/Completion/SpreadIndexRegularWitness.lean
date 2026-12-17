import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitBasis

/-! # The regular span and the determinant use the same selected columns

Set the trace width before running the greedy selection. Its output
then fixes the support matrix and both address tables. Neither the
prime program nor the measured matrix of the new witness is supplied
as an independent parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open SpreadColumnBasis (sumMetric sourceBase)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (ThetaCosts)
open TerminalRateSelected (limit)

structure RegularWitness where
  projection : RegularProjection
  M : PTm 1
  src : OrbitSource
  frame : OrbitFrame
  lift : LocalLift 2
  prices : ThetaCosts 2
  inverseWeight : PTm 2

namespace RegularWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def orbit : OrbitWitness :=
  let a := w.projection
  ⟨w.M, a.maps, { w.src with tests := a.tests w.lift },
    { w.frame with trace := { w.frame.trace with columns := a.columns } }⟩

def selected := w.orbit.withBasis S t D
def assembled := (w.selected S t D).withTheta S t D w.prices

def sourceTests :=
  let a := w.projection
  let e := a.span
  let u := w.src
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let z := interior S cutoffCoordinate t D
  let f := o.placeCount
  le one w.M ⋏ le one w.frame.power ⋏ le one a.width ⋏
    w.orbit.sourceShape S t D ⋏
    matEq (sumMetric u.shape u.rows u.cell (pw (succ z) f * u.classes))
      (metricGram e.metric a.Z e.target a.width) a.width a.width ⋏
    w.lift.tests e (sourceIndex o) u.shape u.rows u.cell u.Y u.X u.size f
      (sourceBase u.size f u.height) z u.classes (natCode e.N) a.Z a.width

def determinantTests :=
  let a := w.selected S t D
  a.traceData S t D ⋏ w.orbit.localBasis S t D w.prices w.inverseWeight ⋏ a.rateGeometry S t D

theorem orbit_data
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (moments : Γ ⊢[PRAAx] w.projection.moments S t)
    (diag : Γ ⊢[PRAAx] w.projection.diagonal S t)
    (src : Γ ⊢[PRAAx] w.sourceTests S t D) :
    Γ ⊢[PRAAx] w.orbit.orbitData S t D := by
  dsimp only [sourceTests] at src
  ipra_rcases src as ⟨hM,power,width,shape,form,lift⟩
  ipra_rcases w.projection.span.laws hq hp as ⟨hn,gs,gp,_⟩
  refine .andI (.andI hM (.andI power (.andI gs (.andI gp (.andI hn width))))) ?_
  exact .andI shape (.andI form (.andI (w.projection.estimates S t hq hp moments diag)
    (w.projection.every_prime S t w.lift hq hp moments lift)))

theorem checked
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (moments : Γ ⊢[PRAAx] w.projection.moments S t)
    (diag : Γ ⊢[PRAAx] w.projection.diagonal S t)
    (src : Γ ⊢[PRAAx] w.sourceTests S t D)
    (det : Γ ⊢[PRAAx] w.determinantTests S t D) :
    Γ ⊢[PRAAx] (w.assembled S t D).checks S t D :=
  w.orbit.basis_checked S t D w.prices w.inverseWeight left sources large div bounds
    (.andI (w.orbit_data S t D hq hp moments diag src) det)

#print axioms orbit_data
#print axioms checked

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
