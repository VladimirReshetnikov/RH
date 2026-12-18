import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLive

/-! # The regular span and the determinant use the same selected columns

Set the trace width before running the greedy selection. Its output
then fixes the support matrix and both address tables. The resulting
coefficient lists determine the two multiplier indices and the mesh
needed by the estimates and the reference frame. Add the supplied
reserve for any further precision tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankRowBound (rank_le_rows)
open RationalIndependentColumns (rank_dimensions)
open TerminalLatticeSample (fieldInput fixed gammaIndex volumeIndex live_of_nonzero grid advanceGrid
  estimates independentAt comparisonAt dimensions)
open TerminalQuotientKernel (zeroAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator exact_scale)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadColumnBasis (sourceBase)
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

/-- Read the multiplier indices and both precision requirements after
extending the coefficient list by the selected basis. The input
`frame.u` reserves precision for additional tests such as conjugation.
The three computed fields do not enter the basis selection. -/
def prepared : OrbitWitness :=
  let a := w.orbit.withBasis S t D
  let e := a.frame
  let r := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  { w.orbit with frame := { w.orbit.frame with
      j := gammaIndex e.trace e.cut
      l := volumeIndex e.trace e.cut
      u := w.frame.u + grid e.trace e.cut r rate e.margin +
        advanceGrid e.trace e.cut e.margin.filling e.J e.V } }

def selected := (w.prepared S t D).withBasis S t D
def assembled := (w.selected S t D).withTheta S t D w.prices

theorem selected_reserve :
    Γ ⊢[PRAAx] le w.frame.u (w.selected S t D).frame.u :=
  le_trans (le_add_right _ _) (le_add_right _ _)

def sourceTests :=
  let a := w.projection
  let e := a.span
  let u := w.src
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let z := interior S cutoffCoordinate t D
  let f := o.placeCount
  le one w.M ⋏ le one w.frame.power ⋏ le one a.width ⋏
    w.orbit.sourceShape S t D ⋏
    w.lift.tests e (sourceIndex o) u.shape u.rows u.cell u.Y u.X u.size f
      (sourceBase u.size f u.height) z u.classes (natCode e.N) a.Z a.width

/-- The orbit supplies the column count. Full rank of the reference
table supplies nonempty rows and classes. -/
def traceTests :=
  let a := w.selected S t D
  let e := a.frame
  let r := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  let f := fixed e.trace e.cut r
  fieldInput e.trace e.cut r ⋏
    (monus e.trace.columns r ≐ zero ⋎ neg (zeroAt f.G e.trace.degree)) ⋏
    neg (zeroAt f.Z e.trace.degree) ⋏ estimates e.trace e.cut r rate e.margin e.u ⋏
    lt e.i e.trace.degree ⋏ independentAt e.trace e.cut r e.u e.i ⋏
    comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i

def determinantTests :=
  let a := w.selected S t D
  w.traceTests S t D ⋏ w.orbit.localBasis S t D w.prices w.inverseWeight ⋏ a.rateGeometry S t D

theorem orbit_data
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (moments : Γ ⊢[PRAAx] w.projection.moments S t)
    (diag : Γ ⊢[PRAAx] w.projection.diagonal S t)
    (src : Γ ⊢[PRAAx] w.sourceTests S t D) :
    Γ ⊢[PRAAx] w.orbit.orbitData S t D := by
  dsimp only [sourceTests] at src
  ipra_rcases src as ⟨hM,power,width,shape,lift⟩
  ipra_rcases w.projection.span.laws hq hp as ⟨hn,gs,gp,_⟩
  refine .andI (.andI hM (.andI power (.andI gs (.andI gp (.andI hn width))))) ?_
  exact .andI shape (.andI (w.projection.estimates S t hq hp moments diag)
    (w.projection.every_prime S t w.lift hq hp moments lift))

theorem trace_of_tests
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (h : Γ ⊢[PRAAx] w.traceTests S t D) :
    Γ ⊢[PRAAx] (w.selected S t D).traceData S t D := by
  let a := w.selected S t D
  let e := a.frame
  let p := w.projection
  let r := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  dsimp only [traceTests] at h
  ipra_rcases h as ⟨field,gamma,volume,est,hi,full,comparison⟩
  have live := live_of_nonzero e.trace e.cut r gamma volume
  have ranks := w.orbit.rank_bounds S t D left sources large div bounds orbit
  have cols : Γ ⊢[PRAAx] le one e.trace.columns := le_trans ranks.andE₁ ranks.andE₂
  have rows : Γ ⊢[PRAAx] le one (e.trace.rows*e.trace.classes) :=
    le_trans cols (le_congr full (.eqRefl _) (rank_le_rows _ _ _))
  ipra_rcases p.span.laws hq hp as ⟨_,gs,gp,_⟩
  have fit := (rank_dimensions p.maps.projector p.span.target gs gp).andE₁
  have scale := (exact_scale S cutoffCoordinate t w.M sources.andE₁ sources.andE₂
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)) orbit.andE₁.andE₁).andE₁
  have shape : Γ ⊢[PRAAx] dimensions e.trace r rate :=
    .andI (OrderTactics.one_le_of_mul_left rows) (.andI (OrderTactics.one_le_of_mul_right rows)
      (.andI (le_trans cols fit) (.andI ranks.andE₂
        (TerminalRateBudget.positive _ _ _ scale))))
  have fine : Γ ⊢[PRAAx] le (grid e.trace e.cut r rate e.margin) e.u :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  exact .andI field (.andI live (.andI shape (.andI fine (.andI est
    (.andI hi (.andI (le_add_left _ _) (.andI full comparison)))))))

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
    Γ ⊢[PRAAx] (w.assembled S t D).checks S t D := by
  have orbit := w.orbit_data S t D hq hp moments diag src
  have frame := w.trace_of_tests S t D left sources large div bounds hq hp orbit det.andE₁
  exact (w.prepared S t D).basis_checked S t D w.prices w.inverseWeight left sources large div bounds
    (.andI orbit (.andI frame det.andE₂))

#print axioms selected_reserve
#print axioms trace_of_tests
#print axioms orbit_data
#print axioms checked

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
