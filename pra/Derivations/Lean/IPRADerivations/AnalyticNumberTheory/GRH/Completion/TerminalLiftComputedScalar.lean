import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalPolarSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPlaceCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftProgramQuote
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScalarQuote
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitLabelPermutation
import IPRADerivations.Foundations.PermutationComposition

/-! # The lift program with a computed scalar and conjugate

A direction input gives a rational phase of unit norm. The period
determines the radius. After the change from diagram order to
residue order, a single residue index determines both directions
of the permutation. The sample estimate is still an input. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (forward backward)
open LeanProofs.IPRA.Foundations.PermutationTables (compose sitePermutation site_permutation_compose)
open LeanProofs.IPRA.PairedSum (sndB)
open FinalLevelPlaceCount (fullCount)
open GaussianCoefficientNameBounds (unit)
open GaussianGridMatrix (boundedWeights)
open GaussianMatrixEnergy (squaredGain)
open GaussianRationalPolarSample (numerator denominator exact_radius)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open QuadraticExponentialBudget (cap)
open ReducedResidues (label unitAction label_permutation)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftDiagramReader (controls)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalLiftPayload.Family (observationInput extraData)
open TerminalLiftTuple (edge)
open TerminalLiftVacuumRoom (cost)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateJetPrice (diagramClocks)

variable {Γ : List (Fm PTm 1)}

def conjugateData (s : Inputs) (x t j r v A H : PTm 1) :=
  let n := fullCount s.leftModulus x
  let q := conductor s.leftModulus x
  let a := label q r
  placeData s x t j v (compose (unitAction q a) A n)
    (compose H (unitAction q (PowerResidue.inv a q)) n)

def liftControls (s : Inputs) (x t D j k r c A H extra p xπ z : PTm 1) :=
  let (a,b) := liftRadius s x t D k
  let v := conjugateData s x t j r (numerator a c (unit k)) A H
  controls k v (denominator b c (unit k)) extra p xπ z

theorem sampled_program (F : Program) (s : Inputs) (x t B D M L j J k r c A H C : PTm 1)
    (G choose : PTm 2) (extra p xπ z path t₀ a₀ l q h V w : PTm 1)
    (dim : F.dim = widthProgram) (act : F.jet = jetProgram G (sndB forward) choose)
    (hJ : Γ ⊢[PRAAx] le one J)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (hr : Γ ⊢[PRAAx] lt r (fullCount s.leftModulus x))
    (order : Γ ⊢[PRAAx] sitePermutation A H (fullCount s.leftModulus x))
    (hc : Γ ⊢[PRAAx] le C x) :
    let N := (edgeGrid s x t j k extra xπ).size (edgeCoordinates s x t j)
    let a := adjusted s x t B D M L
    let R := a.E*a.F
    let u := packed x J R a.y (extraData l q h V w)
    let o := observationInput t₀ a₀ x J R a.y l q h V w
    (Γ ⊢[PRAAx] boundedWeights G N z (pw (num 3) (cost s x t j C)+one)) →
    (Γ ⊢[PRAAx] inst2 choose (edge F.radix o path j) o ≐ liftControls s x t D j k r c A H extra p xπ z) →
    (Γ ⊢[PRAAx] squaredGain (F.matrix F.jet o path j) (F.width o (succ j)) (F.width o j)
      (ratio (quoteNum rates j J u) (quoteDen rates j J u))) := by
  intro N a R u o samples read
  let y := liftRadius s x t D k
  let v := numerator y.1 c (unit k)
  let b := denominator y.2 c (unit k)
  have rad := radius_price s x t D M L k srcF srcG six large mesh later clocks
  have polar := exact_radius y.1 y.2 c (unit k) rad.andE₂.andE₁
  have perm := site_permutation_compose (label_permutation hr) order
  have tests := place_tests s x t B D M L j k (y.1*y.1) (y.2*y.2) C G v b extra xπ z _ _
    srcF large hj polar.andE₁ perm (Order.le_of_eq polar.andE₂) hc rad.andE₂.andE₂ samples
  have room := jet_mesh_room s x t B zero one M srcF srcG six large hB mesh
  exact quoted_program F s x t B D M L j J k (y.1*y.1) (y.2*y.2) (cap x*cap x) one G
    (sndB forward) (sndB backward) choose (conjugateData s x t j r v A H) b extra p xπ z
    path t₀ a₀ l q h V w dim act hJ srcF srcG six large hB (le_trans room.andE₁ room.andE₂.andE₁)
    clocks.andE₂.andE₂.andE₂.andE₁ hj tests read

#print axioms sampled_program

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
