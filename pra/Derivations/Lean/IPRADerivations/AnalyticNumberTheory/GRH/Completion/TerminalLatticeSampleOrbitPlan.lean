import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePrimary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPartners
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPrefix

/-! Choose the sample mesh, then carry its key and precision through the ambient packet request. No component of the request needs the greedy rank. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGramProducer (Rates)
open TerminalOriginalPrimeExponent (SourceData)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalAmountReserve (error)
open TerminalJoinNearBound (shortPosHalf shortNegHalf)
open TerminalSignedProducer (difference)
open TerminalSignedHeight (reading)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowElimination (shape)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadColumnBasis (classLift)
open SpreadGramEntries (Coordinates)
open SpreadGreedyStack (datum score rankBody)
open SpreadRamifiedOrbit (count)
open SpreadTranslateStack (stack width)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadInducedAction (layout compressed coisometry)
open SpreadColumnBasis (projectedClasses classColumns ambient stack_projection classes_project
  rank_of_coisometry search_of_entry boundary)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (distanceBounded)
open TerminalContext (Uses Consistent close)

variable {Γ : List (Fm PTm 1)}

structure OrbitSample (s : Inputs) (t : PTm 1) where
  M : PTm 1
  a : Data 1
  rates : Rates
  b : Margins
  S : PTm 1
  q : PTm 1
  l : PTm 1
  Q : PTm 1
  L₀ : PTm 1
  P : PTm 3
  j₀ : PTm 1
  c : PTm 1
  z : PTm 1
  f : PTm 1
  V : PTm 1
  spare : PTm 1
  i : PTm 1
  x : PTm 1

namespace OrbitSample

variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def diagram := cellDiagram p.S p.q p.l
def deg := columns p.S
def K := TerminalReferenceGram.count p.diagram p.deg
def R := p.K*p.a.classes
def margins := markedMargins p.b p.diagram p.deg
def base := markedData p.a p.diagram p.deg
def N := succ (pw p.q (heightTotal p.S p.l))
def L := library p.L₀ p.a.degree p.N
def B := limit p.a.generator p.a.degree p.L
def u := plannedGrid p.base p.L p.rates p.margins one p.V p.spare
def W := pool p.a.generator p.a.degree p.L p.u
def key := sampleKey p.W p.a.degree p.i p.K p.a.group p.a.support
def prec := precisionFor p.base p.L p.margins.filling (filledLoss p.base p.margins one) p.V
def den := pairedPrecision p.B p.a.group p.a.support p.prec
def d := count p.c (succ p.z) p.f
def m := count p.c p.z p.f
def payload := pairT (pairT p.B p.prec) p.x
def request := contents p.j₀ p.d p.R p.m p.Q p.key p.payload
def inner := datum p.j₀ p.d p.R p.m (pairT p.key p.payload)
def y := datum p.j₀ p.d p.a.columns p.m p.request

def precisionReader : PTm 1 := fstT backReader

theorem read_precision : Γ ⊢[PRAAx] inst1 precisionReader p.inner ≐ pairT p.B p.prec := by
  ipra_eval [precisionReader,backReader,inst1,inner,datum,payload]

def second := secondProgram p.P frontReader precisionReader
def T := compressed backReader frontReader (packetProgram p.P frontReader)
def labels := SpreadGreedyScalar.labels s cutoffCoordinate t p.M (score p.T) p.a.columns p.m p.y
def r := SpreadGreedyScalar.rank s cutoffCoordinate t p.M (score p.T) (rankBody p.T) p.a.columns p.m p.y
def Y := stack p.T p.labels p.a.columns p.m p.y
def w := SpreadColumnBasis.width p.diagram p.deg*p.a.classes
def Z := book p.L₀ (classColumns p.diagram p.deg p.a.classes) p.K p.a.group p.a.classes p.w
def projected := projectedClasses p.diagram p.deg p.a.classes p.Q p.a.columns
def J (C : PTm 3) := chosenPackets C backReader p.labels p.m p.y p.a.classes p.a.columns p.Y p.projected p.Z p.w
def data := markedData (packetData p.a (p.J p.P) (p.J p.second)) p.diagram p.deg

theorem grid_ready : Γ ⊢[PRAAx] le
    (combinedGrid p.data p.L p.r p.rates p.margins (filledLoss p.data p.margins one) p.V) p.u :=
  orbit_grid s cutoffCoordinate t p.M p.T p.j₀ p.d p.m p.request p.base p.L p.rates p.margins
    one p.V p.spare (p.J p.P) (p.J p.second)

end OrbitSample

#print axioms OrbitSample.read_precision
#print axioms OrbitSample.grid_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
