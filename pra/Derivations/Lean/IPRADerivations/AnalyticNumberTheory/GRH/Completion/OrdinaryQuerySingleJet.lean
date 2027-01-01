import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySideLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBorderEdge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperator

/-! # Jet and branching matrices on the computed class lists

Use the initial list at level zero for the source columns. Its
positivity and the positivity of the tuple count both follow
from the presence of a representative in each list. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 77000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame rankCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrincipalSlots (groupSize)
open TerminalLiftPayload (Family)
open TerminalLiftSettled (Price)
open TerminalRateBudget (scale scale_positive)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {b x r T : PTm 1} (a : TranslatedTable)

def operatorTests (M : PRAModel) (z : M.V) (x b : PTm 1) (s : Family) (f : Frame)
    (price : Price) (d : TraceData 1) (r T : PTm 1) :=
  let p := atCutoff price x
  let u := monus d.columns r
  let A := a.packets x d r
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
    ∀ t, lt t (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
      (framed s f x b).operatorTest M z (classRadix f b x) d A T (cell A h j)
        (entry (cell a.responses h j) t) i j h (var 0) t l p.k p.x (scale p.H u)
        (p.E*p.F) p.y (p.input u) (p.output u)

theorem single_tests (gen : Generated M z) (hx : dominatesAt M z x)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (s : Family) (f : Frame) (price : Price) (d : TraceData 1)
    (hp : le one price.H ∈ theory M z)
    (tests : a.operatorTests M z x b s f price d r T) :
    a.responseTests M z x (framed s.single f x b) (var 0) (atCutoff price x) d r T := by
  let p := atCutoff price x
  let u := monus d.columns r
  let A := a.packets x d r
  have hJ := ipra_fact [hp] => scale_positive price.H u hp
  have count := (hx.rank_family.frame_tuples_of_occupied occupied hx.cutoff_40 f).2.1
  have init := (hx.rank_family.frame_radix_of_occupied occupied f hx.cutoff_40
    (of_derivation .nil (zero_le (nearRank (inst1 cutoffCoordinate x))))).1
  intro i hi j hj h hh t ht l hl
  exact (framed s f x b).operator_response (R := classRadix f b x) d A T (cell A h j)
    (entry (cell a.responses h j) t) i j h (var 0) t l p.k p.x (scale p.H u) (p.E*p.F)
    p.y (p.input u) (p.output u) gen rfl hJ count init (tests i hi j hj h hh t ht l hl)

#print axioms single_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
