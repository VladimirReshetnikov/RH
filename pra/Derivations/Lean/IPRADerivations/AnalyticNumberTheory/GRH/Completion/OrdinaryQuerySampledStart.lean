import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySelectedStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedTail

/-! # From the initial greedy column to the last projection

The initial label picks a source column. The sampled lift starts
on its one-dimensional space and passes through all diagrams at
the adjusted price. Only the final matrix and response tests
remain in the indexed hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalGainArchActualPrice (meshFloor)
open TerminalRateClearing (exact_scale)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateJetPrice (diagramClocks)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderCenterName renaming source → centerSource
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (harmonicHorizon)
open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open SpreadRamifiedIndex.OrbitWitness (reduced)
open TerminalGainCofinalSource (data)
open TerminalLiftCredit (Samples adjusted widthProgram)
open TerminalLiftPayload (Family)
open TerminalRateBudget (scale)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V}

def sampledSide (w : OrbitWitness) (S : SourceInputs) (t I : PTm 1) (b : Samples) (s : Family) : Family :=
  let F := s.program
  {s with program := {F with dim := widthProgram, jet := b.startJet S cutoffCoordinate t I w.sourceWidth F}}

def sampledFamily (w : OrbitWitness) (S : SourceInputs) (t D I : PTm 1)
    (b : Samples) (s : Family) (g u : PTm 2) : Family :=
  w.sourceFamily S t D (w.sized (sampledSide w S t I b s)) (reduced g w.src.classes)
    (reduced u (w.repeats S t D))

theorem adjusted_at_query (S : SourceInputs) (t B I K L : PTm 1) :
    let p := adjusted S cutoffCoordinate t B I K L
    atCutoff p (var 0) = p := by
  unfold atCutoff
  rw [inst1_var]
  rfl

theorem sampled_tests (a : TranslatedTable) (w : OrbitWitness) (S : SourceInputs)
    (t D B I K L b T : PTm 1) (sam : Samples) (s : Family) (g u : PTm 2) (f : Frame) (d : TraceData 1)
    (srcF : centerSource S.leftModulus S.twist ∈ theory M z)
    (srcG : centerSource S.rightModulus S.twist ∈ theory M z)
    (large : le (cutoffWithPrincipal S t) cutoffCoordinate ∈ theory M z)
    (six : dvd (num 6) S.leftModulus ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (mesh : le (meshFloor S cutoffCoordinate t) K ∈ theory M z)
    (later : le (harmonicHorizon (atNear S cutoffCoordinate t)) L ∈ theory M z)
    (clocks : diagramClocks S cutoffCoordinate t I K L ∈ theory M z)
    (hw : (w.sourceWidth ≐ one) ∈ theory M z)
    (basic : w.basicData ∈ theory M z) (shape : w.sourceShape S t D ∈ theory M z)
    (lim : w.sourceLimits S t ∈ theory M z) :
    let x : PTm 1 := var 0
    let p := adjusted S cutoffCoordinate t B I K L
    let r := w.selectedRank S t D
    let v := monus d.columns r
    let J := scale p.H v
    let A := a.packets x d r
    let P := sampledFamily w S t D I sam s g u
    (∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
      ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
        let U := cell A h j
        (framed P f x b).operatorEnd M z d A T U (entry (cell a.responses h j) τ)
          i j h x τ l p.k p.x J (p.E*p.F) p.y (p.input v) (p.output v)) →
    a.operatorTests M z x b P f p d r T := by
  intro x p r v J A P finish
  have places : le (cutoffWithPlaces S t) cutoffCoordinate ∈ theory M z :=
    ipra_fact [large] => le_trans (le_add_right _ _) large
  have hK : le one K ∈ theory M z := by
    ipra_derive [srcF,srcG,six,places,hB,mesh]
    have room := jet_mesh_room S cutoffCoordinate t B zero one K srcF srcG six places hB mesh
    exact le_trans room.andE₁ room.andE₂.andE₁
  have horizon : le (K*succ (data S cutoffCoordinate t B zero).base) L ∈ theory M z := by
    ipra_derive [clocks]
    exact le_trans (mul_le_mul_left K (Order.succ_le_succ (le_trans (le_base_pw Common.one_le_two) (le_fact _))))
      clocks.andE₂.andE₂.andE₂.andE₁
  have hp : le one p.H ∈ theory M z :=
    ipra_fact [srcF,srcG,places,hB] => (exact_scale S cutoffCoordinate t B srcF srcG places hB).andE₁
  refine a.selected_tests w S t D B I K L b T (sampledSide w S t I sam s) g u f d
    srcF srcG large hB hK horizon basic shape lim hp ?_
  rw [adjusted_at_query]
  intro i hi j hj h hh τ hτ l hl
  exact sam.start_tail S cutoffCoordinate t I w.sourceWidth (framed P f x b) B K L v d A T
    (cell A h j) (entry (cell a.responses h j) τ) i j h τ l hw srcF srcG six places hB mesh later
    clocks hp (finish i hi j hj h hh τ hτ l hl)

#print axioms adjusted_at_query
#print axioms sampled_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
