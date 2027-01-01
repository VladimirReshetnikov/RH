import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingleJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceCodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAdjusted

/-! # Start the translated response on the actual greedy column

Set the initial width from the retained filling count and reduce
the two indices of the first class digit. The remaining tests start
with the edge matrices, at the adjusted price. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderCenterName renaming source → centerSource
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open SpreadRamifiedIndex.OrbitWitness (reduced)
open TerminalGainCofinalSource (data)
open TerminalLiftCredit (adjusted)
open TerminalLiftPayload (Family)
open TerminalRateBudget (scale scale_positive)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V}

theorem adjusted_input (S : SourceInputs) (t B I K L v : PTm 1) :
    let p := atCutoff (adjusted S cutoffCoordinate t B I K L) (var 0)
    p.input v = TerminalLiftCredit.rate S cutoffCoordinate t K L (scale p.H v) := by
  unfold atCutoff
  rw [inst1_var]
  rfl

theorem frame_source (w : OrbitWitness) (S : SourceInputs) (t D x b : PTm 1)
    (s : Family) (g u : PTm 2) (f : Frame) :
    framed (w.sourceFamily S t D s g u) f x b =
      w.sourceFamily S t D (framed s f x b) g u := rfl

theorem selected_tests (a : TranslatedTable) (w : OrbitWitness) (S : SourceInputs)
    (t D B I K L b T : PTm 1) (s : Family) (g u : PTm 2) (f : Frame) (d : TraceData 1)
    (srcF : centerSource S.leftModulus S.twist ∈ theory M z)
    (srcG : centerSource S.rightModulus S.twist ∈ theory M z)
    (large : le (cutoffWithPrincipal S t) cutoffCoordinate ∈ theory M z)
    (hB : le one B ∈ theory M z) (hK : le one K ∈ theory M z)
    (horizon : le (K*succ (data S cutoffCoordinate t B zero).base) L ∈ theory M z)
    (basic : w.basicData ∈ theory M z) (shape : w.sourceShape S t D ∈ theory M z)
    (lim : w.sourceLimits S t ∈ theory M z) :
    let x : PTm 1 := var 0
    let price := adjusted S cutoffCoordinate t B I K L
    let p := atCutoff price x
    let r := w.selectedRank S t D
    let v := monus d.columns r
    let J := scale p.H v
    let A := a.packets x d r
    let P := w.sourceFamily S t D (w.sized s) (reduced g w.src.classes)
      (reduced u (w.repeats S t D))
    le one price.H ∈ theory M z →
    (∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
      ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
        let U := cell A h j
        (framed P f x b).operatorTail M z d A T U (entry (cell a.responses h j) τ)
          i j h x τ l p.k p.x J (p.E*p.F) p.y (p.input v) (p.output v)) →
    a.operatorTests M z x b P f price d r T := by
  intro x price p r v J A P hp tail i hi j hj h hh τ hτ l hl
  have hJ := ipra_fact [hp] => scale_positive price.H v hp
  have range := w.reduced_digits S t D (classRadix f b x) g u basic shape
  have dim := of_derivation (M := M) (x := z) .nil
    (w.sized_zero s d A T τ l p.x J (p.E*p.F) p.y i j h (cell A h j))
  have start : p.input v = TerminalLiftCredit.rate S cutoffCoordinate t K L J :=
    adjusted_input S t B I K L v
  have frame : framed P f x b = w.sourceFamily S t D (framed (w.sized s) f x b)
      (reduced g w.src.classes) (reduced u (w.repeats S t D)) := frame_source _ _ _ _ _ _ _ _ _ _
  have rest : (framed P f x b).operatorTail M z d A T (cell A h j)
      (entry (cell a.responses h j) τ) i j h x τ l p.k p.x J (p.E*p.F) p.y (p.input v) (p.output v) :=
    tail i hi j hj h hh τ hτ l hl
  change (framed P f x b).operatorTest M z (classRadix f b x) d A T (cell A h j)
    (entry (cell a.responses h j) τ) i j h x τ l p.k p.x J (p.E*p.F) p.y (p.input v) (p.output v)
  rw [start,frame] at rest ⊢
  exact w.selected_operator (N := M) (z := z) S t D B K L (framed (w.sized s) f x b) (classRadix f b x)
    (reduced g w.src.classes) (reduced u (w.repeats S t D))
    d A T (cell A h j) (entry (cell a.responses h j) τ) i j h τ l p.k p.x J
    (p.E*p.F) p.y (p.output v) srcF srcG large hB hK horizon hJ basic shape lim dim hj range rest

#print axioms adjusted_input
#print axioms frame_source
#print axioms selected_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
