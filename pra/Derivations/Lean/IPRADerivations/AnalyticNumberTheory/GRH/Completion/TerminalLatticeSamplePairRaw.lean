import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePackets

/-! Discharge the raw discrepancy test using only the two initial
translate programs. The required precision can be formed before
the orbit, the pivot order and the sample label are known. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowElimination (shape)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadGreedyStack (datum score rankBody)
open SpreadTranslateStack (stack width)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadInducedAction (compressed coisometry)
open SpreadColumnBasis (projectedClasses classColumns classes_project
  rank_of_coisometry search_of_entry boundary)

variable {Γ : List (Fm PTm 1)}

theorem raw_of_translates (s : Inputs) (n t M : PTm 1) (P P' : PTm 3) (θ σ ρ y₀ : PTm 1)
    (j₀ d m x : PTm 1) (a : Data 1) (L₀ : PTm 1) (b : Margins)
    (S q l Q E V u i D : PTm 1)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hv : Γ ⊢[PRAAx] le one a.columns) (hg : Γ ⊢[PRAAx] le one a.group)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (small : Γ ⊢[PRAAx] le m D) :
    let v := a.columns
    let diagram := cellDiagram S q l
    let deg := columns S
    let K := TerminalReferenceGram.count diagram deg
    let R := K*a.classes
    let margins := markedMargins b diagram deg
    let base := markedData a diagram deg
    let N := succ (pw q (heightTotal S l))
    let L := library L₀ a.degree N
    let key := sampleKey (pool a.generator a.degree L u) a.degree i K a.group a.support
    let prec := precisionFor base L margins.filling (filledLoss base margins E) V
    let y := datum j₀ d v m x
    let U := packetProgram P θ
    let T := compressed σ ρ U
    let labels := SpreadGreedyScalar.labels s n t M (score T) v m y
    let r := SpreadGreedyScalar.rank s n t M (score T) (rankBody T) v m y
    let Y := stack T labels v m y
    let w := SpreadColumnBasis.width diagram deg*a.classes
    let Z := book L₀ (classColumns diagram deg a.classes) K a.group a.classes w
    let J := fun C => chosenPackets C σ labels m y a.classes v Y (projectedClasses diagram deg a.classes Q v) Z w
    let A := markedData (packetData a (J P) (J P')) diagram deg
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] coisometry Q v R) →
    (Γ ⊢[PRAAx] inst1 σ y ≐ y₀) → (Γ ⊢[PRAAx] inst1 θ y₀ ≐ key) →
    (Γ ⊢[PRAAx] translateFits U (packetProgram P' θ) j₀ R D y₀ E prec) →
    (Γ ⊢[PRAAx] rawComparison A L r margins E V u i) := by
  intro v diagram deg K R margins base N L key prec y U T labels r Y w Z J A sq iso e reader fit
  have onto := rank_of_coisometry Q v R sq iso
  have full := classes_project diagram deg a.classes Q v (search_of_entry S q l hl ht) hv sq onto
  have data := SpreadGreedyStack.fields (Γ := Γ) j₀ d v m x
  have hr := boundary s n t M T v m y data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂
  have pos : Γ ⊢[PRAAx] le one prec := le_trans (Common.one_le_succ _) (le_add_right _ _)
  exact paired_programs P P' θ σ (score T) a.generator a.degree L₀ N u i K a.group a.support
    y y₀ a.classes j₀ D m (SpreadGreedyScalar.translates s n t M v m) v Y
    (projectedClasses diagram deg a.classes Q v) (classColumns diagram deg a.classes) w r E prec
    hi (Common.one_le_succ _) hg pos (classes_fit S q l a.classes hl ht) full data.andE₁ e small fit hr reader

#print axioms raw_of_translates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
