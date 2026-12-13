import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairReader

/-! The raw comparison for the computed second program follows
from individual scalar partners at one label. Each partner may
be chosen separately in the maximal family. The internal search
makes one table serving all translates simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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
open GaussianRationalConjugation (point)
open TerminalGeneratorProjection (approx)
open TerminalContext (Uses Consistent close)

private theorem pushCheck {Ω : Set (Fm PTm 1)} {a : Fm PTm 1} {Γ : List (Fm PTm 1)}
    (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

private theorem checkAt {Ω : Set (Fm PTm 1)} {Γ : List (Fm PTm 1)}
    (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i := .hyp (List.get_mem _ _)

theorem raw_of_partners {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω)
    (s : Inputs) (n t M : PTm 1) (P : PTm 3) (θ τ σ ρ y₀ : PTm 1)
    (j₀ d m x : PTm 1) (a : Data 1) (L₀ : PTm 1) (b : Margins)
    (S q l Q B V u i : PTm 1)
    (hl : lt l (tableSize S) ∈ Ω)
    (ht : le one (length (familyAt S q l)) ∈ Ω)
    (hv : le one a.columns ∈ Ω) (hg : le one a.group ∈ Ω)
    (hi : lt i a.degree ∈ Ω) :
    let v := a.columns
    let diagram := cellDiagram S q l
    let deg := columns S
    let K := TerminalReferenceGram.count diagram deg
    let R := K*a.classes
    let margins := markedMargins b diagram deg
    let base := markedData a diagram deg
    let N := succ (pw q (heightTotal S l))
    let L := library L₀ a.degree N
    let W := pool a.generator a.degree L u
    let key := sampleKey W a.degree i K a.group a.support
    let prec := precisionFor base L margins.filling (filledLoss base margins one) V
    let den := pairedPrecision B a.group a.support prec
    let P' := secondProgram P θ τ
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
    (shape Q v R ∈ Ω) → (coisometry Q v R ∈ Ω) →
    ((inst1 σ y ≐ y₀) ∈ Ω) → ((inst1 θ y₀ ≐ key) ∈ Ω) →
    ((inst1 τ y₀ ≐ pairT B prec) ∈ Ω) →
    (∀ j : PTm 1, lt j (succ (fstT W)) ∈ Ω →
      ∃ k : PTm 1, lt k (succ (fstT W)) ∈ Ω ∧
        approx (point (evaluation W a.degree i k)) (evaluation W a.degree i j) one B den ∈ Ω) →
    rawComparison A L r margins one V u i ∈ Ω := by
  intro v diagram deg K R margins base N L W key prec den P' y U T labels r Y w Z J A sq iso
    e reader aux partners
  have p := pool_of_partners max W a.degree i one B den partners
  have use := pushCheck hl <| pushCheck ht <| pushCheck hv <| pushCheck hg <| pushCheck hi <|
    pushCheck sq <| pushCheck iso <| pushCheck e <| pushCheck reader <| pushCheck aux <|
    pushCheck p (show Uses Ω [] by simp [Uses])
  have get := checkAt use
  refine close max use (raw_of_translates s n t M P P' θ σ ρ y₀ j₀ d m x a L₀ b S q l Q one V u i m
    (get 0) (get 1) (get 2) (get 3) (get 4) (le_refl m) (get 5) (get 6) (get 7) (get 8) ?_)
  exact companion_translates θ τ W a.degree i K a.group a.support y₀ B prec P j₀ a.classes m
    (get 8) (get 9) (get 10) (le_trans (Common.one_le_succ _) (le_add_right _ _))

#print axioms raw_of_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
