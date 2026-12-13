import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarContext

/-! Work with one maximal family at a time. Choose all packet data
after fixing the family. Only the finitely many assertions used
by the determinant argument have to be carried into its derivation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode)
open SpreadMatrixCompression (rowGram)
open TerminalContext (Uses Consistent close shape_of_rows identity_of_entries)

private theorem addFact {Ω : Set (Fm PTm 1)} {a : Fm PTm 1} {Γ : List (Fm PTm 1)}
    (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

private theorem factAt {Ω : Set (Fm PTm 1)} {Γ : List (Fm PTm 1)}
    (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i := .hyp (List.get_mem _ _)

theorem local_of_packets {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω) (s : Inputs) (t M : PTm 1)
    (X : Coordinates) (P P' : PTm 3) (θ σ ρ y₀ : PTm 1) (B p inv : PTm 2) (j₀ c z f H W x : PTm 1)
    (height gp gm : PTm 1) (a : Data 1) (L₀ : PTm 1) (rates : Rates) (b : Margins)
    (S q l Q E V u i j j' : PTm 1) (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1)
    (srcF : source s.leftModulus s.twist ∈ Ω)
    (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (hM : le one M ∈ Ω)
    (orbit : SpreadStackOrbit.checks s cutoffCoordinate t M X (compressed σ ρ (packetProgram P θ)) B p inv j₀ a.columns c z f H W x ∈ Ω)
    (hl : lt l (tableSize S) ∈ Ω) (ht : le one (length (familyAt S q l)) ∈ Ω)
    (hx : le one a.support ∈ Ω) (hz : rates.positive ∈ Ω)
    (hF : le one F ∈ Ω) (hD : le one D ∈ Ω) (hc : charges o h k ∈ Ω) :
    (le one a.group ∈ Ω) →
    let U := packetProgram P θ
    let T := compressed σ ρ U
    let n := cutoffCoordinate
    let v := a.columns
    let d := count c (succ z) f
    let m := count c z f
    let y := datum j₀ d v m x
    let labels := SpreadGreedyScalar.labels s n t M (score T) v m y
    let r := SpreadGreedyScalar.rank s n t M (score T) (rankBody T) v m y
    let diagram := cellDiagram S q l
    let deg := columns S
    let K := TerminalReferenceGram.count diagram deg
    let R := K*a.classes
    let margins := markedMargins b diagram deg
    let Y := stack T labels v m y
    let N := succ (pw q (heightTotal S l))
    let L := library L₀ a.degree N
    let W₀ := pool a.generator a.degree L u
    let key := sampleKey W₀ a.degree i K a.group a.support
    let width' := SpreadColumnBasis.width diagram deg*a.classes
    let Z := book L₀ (classColumns diagram deg a.classes) K a.group a.classes width'
    let J := fun C => chosenPackets C σ labels m y a.classes v Y
      (projectedClasses diagram deg a.classes Q v) Z width'
    let a' := packetData a (J P) (J P')
    let A := markedData a' diagram deg
    let loss := filledLoss A margins E
    ((length Q ≐ v) ∈ Ω) →
    (∀ j : PTm 1, lt j v ∈ Ω → (length (entry Q j) ≐ R) ∈ Ω) →
    (∀ i j : PTm 1, lt i v ∈ Ω → lt j v ∈ Ω →
      (recode (cell (rowGram Q v R) i j) ≐ delta i j) ∈ Ω) →
    (layout σ ρ Q v R d y y₀ ∈ Ω) → ((inst1 θ y₀ ≐ key) ∈ Ω) →
    (fieldInput A L r ∈ Ω) → (liveEntries A L r j j' ∈ Ω) →
    (sampleCaps A L r rates margins u ∈ Ω) →
    (le (combinedGrid A L r rates margins loss V) u ∈ Ω) →
    (lt i a.degree ∈ Ω) → (le (heightAt A L r (referenceAt A L r u i)) V ∈ Ω) →
    (rawComparison A L r margins E V u i ∈ Ω) →
    (localCheck A L r o F τ h k g w u ∈ Ω) →
    (rateReading A L r rates o F τ h k g w D extra (allowance s n t M r v m height gp gm) ∈ Ω) →
    (∃ m : PTm 1, le one m ∈ Ω ∧ scalarAtCutoff11 s t m ∈ Ω) := by
  intro hg U T n v d m y labels r diagram deg K R margins Y N L W₀ key width' Z J a' A loss rows cols orth
    shapeData reader field live caps hu hi hV fit probes pay
  have sq := shape_of_rows max Q v R rows cols
  have iso : coisometry Q v R ∈ Ω := identity_of_entries max _ _ orth
  have use := addFact srcF <| addFact srcG <| addFact large <| addFact hM <| addFact orbit <|
    addFact hl <| addFact ht <| addFact hx <| addFact hz <| addFact hF <| addFact hD <|
    addFact hc <| addFact hg <| addFact sq <| addFact iso <| addFact shapeData <| addFact reader <|
    addFact field <| addFact live <| addFact caps <| addFact hu <| addFact hi <| addFact hV <|
    addFact fit <| addFact probes <| addFact pay (show Uses Ω [] by simp [Uses])
  refine ⟨M, hM, close max use ?_⟩
  have get := factAt use
  exact scalar11_of_packets s t M X P P' θ σ ρ y₀ B p inv j₀ c z f H W x height gp gm a L₀ rates b
    S q l Q E V u i j j' o F τ h k g w D extra
    (get 0) (get 1) (get 2) (get 3) (get 4) (get 5) (get 6) (get 7) (get 8) (get 9)
    (get 10) (get 11) (get 12) (get 13) (get 14) (get 15) (get 16) (get 17) (get 18) (get 19)
    (get 20) (get 21) (get 22) (get 23) (get 24) (get 25)

#print axioms local_of_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
