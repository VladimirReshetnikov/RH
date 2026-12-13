import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePacketLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleClassBook
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCoisometry

/-! Build both lists of packet addresses before evaluation.
The compressed program and the chosen cell now supply both
matrix comparisons in the scalar criterion. The quantitative
tests still concern this very list and its sample mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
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

variable {Γ : List (Fm PTm 1)}

def packetData (a : Data 1) (J J' : PTm 1) : Data 1 :=
  {a with original := J, conjugate := J'}

theorem scalar11_of_packets (s : Inputs) (t M : PTm 1)
    (X : Coordinates) (P P' : PTm 3) (θ σ ρ y₀ : PTm 1) (B p inv : PTm 2) (j₀ c z f H W x : PTm 1)
    (height gp gm : PTm 1) (a : Data 1) (L₀ : PTm 1) (rates : Rates) (b : Margins)
    (S q l Q E V u i j j' : PTm 1) (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (orbit : Γ ⊢[PRAAx] SpreadStackOrbit.checks s cutoffCoordinate t M X (compressed σ ρ (packetProgram P θ)) B p inv j₀ a.columns c z f H W x)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] rates.positive)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] charges o h k) :
    (Γ ⊢[PRAAx] le one a.group) →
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
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] coisometry Q v R) →
    (Γ ⊢[PRAAx] layout σ ρ Q v R d y y₀) → (Γ ⊢[PRAAx] inst1 θ y₀ ≐ key) →
    (Γ ⊢[PRAAx] fieldInput A L r) → (Γ ⊢[PRAAx] liveEntries A L r j j') →
    (Γ ⊢[PRAAx] sampleCaps A L r rates margins u) →
    (Γ ⊢[PRAAx] le (combinedGrid A L r rates margins loss V) u) →
    (Γ ⊢[PRAAx] lt i a.degree) → (Γ ⊢[PRAAx] le (heightAt A L r (referenceAt A L r u i)) V) →
    (Γ ⊢[PRAAx] rawComparison A L r margins E V u i) →
    (Γ ⊢[PRAAx] localCheck A L r o F τ h k g w u) →
    (Γ ⊢[PRAAx] rateReading A L r rates o F τ h k g w D extra (allowance s n t M r v m height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro hg U T n v d m y labels r diagram deg K R margins Y N L W₀ key width' Z J a' A loss sq iso shapeData
    reader field live caps hu hi hV fit probes pay
  have onto := rank_of_coisometry Q v R sq iso
  have small : Γ ⊢[PRAAx] le m d := mul_le_mul_left c (pw_le_pw f (le_succ_self z))
  have proj := stack_projection σ ρ U Q v R d y y₀ labels m shapeData small
  have full := classes_project diagram deg a.classes Q v (search_of_entry S q l hl ht) orbit.andE₁ sq onto
  have data := (SpreadGreedyStack.fields (Γ := Γ) j₀ d v m x).andE₂.andE₂
  have hr := boundary s n t M T v m y data.andE₁ data.andE₂
  have table := chosen_table P θ σ a.generator a.degree L₀ N u i K a.group a.support y y₀
    a.classes labels m v Y (projectedClasses diagram deg a.classes Q v)
    (classColumns diagram deg a.classes) width' r hi (Common.one_le_succ _) hg
    (classes_fit S q l a.classes hl ht) full hr shapeData.andE₁ reader
  exact scalar11_of_orbit s t M X T (ambient σ U) B p inv j₀ c z f H W x height gp gm a' L rates b
    S q l Q E V u i j j' o F τ h k g w D extra srcF srcG large hM orbit hl ht hx hz hF hD hc
    sq onto proj table field live caps hu hi hV fit probes pay

#print axioms scalar11_of_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
