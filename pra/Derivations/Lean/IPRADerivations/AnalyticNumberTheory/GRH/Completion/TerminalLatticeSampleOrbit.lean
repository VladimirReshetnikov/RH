import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSignedFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleClassMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisGreedy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackOrbit

/-! One orbit and one source cell for the cutoff eleven scalar.
Use the same translate labels in the compressed stack and its
ambient lift. The rank, marking, supplement, row selection, root
bound and signed table are all computed from the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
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
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadColumnBasis (classLift)
open SpreadGramEntries (Coordinates)
open SpreadGreedyStack (datum score rankBody)
open SpreadRamifiedOrbit (count)
open SpreadTranslateStack (stack width)
open TerminalReferenceGram (full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalWeylCoefficientSplit (coefficientAgreement)

variable {Γ : List (Fm PTm 1)}

/-- The greedy numerator P, common scale H and moment W may come from any
proof of the orbit requirements on the same program and request. -/
def orbitRequirements (s : Inputs) (t M : PTm 1) (T : PTm 3) (P : PTm 2)
    (j₀ v c z f H W x : PTm 1) :=
  let d := count c (succ z) f
  let y := datum j₀ d v (count c z f) x
  SpreadRamifiedOrbit.requirements s cutoffCoordinate t M (score T) (rankBody T) P v c z f H W y

theorem scalar11_of_requirements (s : Inputs) (t M : PTm 1)
    (T U : PTm 3) (P : PTm 2) (j₀ c z f H W x : PTm 1)
    (height gp gm : PTm 1) (a : Data 1) (L : PTm 1) (rates : Rates) (b : Margins)
    (S q l Q E V u i j j' : PTm 1) (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (orbit : Γ ⊢[PRAAx] orbitRequirements s t M T P j₀ a.columns c z f H W x)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] rates.positive)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] charges o h k) :
    let n := cutoffCoordinate
    let v := a.columns
    let d := count c (succ z) f
    let m := count c z f
    let y := datum j₀ d v m x
    let labels := SpreadGreedyScalar.labels s n t M (score T) v m y
    let r := SpreadGreedyScalar.rank s n t M (score T) (rankBody T) v m y
    let diagram := cellDiagram S q l
    let A := markedData a diagram (columns S)
    let margins := markedMargins b diagram (columns S)
    let R := A.coordinates*A.classes
    let Y := stack T labels v m y
    let Z := stack U labels R m y
    let J := filledLoss A margins E
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] rank Q v R ≐ v) →
    (Γ ⊢[PRAAx] coefficientAgreement Y (rightMap Q Z v R (width labels m)) v (width labels m)) →
    (Γ ⊢[PRAAx] coefficientAgreement (coordinateTable A L r u i)
      (classLift diagram (columns S) A.classes Q v Y Z (width labels m)) R v) →
    (Γ ⊢[PRAAx] fieldInput A L r) → (Γ ⊢[PRAAx] liveEntries A L r j j') →
    (Γ ⊢[PRAAx] sampleCaps A L r rates margins u) →
    (Γ ⊢[PRAAx] le (combinedGrid A L r rates margins J V) u) →
    (Γ ⊢[PRAAx] lt i a.degree) → (Γ ⊢[PRAAx] le (heightAt A L r (referenceAt A L r u i)) V) →
    (Γ ⊢[PRAAx] rawComparison A L r margins E V u i) →
    (Γ ⊢[PRAAx] localCheck A L r o F τ h k g w u) →
    (Γ ⊢[PRAAx] rateReading A L r rates o F τ h k g w D extra (allowance s n t M r v m height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n v d m y labels r diagram A margins R Y Z J sq onto proj table field live caps hu hi hV fit probes pay
  have obs := SpreadRamifiedOrbit.observations s n t M (score T) (rankBody T) P v c z f H W y
    srcF srcG large orbit
  have rankBounds := SpreadGreedyScalar.selection s n t M (score T) (rankBody T) P v d m f (succ z) H W y
    srcF srcG large hM obs
  have hr := rankBounds.andE₂.andE₁
  have hk := rankBounds.andE₂.andE₂.andE₁
  have minor := minor_of_classes a L r S q l u i Q Y Z (width labels m) hl ht
    (le_trans hr hk) sq onto proj table
  have ready := frame_of_marking a L r rates b diagram (columns S) E V u i (selectedRows A L r u i)
    (full_of_cell S q l hl ht) hr hk hx hz caps hu hi minor hV fit
  ipra_rcases ready as ⟨dims,gridBound,upper,frame⟩
  exact scalar11_of_signed_frame s t M (score T) (rankBody T) P v d m f (succ z) H W y height gp gm
    A L rates margins J V u i j j' o F τ h k g w D extra srcF srcG large hM obs hF hD hc
    field live dims gridBound upper frame probes pay

theorem scalar11_of_orbit (s : Inputs) (t M : PTm 1)
    (X : Coordinates) (T U : PTm 3) (B p inv : PTm 2) (j₀ c z f H W x : PTm 1)
    (height gp gm : PTm 1) (a : Data 1) (L : PTm 1) (rates : Rates) (b : Margins)
    (S q l Q E V u i j j' : PTm 1) (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (orbit : Γ ⊢[PRAAx] SpreadStackOrbit.checks s cutoffCoordinate t M X T B p inv j₀ a.columns c z f H W x)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] rates.positive)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] charges o h k) :
    let n := cutoffCoordinate
    let v := a.columns
    let d := count c (succ z) f
    let m := count c z f
    let y := datum j₀ d v m x
    let labels := SpreadGreedyScalar.labels s n t M (score T) v m y
    let r := SpreadGreedyScalar.rank s n t M (score T) (rankBody T) v m y
    let diagram := cellDiagram S q l
    let A := markedData a diagram (columns S)
    let margins := markedMargins b diagram (columns S)
    let R := A.coordinates*A.classes
    let Y := stack T labels v m y
    let Z := stack U labels R m y
    let J := filledLoss A margins E
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] rank Q v R ≐ v) →
    (Γ ⊢[PRAAx] coefficientAgreement Y (rightMap Q Z v R (width labels m)) v (width labels m)) →
    (Γ ⊢[PRAAx] coefficientAgreement (coordinateTable A L r u i)
      (classLift diagram (columns S) A.classes Q v Y Z (width labels m)) R v) →
    (Γ ⊢[PRAAx] fieldInput A L r) → (Γ ⊢[PRAAx] liveEntries A L r j j') →
    (Γ ⊢[PRAAx] sampleCaps A L r rates margins u) →
    (Γ ⊢[PRAAx] le (combinedGrid A L r rates margins J V) u) →
    (Γ ⊢[PRAAx] lt i a.degree) → (Γ ⊢[PRAAx] le (heightAt A L r (referenceAt A L r u i)) V) →
    (Γ ⊢[PRAAx] rawComparison A L r margins E V u i) →
    (Γ ⊢[PRAAx] localCheck A L r o F τ h k g w u) →
    (Γ ⊢[PRAAx] rateReading A L r rates o F τ h k g w D extra (allowance s n t M r v m height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  let d := count c (succ z) f
  let y := datum j₀ d a.columns (count c z f) x
  have req := SpreadStackOrbit.orbit s cutoffCoordinate t M X T B p inv j₀ a.columns c z f H W x
    srcF srcG large orbit
  exact scalar11_of_requirements s t M T U (SpreadGreedyGram.numerator X (rankBody T)) j₀ c z f H
    (SpreadGramOrbit.moment B d y) x height gp gm a L rates b S q l Q E V u i j j' o F τ h k g w D extra
    srcF srcG large hM req hl ht hx hz hF hD hc

#print axioms scalar11_of_requirements
#print axioms scalar11_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
