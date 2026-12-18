import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourcePackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupplementPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedOrbit

/-! # Use the source filling and the integer supplement in the paired orbit

The column count and the orbit matrices are unchanged. The source
diagram supplies the filling, its two dimensions, the block of signed
labels and every packet after the selected rank. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores stores_self stores_append)
open GaussianColumnTransfer (ceiling)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (library sourceBook sourcePacket pairedList pairedCut unit_basis_size responses source_packets)
open TerminalRateClearing (denominator)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (columns)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (L A B P m : PTm 1)

def bookOrbit (Q : PTm 1) : OrbitWitness :=
  let a := w.profile
  let s := w.src
  let D := cellDiagram s.shape s.rows s.cell
  let x := columns s.shape
  let N := succ (pw s.rows (heightTotal s.shape s.cell))
  let f := { a with
    filling := TerminalReferenceGram.selected D x
    original := Q
    rows := retainedFillingCount D x
    coordinates := count D x }
  { w with frame := { w.frame with trace := f, cut := library L a.degree N } }

def sourceOrbit : OrbitWitness :=
  let a := w.profile
  let s := w.src
  w.bookOrbit L (sourcePacket s.shape s.rows s.cell L a.classes a.group A B P a.columns m)

variable (S : Inputs) (t D u C : PTm 1)

def responseSides (K : PTm 1) (h : ZT 1) :=
  let a := w.profile
  let T := TerminalLatticeSample.withUnitEntry a w.frame.cut (w.twistSegment S t D)
  let test := fun Q => responses a.filling a.generator T Q a.degree u a.classes a.rows
    a.coordinates a.group a.support (ceiling K h)
  test a.conjugate ⋏ test a.original

theorem book_sides (Q : PTm 1) (h : ZT 1)
    (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (hg : Γ ⊢[PRAAx] le one w.profile.group) :
    let s := w.src
    let x := cutoffCoordinate
    let o := data S x t w.M (level S x t D)
    let K := denominator S x t w.M
    let width := SpreadColumnBasis.width (cellDiagram s.shape s.rows s.cell) (columns s.shape)*w.profile.classes
    let v := w.profile.columns
    let r := w.selectedRank S t D
    let O := (w.bookOrbit L Q).pairedOrbit S t D C
    (Γ ⊢[PRAAx] le o.placeCount o.base) →
    (Γ ⊢[PRAAx] le s.size o.base) →
    (Γ ⊢[PRAAx] le s.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] ColumnDictionary.suffix Q (sourceBook s.shape s.rows s.cell L w.profile.classes w.profile.group)
      w.profile.classes v r width) →
    (Γ ⊢[PRAAx] O.responseSides S t D u K h) →
    (Γ ⊢[PRAAx] O.polynomialSides S t D u K (shortAllowance S t w.M D) h) := by
  intro s x o K width v r O places size box full tests
  let a := w.profile
  let Y := w.selectedBasis S t D
  let J := (w.bookOrbit L Q).frame.cut
  let V := pairedList a J C
  let U := pairedCut a J C r Y
  have price := w.supplement_of_shape S t D v right sources large orbit places size box
  have sz := unit_basis_size (Γ := Γ) a V r Y
  have stored : Γ ⊢[PRAAx] stores U zero V :=
    stores_append _ (stores_append _ (stores_self _))
  have addr := orbit.andE₂.andE₁
  exact source_packets (c := a.classes) (d := a.degree) (L := L) (Q := Q)
    (S := s.shape) (q := s.rows) (l := s.cell) (v := v) (r := r) (G := a.group) (U := U)
    a.generator C u a.support (ceiling K h) addr.andE₁ addr.andE₂.andE₁ hg price sz stored full tests

theorem source_sides (h : ZT 1)
    (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (hg : Γ ⊢[PRAAx] le one w.profile.group)
    (e : Γ ⊢[PRAAx] w.selectedRank S t D ≐ rank A w.profile.columns m) :
    let s := w.src
    let x := cutoffCoordinate
    let o := data S x t w.M (level S x t D)
    let K := denominator S x t w.M
    let width := SpreadColumnBasis.width (cellDiagram s.shape s.rows s.cell) (columns s.shape)*w.profile.classes
    let v := w.profile.columns
    let O := (w.sourceOrbit L A B P m).pairedOrbit S t D C
    (Γ ⊢[PRAAx] le o.placeCount o.base) →
    (Γ ⊢[PRAAx] le s.size o.base) →
    (Γ ⊢[PRAAx] le s.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] rank (transpose B v width) width v ≐ v) →
    (Γ ⊢[PRAAx] O.responseSides S t D u K h) →
    (Γ ⊢[PRAAx] O.polynomialSides S t D u K (shortAllowance S t w.M D) h) := by
  intro s x o K width v O places size box full tests
  let Q := sourcePacket s.shape s.rows s.cell L w.profile.classes w.profile.group A B P v m
  let Z := sourceBook s.shape s.rows s.cell L w.profile.classes w.profile.group
  exact w.book_sides L S t D u C Q h right sources large orbit hg places size box
    (SpreadColumnBasis.lifted_suffix A B P Z w.profile.classes v m width _ full e) tests

#print axioms book_sides
#print axioms source_sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
