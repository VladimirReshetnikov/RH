import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourcePackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFrameChecks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFillingRank

/-! # An occupied terminal diagram independent of the source orbit

Pick the supplemental columns on the first v class coordinates.
This discharges their rank test from the dimension inequality. The
remaining coefficient test uses the paired packet with its selected
basis installed, before the filling acts on each class. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores stores_append stores_self)
open ColumnDictionary (suffix)
open GaussianRectangularIdentity (inclusion)
open RationalArgmin (rationalLE)
open RationalPolynomialSystem (recovers regular_of_recovery)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadColumnBasis (classColumns classFrame class_prefix_span class_frame_full
  lifted_suffix search_of_entry width)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (S q l L P r : PTm 1)

def diagramData : Data 1 :=
  let D := cellDiagram S q l
  let d := columns S
  let v := a.columns
  { a with
    filling := TerminalReferenceGram.selected D d
    rows := retainedFillingCount D d
    coordinates := count D d
    original := sourcePacket S q l L a.classes a.group (inclusion v r) (classColumns D d a.classes) P v r }

def diagramList : PTm 1 :=
  library L a.degree (succ (pw q (heightTotal S l)))

variable (hl : Γ ⊢[PRAAx] lt l (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
  (hv : Γ ⊢[PRAAx] le one a.columns)
  (fit : Γ ⊢[PRAAx] le a.columns (count (cellDiagram S q l) (columns S)*a.classes))

include hl ht hv fit

theorem diagram_suffix (hr : Γ ⊢[PRAAx] le r a.columns) :
    let b := diagramData a S q l L P r
    let w := width (cellDiagram S q l) (columns S)*a.classes
    Γ ⊢[PRAAx] suffix b.original (sourceBook S q l L a.classes a.group) a.classes a.columns r w := by
  intro b w
  have span := class_prefix_span (search_of_entry S q l hl ht) hv fit
  exact lifted_suffix (inclusion a.columns r) (classColumns (cellDiagram S q l) (columns S) a.classes)
    P (sourceBook S q l L a.classes a.group) a.classes a.columns r w r span
    (GaussianRectangularIdentity.full hr).eqSymm

variable (C Y : PTm 1)

theorem diagram_rank (hm : Γ ⊢[PRAAx] le one a.degree) :
    let b := diagramData a S q l L P r
    let J := diagramList a S q l L
    let t := pairedBasis b J C r
    let U := pairedCut b J C r Y
    (Γ ⊢[PRAAx] coefficientRank (unfilled t) U r) →
    (Γ ⊢[PRAAx] coefficientRank t U r) := by
  intro b J t U raw
  exact coefficient_rank_of_cell t U r S q l hm hl ht
    (OrderTactics.one_le_of_mul_left (le_trans hv fit)) raw

/-- It suffices for a rational row map to read the chosen integer frame
in each of the generator slots of the actual unfilled system. -/
theorem diagram_rank_of_recovery (W : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree) :
    let b := diagramData a S q l L P r
    let J := diagramList a S q l L
    let t := pairedBasis b J C r
    let U := pairedCut b J C r Y
    let f := fixed (unfilled t) U r
    let V := classFrame (cellDiagram S q l) (columns S) a.classes a.columns r
    (Γ ⊢[PRAAx] recovers a.generator a.degree f.right f.entryDegree f.rowCount a.columns W V a.columns) →
    (Γ ⊢[PRAAx] coefficientRank t U r) := by
  intro b J t U f V read
  exact diagram_rank (C := C) (Y := Y) a S q l L P r hl ht hv fit hm
    (regular_of_recovery (class_frame_full r (search_of_entry S q l hl ht) hv fit) read)

theorem diagram_packets (u H M : PTm 1)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hg : Γ ⊢[PRAAx] le one a.group)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M) :
    let b := diagramData a S q l L P r
    let J := diagramList a S q l L
    let U := pairedCut b J C r Y
    let R := (pairedTrace b J C r).conjugate
    let test := fun Z => responses b.filling b.generator U Z b.degree u b.classes b.rows
      b.coordinates b.group b.support H
    let packet := fun Z => polynomialPacket b.filling b.generator U Z b.degree u b.classes b.rows
      b.coordinates b.columns b.group b.support r H M
    (Γ ⊢[PRAAx] test R ⋏ test b.original) →
    (Γ ⊢[PRAAx] packet R ⋏ packet b.original) := by
  intro b J U R test packet good
  let V := pairedList b J C
  have stored : Γ ⊢[PRAAx] stores U zero V :=
    stores_append _ (stores_append _ (stores_self _))
  exact source_packets (c := a.classes) (d := a.degree) (L := L) (Q := b.original)
    (S := S) (q := q) (l := l) (v := a.columns) (r := r) (G := a.group) (U := U)
    a.generator C u a.support H hl ht hg pay (unit_basis_size b V r Y) stored
    (diagram_suffix a S q l L P r hl ht hv fit hr) good

#print axioms diagram_suffix
#print axioms diagram_rank
#print axioms diagram_rank_of_recovery
#print axioms diagram_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
