import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClasses

/-! Obtain the actual sample minor using the polynomial columns
of the occupied cell across all classes. The two comparisons
concern the projection of the translates and the original sample
readings. The auxiliary projection is computed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowIndependence (transpose)
open TerminalReferenceGram (coordinates coordinate_shape)
open TerminalWeylCoefficientSplit (coefficientAgreement)
open SpreadColumnBasis (lifted lifted_rank_of_readings)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowElimination (shape)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadColumnBasis (classLift classColumns projectedClasses classes_project search_of_entry agree_self)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {Γ : List (Fm PTm 1)}

theorem minor_of_classes (a : Data 1) (L r S q c u i Q A X m : PTm 1)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (hv : Γ ⊢[PRAAx] le one a.columns) :
    let D := cellDiagram S q c
    let d := columns S
    let b := markedData a D d
    let R := b.coordinates*b.classes
    let v := b.columns
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] rank Q v R ≐ v) →
    (Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m) →
    (Γ ⊢[PRAAx] coefficientAgreement (coordinateTable b L r u i) (classLift D d b.classes Q v A X m) R v) →
    (Γ ⊢[PRAAx] coordinateMinor b L r u i (selectedRows b L r u i)) := by
  intro D d b R v sq onto hx hy
  have h := classes_project D d b.classes Q v (search_of_entry S q c hc ht) hv sq onto
  exact minor_of_lift b L r u i A (projectedClasses D d b.classes Q v) X (classColumns D d b.classes)
    Q m (SpreadColumnBasis.width D d*b.classes) hv h hx (agree_self _ _ _) hy

#print axioms minor_of_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
