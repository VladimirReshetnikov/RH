import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingSite

/-! A product of selected determinants only depends on the rectangle
spanned by the row labels and the maximum column height. Apply this
to the actual selectors of a marked source. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open SourceCoefficientReductionSemiFillingSplits (colouredFilling subst_colouredFilling)
open SourceCoefficientReductionUniqueMonomial (heightsWithin subst_heightsWithin heights_within_at)
open TerminalBorderingColumns (columnCount)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (profile horizon)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured)
open private marking_heights from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_product_agree (p F S H U W A R C K m N d : PTm n)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) :
    Γ ⊢[PRAAx] directionProduct p F S H U A R d ≐ directionProduct p F S H W A R d := by
  apply product_fold_congr_bounded directionBody directionBody
  ipra_enter [hj] with [same,colour,heights] using [subst_directionData,subst_directionRectangle,
    subst_colouredFilling,subst_heightsWithin]
  ipra_scope j sh Δ shifting [p,F,S,H,U,W,A,R]
  exact (direction_body_at p' F' S' H' U' A' R' j).eqTrans
    ((selected_det_agree _ _ _ _ _ _ _ _ _ _ same (coloured_selector_range _ _ _ _ _ _ j colour hj)
      (heights_within_at _ _ _ j heights hj)).eqTrans
        (direction_body_at p' F' S' H' W' A' R' j).eqSymm)

theorem marked_product_agree (p F V H X Y D U S r c m P C i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c m)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C) (same : Γ ⊢[PRAAx] directionRectangle X Y m (horizon S)) :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    Γ ⊢[PRAAx] directionProduct p F V H X A R d ≐ directionProduct p F V H Y A R d := by
  intro d A R
  have shape := valid.andE₂.andE₂.andE₁
  have colour := diagram_row_coloured D P U S r c m C i valid.andE₂.andE₁ shape
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  exact direction_product_agree p F V H X Y A R _ _ m _ d same colour
    (marking_heights D U S r c P C i shape hi)

#print axioms direction_product_agree
#print axioms marked_product_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
