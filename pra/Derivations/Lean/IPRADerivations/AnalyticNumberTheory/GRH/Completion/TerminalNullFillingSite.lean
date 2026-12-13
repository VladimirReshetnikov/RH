import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingDirections

/-! The product of the minors selected from one raw direction matrix
equals the polynomial filling product at the first site. The row
selector is the original list attached to the marking. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open SourceCoefficientReductionSemiFillingSplits (colouredFilling subst_colouredFilling)
open SourceCoefficientReductionUniqueMonomial (heightsWithin subst_heightsWithin)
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

def directionData (p F S H U A R : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT U (pairT A R))
ipra_subst directionData

def directionBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := sndT (sndT (var 1))
  let h := sndT (entry (fstT r) (var 0))
  let B := selectedDirections (fstT (sndT (var 1))) (entry (sndT r) (var 0)) h
  liftDet (fstT q) (sndT q) (fstT z) (sndT z) B h

theorem direction_body_at (p F S H U A R j : PTm n) :
    let h := sndT (entry A j)
    Γ ⊢[PRAAx] inst2 directionBody j (directionData p F S H U A R) ≐
      liftDet p F S H (selectedDirections U (entry R j) h) h := by
  dsimp only
  ipra_eval [directionBody,directionData,subst_entry,subst_selectedDirections,subst_liftDet]

def directionProduct (p F S H U A R d : PTm n) :=
  liftedProduct directionBody p F S H d (directionData p F S H U A R)
ipra_subst directionProduct [subst_liftedProduct,subst_directionData]

theorem direction_product (p F S H J b A R C K m N d : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) :
    Γ ⊢[PRAAx] directionProduct p F S H (kroneckerRows p J b F m N zero) A R d ≐
      fillingProduct p F S H J A b d := by
  apply product_fold_congr_bounded directionBody fillingBody
  ipra_enter [hj] with [colour,heights] using [subst_directionData,subst_fillingData,
    subst_colouredFilling,subst_heightsWithin,subst_kroneckerRows]
  ipra_scope j sh Δ shifting [p,F,S,H,J,b,A,R,C,K,m,N,d]
  exact (direction_body_at p' F' S' H' _ A' R' j).eqTrans
    ((selected_determinant p' F' S' H' J' b' A' R' C' K' m' N' d' j colour heights hj).eqTrans
      (filling_body_at p' F' S' H' J' A' b' j).eqSymm)

theorem marked_direction_product (p F V H J b D U S r c q P C i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C) :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    Γ ⊢[PRAAx] directionProduct p F V H (kroneckerRows p J b F q (horizon S) zero) A R d ≐
      fillingProduct p F V H J A b d := by
  intro d A R
  have shape := valid.andE₂.andE₂.andE₁
  have colour := diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ shape
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  exact direction_product p F V H J b A R _ _ q _ d colour
    (marking_heights D U S r c P C i shape hi)

#print axioms direction_body_at
#print axioms direction_product
#print axioms marked_direction_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
