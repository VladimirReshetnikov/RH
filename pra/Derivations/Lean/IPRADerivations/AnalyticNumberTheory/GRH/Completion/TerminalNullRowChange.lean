import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseLinear

/-! Distribute a common change of directions across the actual weighted products. The index range and the signed weights stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open HeckeColengthResidueAlgebra (product_congr)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix diagramDegree subst_diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalSourceFamilyTable (profile horizon subst_profile subst_horizon)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon subst_markedTable subst_markedHorizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def changedWeight : PTm 2 := inst2 rowProductWeight (var 0) (fstT (var 1))

def changedBody : PTm 2 :=
  let c := fstT (fstT (var 1))
  liftMul (fstT (fstT c)) (sndT (fstT c)) (fstT (sndT c)) (sndT (sndT c))
    (sndT (var 1)) (inst2 rowProductBody (var 0) (fstT (var 1)))

def changedRows (p F S H J A R b d N Z : PTm n) :=
  weightedVector changedWeight changedBody (pw p (succ H)) F N (pairT (rowProductData p F S H J A R b d) Z)
ipra_subst changedRows

theorem changed_weight (p F S H J A R b d Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 changedWeight i (pairT (rowProductData p F S H J A R b d) Z) ≐
      entry A i := by
  ipra_eval [changedWeight,rowProductWeight,rowProductData,subst_entry]

theorem changed_body (p F S H J A R b d Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 changedBody i (pairT (rowProductData p F S H J A R b d) Z) ≐
      liftMul p F S H Z (fillingProduct p F S H J (entry R i) b d) := by
  ipra_eval [changedBody,rowProductBody,rowProductData,subst_liftMul,subst_fillingProduct,subst_entry]

theorem change_row_products (p F S H J A R b d N Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H Z (rowProducts p F S H J A R b d N) ≐
      changedRows p F S H J A R b d N Z := by
  refine lift_weighted _ _ _ _ p F S H _ _ _ _ hp hF ?_
  ipra_enter [_hi] using [subst_rowProductData]
  ipra_scope i sh Δ shifting [p,F,S,H,J,A,R,b,d,Z]
  exact .andI ((row_product_weight _ _ _ _ _ _ _ _ _ _).eqTrans
    (changed_weight p' F' S' H' J' A' R' b' d' Z' i).eqSymm)
    ((product_congr _ _ _ (.eqRefl _) (row_product_body _ _ _ _ _ _ _ _ _ _)).eqTrans
      (changed_body p' F' S' H' J' A' R' b' d' Z' i).eqSymm)

#print axioms changed_weight
#print axioms changed_body
#print axioms change_row_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
