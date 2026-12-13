import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedFamily

/-! Sum the actual forward products of column determinants over a list of fillings. The weight program reads each entry without reducing it first. -/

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

def rowProductData (p F S H J A R b d : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT J A) (pairT R (pairT b d)))
ipra_subst rowProductData

def rowProductWeight : PTm 2 := entry (sndT (fstT (sndT (var 1)))) (var 0)

def rowProductBody : PTm 2 :=
  let c := fstT (var 1)
  let v := sndT (var 1)
  let r := sndT v
  fillingProduct (fstT (fstT c)) (sndT (fstT c)) (fstT (sndT c)) (sndT (sndT c))
    (fstT (fstT v)) (entry (fstT r) (var 0)) (fstT (sndT r)) (sndT (sndT r))

def rowProducts (p F S H J A R b d N : PTm n) :=
  weightedVector rowProductWeight rowProductBody (pw p (succ H)) F N (rowProductData p F S H J A R b d)
ipra_subst rowProducts

theorem row_product_weight (p F S H J A R b d i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowProductWeight i (rowProductData p F S H J A R b d) ≐ entry A i := by
  ipra_eval [rowProductWeight,rowProductData,subst_entry]

theorem row_product_body (p F S H J A R b d i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowProductBody i (rowProductData p F S H J A R b d) ≐
      fillingProduct p F S H J (entry R i) b d := by
  ipra_eval [rowProductBody,rowProductData,subst_fillingProduct,subst_entry]

#print axioms row_product_weight
#print axioms row_product_body

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
