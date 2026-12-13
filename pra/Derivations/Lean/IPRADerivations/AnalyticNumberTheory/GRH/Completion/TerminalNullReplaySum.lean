import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowMarked

/-! Use the marked row selectors in a weighted sum of products with height-dependent directions. Every summand is computed at the original prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open TerminalSourceFamilyTable (profile horizon subst_profile subst_horizon)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon subst_markedHorizon subst_markedTable)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transportData (p F S H W A D P U d L : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT W A) (pairT (pairT D P) (pairT U (pairT d L))))
ipra_subst transportData

def transportTerm (p F S H W D P U d L i : PTm n) :=
  variableDirectionProduct p F S H W (entry (diagramPolynomials D P d L) i)
    (markedSourceRows D P U d i) d
ipra_subst transportTerm

def transportBody : PTm 2 :=
  let z := fstT (var 1)
  let y := sndT (var 1)
  let r := fstT (sndT y)
  let t := sndT (sndT y)
  transportTerm (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z))
    (fstT (fstT y)) (fstT r) (sndT r) (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0)

def transportSum (p F S H W A D P U d L : PTm n) :=
  weightedVector rowProductWeight transportBody (pw p (succ H)) F L (transportData p F S H W A D P U d L)
ipra_subst transportSum

theorem transport_weight (p F S H W A D P U d L i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowProductWeight i (transportData p F S H W A D P U d L) ≐ entry A i := by
  ipra_eval [rowProductWeight,transportData,subst_entry]

theorem transport_body (p F S H W A D P U d L i : PTm n) :
    Γ ⊢[PRAAx] inst2 transportBody i (transportData p F S H W A D P U d L) ≐
      transportTerm p F S H W D P U d L i := by
  ipra_eval [transportBody,transportData,subst_transportTerm]

#print axioms transport_weight
#print axioms transport_body

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
