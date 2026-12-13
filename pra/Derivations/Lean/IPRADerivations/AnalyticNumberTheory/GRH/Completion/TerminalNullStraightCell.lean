import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightIndex

/-! Compute both sides of the expansion for one digit of a retained
word. The basis row and the evaluation use the same family record. -/

set_option autoImplicit false
set_option maxHeartbeats 2220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open TerminalFillingProductAction (subst_retainedFillingCount)
open TerminalBorderingColumns (subst_columnCount)
open TerminalSourceFamilyTable (subst_profile)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open TerminalFillingDiagramGrid (subst_increasingPolynomials)
open TerminalDiagramRadix (subst_diagramRadix)
open TerminalFillingPolynomialProduct (subst_fillingPolynomial subst_fillingHorizon)
open TerminalSourceRawFibreMarking (subst_rawFibreMarking)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open SourceCoefficientReductionPivotIdentity (subst_pivotColumns)
open SourceCoefficientReductionCertificate (markedExpansion subst_increasingTable)
open SourceCoefficientReductionExpansionTable (subst_expansionTable)
open SourceCoefficientReductionInverseCap (subst_markedInverse subst_markedHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedCell (p F H J c D X w s : PTm n) :=
  retainedVector (tupleFamily X s) (pw p (succ H)) F (siteWeight p J c s) (digit D w s)
ipra_subst retainedCell [retainedVector,retainedFilling,Family.radix,Family.count,tupleFamily,
  subst_polynomialVector,subst_fillingPolynomial,subst_fillingHorizon,subst_siteWeight,subst_digit,
  subst_increasingPolynomials,subst_diagramRadix,subst_columnCount,subst_profile,subst_entry]

def straightTable (X s : PTm n) := (tupleFamily X s).basisChange
ipra_subst straightTable [Family.basisChange,markedExpansion,Family.pivots,Family.radix,
  Family.size,Family.marking,Family.members,Family.count,tupleFamily,subst_expansionTable,
  subst_increasingTable,subst_markedInverse,subst_markedHorizon,subst_pivotColumns,
  subst_diagramRadix,subst_length,subst_rawFibreMarking,subst_familyAt,subst_retainedFillingCount,
  subst_columnCount,subst_profile,subst_entry]

def straightWeights (q D X w s : PTm n) :=
  basisWeights q (straightTable X s) (digit D w s) (tupleLocalSize X s)
ipra_subst straightWeights [subst_basisWeights,subst_digit,subst_tupleLocalSize]

def straightCell (p F S H m J U Y K A B E N r D X w s : PTm n) :=
  let f := tupleFamily X s
  let V := replayTable p F S H m J U Y K A B E N r s
  transportSum p F S H V (straightWeights (pw p (succ H)) D X w s) f.diagram f.marking
    f.fibres f.count (tupleLocalSize X s)
ipra_subst straightCell [Family.marking,Family.members,Family.count,tupleFamily,subst_transportSum,
  subst_straightWeights,subst_replayTable,subst_rawFibreMarking,subst_familyAt,subst_columnCount,
  subst_profile,subst_tupleLocalSize,subst_entry]

theorem straight_weight_at (q D X w s t : PTm n) (ht : Γ ⊢[PRAAx] lt t (tupleLocalSize X s)) :
    Γ ⊢[PRAAx] entry (straightWeights q D X w s) t ≐
      basisWeight q (GaussianPolynomialDeterminantTerms.cell (straightTable X s) (digit D w s) t) :=
  basis_weight_at _ _ _ _ _ ht

#print axioms straight_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
