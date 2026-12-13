import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCodePivots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixWidth

/-! Extract the extents and diagram radices from the same records as the pivots. These quantities determine a common digit width before the direction matrices are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open TerminalSourceFamilyTable (horizon subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceRawFibreMarking (subst_rawFibreMarking)
open TerminalBorderingColumns (subst_columnCount)
open TerminalDiagramRadix (subst_diagramRadix)
open SourceCoefficientReductionInverseCap (subst_markedHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleExtent (R s : PTm n) := (tupleFamily R s).extent
ipra_subst tupleExtent [tupleFamily,Family.extent,Family.horizon,Family.marking,Family.count,
  Family.members,Family.size,subst_markedHorizon,subst_profile,subst_columnCount,subst_length,
  subst_familyAt,subst_rawFibreMarking,subst_entry]

def tupleRadix (R s : PTm n) := (tupleFamily R s).radix
ipra_subst tupleRadix [tupleFamily,Family.radix,Family.count,subst_diagramRadix,subst_columnCount,
  subst_profile,subst_entry]

def tupleExtents (R Q : PTm n) := sequence (tupleExtent (var 1) (var 0)) Q R
def tupleRadices (R Q : PTm n) := sequence (tupleRadix (var 1) (var 0)) Q R
ipra_subst tupleExtents
ipra_subst tupleRadices

def tupleWidth (R m N Q : PTm n) := radixWidth (tupleExtents R Q) (tupleRadices R Q) m N Q
ipra_subst tupleWidth

theorem tuple_extent_at (R Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (tupleExtents R Q) s ≐ (tupleFamily R s).extent := by
  refine (sequence_decode _ hs).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ tupleExtent R s
  ipra_eval [subst_tupleExtent]

theorem tuple_radix_at (R Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (tupleRadices R Q) s ≐ (tupleFamily R s).radix := by
  refine (sequence_decode _ hs).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ tupleRadix R s
  ipra_eval [subst_tupleRadix]

#print axioms tuple_extent_at
#print axioms tuple_radix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
