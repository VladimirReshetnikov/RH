import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingModel

/-! Index the retained fillings independently of the marked row words.
At each site the retained count supplies the admissible digits. -/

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

def retainedSize (X s : PTm n) := (tupleFamily X s).retained
ipra_subst retainedSize [Family.retained,Family.count,tupleFamily,subst_retainedFillingCount,
  subst_columnCount,subst_profile,subst_entry]

def retainedBase (X Q : PTm n) := succ (ap2 (sumF (retainedSize (var 1) (var 0))) Q X)
ipra_subst retainedBase

theorem retained_base_bound (X Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (retainedSize X s) (retainedBase X Q) := by
  have eq : Γ ⊢[PRAAx] inst2 (retainedSize (var 1) (var 0)) s X ≐ retainedSize X s := by
    ipra_eval [subst_retainedSize]
  exact Order.lt_succ_of_le (le_congr eq (.eqRefl _) (sum_term_le _ (x := X) hs))

def retainedFits (Q D X w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    lt (digit (Syn.shift D) (Syn.shift w) (var 0)) (retainedSize (Syn.shift X) (var 0)))
ipra_subst retainedFits [Syn.subst_shift,Syn.shift_subst,subst_retainedSize,subst_digit]

theorem retained_digit (Q D X w s : PTm n) (fit : Γ ⊢[PRAAx] retainedFits Q D X w)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (digit D w s) (retainedSize X s) := by
  ipra_elim fit at s with [hs] using [retainedFits,subst_digit,subst_retainedSize]

#print axioms retained_base_bound
#print axioms retained_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
