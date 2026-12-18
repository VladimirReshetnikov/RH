import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisPairedInputs
import IPRADerivations.Foundations.SequenceBounds

/-! # Explicit short inputs for a cell of a source table

All columns with a given colour use the same matrix, whose size is the
number of rows of that colour. Index the table by every possible colour
up to the code of the colour list, so no surjectivity is required. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceBounds (entry_le_code)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count)
open RationalDeterminantFamily (units subst_units regular_units bounded_units)
open RationalEmbeddedLength (identity_entries subst_entries)
open RationalFillingAction (independent small size subst_size)
open RationalFullRankSolver (identity_full subst_fullColumns)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cell_dimension_at)
open SourceCoefficientReductionFibre (fibreSize colourMask)
open TerminalSourceFamilyTable (columns columnColours rowColours subst_columns
  subst_columnColours subst_rowColours)
open FibreLabel (byColour subst_byColour by_colour_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c j m N J r : PTm n}

private def unitBody : PTm 2 :=
  identityMat (count colourMask (fstT (var 1)) (pairT (sndT (var 1)) (var 0)))

def colourUnits (S q : PTm n) :=
  sequence unitBody (succ (columnColours S)) (pairT q (rowColours S))

ipra_subst colourUnits [subst_columnColours,subst_rowColours]

theorem colour_unit (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (byColour S (colourUnits S q)) j ≐ identityMat (size (cellDiagram S q c) j) := by
  have hi : Γ ⊢[PRAAx] lt (entry (columnColours S) j) (succ (columnColours S)) :=
    Order.lt_succ_of_le (entry_le_code _ _)
  refine (by_colour_at _ _ _ hj).eqTrans ((sequence_decode unitBody (x := pairT q (rowColours S)) hi).eqTrans ?_)
  unfold size
  ipra_rw [cell_dimension_at S q c j hj] using [subst_identityMat]
  ipra_eval [unitBody,subst_identityMat,subst_count]

theorem independent_units (S q c : PTm n) :
    Γ ⊢[PRAAx] independent (cellDiagram S q c) (byColour S (colourUnits S q)) (columns S) := by
  unfold independent
  ipra_enter [hj] using [subst_cellDiagram,subst_byColour,subst_colourUnits,subst_columns,subst_size,
    subst_entry,subst_fullColumns]
  ipra_scope j sh Δ shifting [S,q,c]
  ipra_rw [colour_unit S' q' c' j hj] using [subst_fullColumns]
  exact identity_full _

theorem small_units (S q c : PTm n) (h : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] small (cellDiagram S q c) (byColour S (colourUnits S q)) (columns S) J := by
  unfold small
  ipra_enter [hj] with [h] using [subst_cellDiagram,subst_byColour,subst_colourUnits,subst_columns,
    subst_size,subst_entry,subst_entries]
  ipra_scope j sh Δ shifting [S,q,c]
  ipra_rw [colour_unit S' q' c' j hj] using [subst_entries]
  exact identity_entries _ h

def unitClasses (S q r : PTm n) := sequence (var 1) r (colourUnits S q)
def unitFactors (m N r : PTm n) := sequence (var 1) r (units m N)

ipra_subst unitClasses [subst_colourUnits]
ipra_subst unitFactors [subst_units]

theorem short_units (S q c m N r : PTm n) (h : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] shortList S q c (unitClasses S q r) (unitFactors m N r) m N J r := by
  unfold shortList
  ipra_enter [hi] with [h] using [subst_shortClass,subst_unitClasses,subst_unitFactors,subst_entry]
  ipra_scope i sh Δ shifting [S,q,m,N]
  have a : Δ ⊢[PRAAx] entry (unitClasses S' q' (Syn.shift r)) i ≐ colourUnits S' q' :=
    sequence_decode (var 1) (x := colourUnits S' q') hi
  have x : Δ ⊢[PRAAx] entry (unitFactors m' N' (Syn.shift r)) i ≐ units m' N' :=
    sequence_decode (var 1) (x := units m' N') hi
  ipra_rw [a,x] using [subst_shortClass]
  exact .andI (independent_units _ _ _) (.andI (small_units _ _ _ h)
    (.andI (regular_units _ _) (bounded_units _ _ h)))

#print axioms colour_unit
#print axioms short_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
