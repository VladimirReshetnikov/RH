import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds

/-! # A computed bound for the entries of a multiplication table

Sum the heights of the columns of each matrix, then sum over the
matrices. No shape or integrality assumption on the code is needed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalColumnHeight (height subst_height entries_of_le)
open RationalDeterminantFamily (boundedEntries)
open RationalEmbeddedLength (entries column_of_colVec subst_column)
open RationalOrthogonalBasis (colVec subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnTerm : PTm 2 :=
  height (colVec (fstT (var 1)) (sndT (var 1)) (var 0)) (sndT (var 1))

private def matrixTerm : PTm 2 :=
  ap2 (sumF columnTerm) (sndT (var 1))
    (pairT (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

def basisBound (E d : PTm n) := ap2 (sumF matrixTerm) d (pairT E d)

ipra_subst basisBound

private theorem column_le_basis (E : PTm n) {d i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le (height (colVec (entry E i) d j) d) (basisBound E d) := by
  have col : Γ ⊢[PRAAx] inst2 columnTerm j (pairT (entry E i) d) ≐
      height (colVec (entry E i) d j) d := by
    ipra_eval [columnTerm,subst_height,subst_colVec]
  have mat : Γ ⊢[PRAAx] inst2 matrixTerm i (pairT E d) ≐
      ap2 (sumF columnTerm) d (pairT (entry E i) d) := by
    ipra_eval [matrixTerm,subst_entry]
  exact le_trans (le_congr col (.eqRefl _) (term_le_sum columnTerm hj))
    (le_congr mat (.eqRefl _) (term_le_sum matrixTerm hi))

theorem basis_bound (E d : PTm n) : Γ ⊢[PRAAx] boundedEntries E d d (basisBound E d) := by
  unfold boundedEntries entries
  ipra_enter [hi,hj] using [subst_column,subst_entry,subst_basisBound]
  ipra_scope [_,_] sh _
  exact column_of_colVec (entries_of_le (column_le_basis (sh E) hi hj))

#print axioms subst_basisBound
#print axioms basis_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
