import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramGrid
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionOnto
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularIdentity

/-! # Projection onto the coefficient columns of a flag

For each increasing filling, expand the product of its minors with
the same radix. A column is a coefficient vector across all fillings.
The largest degree may depend on the row, so pad to a common width.
Taking the projection uses no choice of independent generators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalFiberVandermonde (table_shape)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (subst_shape)
open SpreadMatrixTrace (same)
open SpreadProjectionPairing (orthogonal)
open SpreadProjectorSize (onto subst_onto)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable listHorizon subst_listHorizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} (D d : PTm n)

def flagDegree :=
  listHorizon (increasingPolynomials D d) (diagramRadix D d) d (retainedFillingCount D d)

def flagTable :=
  coefficientTable (increasingPolynomials D d) (diagramRadix D d) d (retainedFillingCount D d)
    (flagDegree D d)

def flagProjection :=
  onto (flagTable D d) (retainedFillingCount D d) (succ (flagDegree D d))

ipra_subst [flagDegree,flagTable,flagProjection]

theorem flag_shape :
    Γ ⊢[PRAAx] GaussianRationalRowElimination.shape (flagTable D d) (retainedFillingCount D d) (succ (flagDegree D d)) := by
  unfold flagTable coefficientTable
  exact table_shape _ _ _ _

theorem flag_orthogonal :
    Γ ⊢[PRAAx] orthogonal (flagProjection D d) (retainedFillingCount D d) :=
  SpreadProjectionPairing.of_onto _ _ _ (flag_shape D d)

theorem flag_fixes (B k : PTm n) :
    let m := retainedFillingCount D d
    let V := rightMap (flagTable D d) B m (succ (flagDegree D d)) k
    Γ ⊢[PRAAx] same (rightMap (flagProjection D d) V m m k) V m k :=
  SpreadNeighborTraceReduction.preserves B k (flag_shape D d)

/-- Relabelling the cells changes the polynomials but preserves the
number of coordinates, including for an empty diagram. -/
theorem labelled_table_shape (g : PTm 2) (E M y : PTm n) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] GaussianRationalRowElimination.shape (flagTable L d) (retainedFillingCount D d) (succ (flagDegree L d)) := by
  intro L
  have h := flag_shape (Γ := Γ) L d
  ipra_rw [labelled_count g D E d M y] at h using [subst_shape]
  exact h

#print axioms flag_shape
#print axioms flag_orthogonal
#print axioms flag_fixes
#print axioms labelled_table_shape

end LeanProofs.IPRA.Analysis.GaussianFillingAction
