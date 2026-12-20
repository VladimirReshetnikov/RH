import IPRADerivations.Algebra.FiniteAlgebra.ResidueRowLayout
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.RationalTableRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowProduct

/-!
# The ordered residue minor at any chosen row and column

Move the deleted row to the end and then take the original last-row
minor. Its packed table is exactly the ordered deletion from the
original rows and columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueOrderedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_lookup tables_equal)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable minorBody minor_lookup)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot slot_bound)
open HeckeColengthResidueRowMovement (moveResidueRow)
open HeckeColengthResidueRowLayout (moved_residue_other_row)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def deletionCellBody : PTm 3 :=
  let x := var 2
  cell (fstT x) (slot (fstT (sndT x)) (var 0)) (slot (sndT (sndT x)) (var 1))

/-- Delete one row and one column in the original order. -/
def orderedResidueMinor (A m p c : PTm k) : PTm k :=
  table deletionCellBody m m (pairT A (pairT p c))

ipra_subst orderedResidueMinor [subst_table, subst_pairT]

/-- Read a live cell of that exact packed deletion table. -/
theorem ordered_residue_minor_cell_at (A m p c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (orderedResidueMinor A m p c) i j ≐ cell A (slot p i) (slot c j) := by
  refine (table_lookup deletionCellBody m m (pairT A (pairT p c)) i j hi hj).eqTrans ?_
  ipra_eval [deletionCellBody, subst_cell, subst_slot]

private theorem tables_eq_of_cells (f g : PTm 3) (m x y : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        cell (Syn.shift (Syn.shift (table f m m x))) (var 1) (var 0) ≐
          cell (Syn.shift (Syn.shift (table g m m y))) (var 1) (var 0)))) :
    Γ ⊢[PRAAx] table f m m x ≐ table g m m y := by
  exact tables_equal f g m m x y h

/-- Taking the existing last-row minor after moving a prescribed row
gives the actual ordered row-and-column deletion table. -/
theorem moved_residue_minor_is_ordered (A m p c : PTm k) (hp : Γ ⊢[PRAAx] lt p (succ m)) :
    Γ ⊢[PRAAx] minorTable (moveResidueRow A (succ m) p (monus m p)) m c ≐ orderedResidueMinor A m p c := by
  refine tables_eq_of_cells minorBody deletionCellBody m
    (pairT (moveResidueRow A (succ m) p (monus m p)) c) (pairT A (pairT p c)) ?_
  ipra_enter [hi, hj] with [hp] using [subst_table, subst_cell, HeckeColengthResidueRowMovement.subst_moveResidueRow]
  let A' := Syn.shift (Syn.shift A)
  let c' := Syn.shift (Syn.shift c)
  let p' := Syn.shift (Syn.shift p)
  let m' := Syn.shift (Syn.shift m)
  refine (minor_lookup (moveResidueRow A' (succ m') p' (monus m' p')) m' c' (var 1) (var 0) hi hj).eqTrans ?_
  exact (moved_residue_other_row A' m' p' _ _ hp hi (slot_bound m' c' (var 0) hj)).eqTrans
    (ordered_residue_minor_cell_at A' m' p' c' _ _ hi hj).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueOrderedMinor
