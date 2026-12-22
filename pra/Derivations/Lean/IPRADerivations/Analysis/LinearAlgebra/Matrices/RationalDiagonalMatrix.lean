import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! # A rational diagonal matrix from a list of entries

The row and column selectors use natural-number equality. A diagonal cell
therefore stores the original code of the list entry, even if that code is
not normalized. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDiagonalMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (cell table subst_table)
open RationalFiniteProduct (product subst_product)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalEntry (S i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i j) scalarZero (entry S i)
ipra_subst diagonalEntry [RationalArithmetic.select, subst_scalarZero]

private def diagonalBody : PTm 3 := diagonalEntry (var 2) (var 0) (var 1)

def diagonal (S m : PTm n) : PTm n := table diagonalBody m m S
ipra_subst diagonal [subst_table]

theorem diagonal_cell (S m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal S m) i j ≐ diagonalEntry S i j := by
  ipra_table hi hj [diagonalBody, subst_diagonalEntry]

theorem diagonal_diag (S m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (he : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (diagonal S m) i j ≐ entry S i :=
  (diagonal_cell S m i j hi hj).eqTrans (RationalArithmetic.select_one _ _ _ (eqb_of_eq he))

theorem diagonal_off (S m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (diagonal S m) i j ≐ scalarZero :=
  (diagonal_cell S m i j hi hj).eqTrans (RationalArithmetic.select_zero _ _ _ (eqb_of_ne hne))

def factorBody : PTm 2 := entry (var 1) (var 0)

theorem factor_body_at (S i : PTm n) : inst2 factorBody i S = entry S i := by
  simp only [factorBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

def diagonalProduct (S m : PTm n) : PTm n := product factorBody m S
ipra_subst diagonalProduct [subst_product]

def nonzeroEntries (S m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ nonzero (entry (Syn.shift S) (var 0)))
ipra_subst nonzeroEntries [Syn.subst_shift, Syn.shift_subst]

theorem entry_nonzero (S m i : PTm n) (h : Γ ⊢[PRAAx] nonzeroEntries S m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] nonzero (entry S i) := by
  ipra_elim h at i with [hi] using [nonzeroEntries]

#print axioms diagonal_cell
#print axioms diagonal_diag
#print axioms diagonal_off
#print axioms entry_nonzero

end LeanProofs.IPRA.Analysis.RationalDiagonalMatrix
