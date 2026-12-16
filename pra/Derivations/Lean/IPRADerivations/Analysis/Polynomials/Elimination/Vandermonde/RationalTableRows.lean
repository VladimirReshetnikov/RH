import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Foundations.SequenceEntries

/-! # Equality of constructed table rows from their cells -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_rows_equal (f g : PTm 3) (a b N x y r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r a) (hs : Γ ⊢[PRAAx] lt s b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (entry (table f a N x) r)) (var 0) ≐
      entry (Syn.shift (entry (table g b N y) s)) (var 0))) :
    Γ ⊢[PRAAx] entry (table f a N x) r ≐ entry (table g b N y) s := by
  have left := table_row f a N x r hr
  have right := table_row g b N y s hs
  refine left.eqTrans ((sequence_eq_of_entries _ _ _ _ _ ?_).eqTrans right.eqSymm)
  ipra_enter [hi]
  simpa only [Syn.shift,subst_row,row,Foundations.MasterCertificate.subst_sequence,subst_pairT] using
    (entry_congr left.shift.wk.eqSymm (.eqRefl _)).eqTrans
      ((h.allOpen.wk.impE hi).eqTrans (entry_congr right.shift.wk (.eqRefl _)))

/-! ## Tables with equal cells -/

/-- Two rows built by the same cell program from two data terms are the same code if the program
gives equal cells below the row length. The cell hypothesis is a derivation under the column
binder. -/
theorem row_congr_cells (f : PTm 3) (b x y r : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Syn.subst ![Syn.shift r, var 0, Syn.shift x] f ≐ Syn.subst ![Syn.shift r, var 0, Syn.shift y] f)) :
    Γ ⊢[PRAAx] row f b x r ≐ row f b y r := by
  refine sequence_congr_bounded (rowBody f) (rowBody f) b (pairT r x) (pairT r y) (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT]
  exact (row_body_at f _ _ (var 0)).eqTrans ((Prf.impE h.allOpen.wk Prf.hyp0).eqTrans (row_body_at f _ _ (var 0)).eqSymm)

/-- Two tables built by the same cell program from two data terms are the same code if their rows
are. The row hypothesis is a derivation under the row binder. -/
theorem table_congr_rows (f : PTm 3) (a b x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      row f (Syn.shift b) (Syn.shift x) (var 0) ≐ row f (Syn.shift b) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] table f a b x ≐ table f a b y := by
  refine sequence_congr_bounded (tableBody f) (tableBody f) a (pairT b x) (pairT b y) (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT]
  exact (table_body_at f _ _ (var 0)).eqTrans ((Prf.impE h.allOpen.wk Prf.hyp0).eqTrans (table_body_at f _ _ (var 0)).eqSymm)

/-! ## Square arrays with equal cells -/

/-- Row `r` of `E` and of `E'` have equal cells in the first `m` columns. -/
def rowCellsEqual (E E' m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift E) (Syn.shift r) (var 0) ≐ cell (Syn.shift E') (Syn.shift r) (var 0))

/-- `E` and `E'` have equal cells in the first `m` rows and columns. -/
def cellsEqual (E E' m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rowCellsEqual (Syn.shift E) (Syn.shift E') (Syn.shift m) (var 0))

ipra_subst rowCellsEqual [subst_up_shift']
ipra_subst cellsEqual [subst_up_shift']

theorem cells_equal_at (E E' m r j : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell E r j ≐ cell E' r j := by
  have rowEq : Γ ⊢[PRAAx] rowCellsEqual E E' m r := by ipra_elim h at r with [hr] using [cellsEqual]
  ipra_elim rowEq at j with [hj] using [rowCellsEqual]

theorem tables_equal (f g : PTm 3) (m k x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        GaussianPolynomialDeterminantTerms.cell (Syn.shift (Syn.shift (table f m k x))) (var 1) (var 0) ≐
        GaussianPolynomialDeterminantTerms.cell (Syn.shift (Syn.shift (table g m k y))) (var 1) (var 0)))) :
    Γ ⊢[PRAAx] table f m k x ≐ table g m k y := by
  refine sequence_eq_of_entries (tableBody f) (tableBody g) m (pairT k x) (pairT k y) ?_
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
    entry (Syn.shift (table f m k x)) (var 0) ≐ entry (Syn.shift (table g m k y)) (var 0))
  ipra_enter [hi] using [subst_table]
  refine table_rows_equal _ _ _ _ _ _ _ _ _ hi hi ?_
  simpa only [GaussianPolynomialDeterminantTerms.cell,Syn.shift,subst_table,subst_entry,
    Syn.subst_var] using! (h.allOpen.wk.impE hi)

#print axioms tables_equal

#print axioms table_rows_equal

end LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
