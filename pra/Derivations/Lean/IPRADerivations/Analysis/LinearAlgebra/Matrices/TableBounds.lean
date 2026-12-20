import IPRADerivations.Foundations.SequenceCaps
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde

/-! # Bounding a rectangular table by a uniform cap

Apply the sequence bound to the rows, then to the entries of each row.
For a signed entry a cap on each part gives the cell bound `pairT cap cap`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TableBounds

open_ipra
open GaussianRationalFiberVandermonde (table table_row row row_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceCaps (sequence_le_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A table row is at most the constant sequence of a cap on its cells. The cell hypothesis is a
derivation under the column binder, about the cell program at the shifted row index. -/
theorem row_le_cap (body : PTm 3) (N x r cap : PTm n)
    (h : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      le (Syn.subst ![Syn.shift r, var 0, Syn.shift x] body) (Syn.shift cap)) :
    Γ ⊢[PRAAx] le (row body N x r) (sequence (var 1) N cap) := by
  refine sequence_le_cap _ N (pairT r x) N cap (le_refl N) ?_
  rw [shift_pairT]
  exact le_congr (row_lookup body (Syn.shift N) (Syn.shift x) (Syn.shift r) (var 0) Prf.hyp0).eqSymm (.eqRefl _) h

/-- A pointwise cap gives a bound on the code of a rectangular table. -/
theorem table_le_cap (body : PTm 3) (R N x cap : PTm n)
    (h : lt (var 0) (Syn.shift (Syn.shift N)) :: (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
      ⊢[PRAAx] le (Syn.subst ![var 1, var 0, Syn.shift (Syn.shift x)] body)
        (Syn.shift (Syn.shift cap))) :
    Γ ⊢[PRAAx] le (table body R N x)
      (sequence (var 1) R (sequence (var 1) N cap)) := by
  refine sequence_le_cap _ R (pairT N x) R _ (le_refl R) ?_
  simpa [table, Syn.shift] using
    le_congr (table_row body (Syn.shift R) (Syn.shift N) (Syn.shift x) (var 0) Prf.hyp0).eqSymm (.eqRefl _)
      (row_le_cap (Γ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) body (Syn.shift N) (Syn.shift x) (var 0)
        (Syn.shift cap) (by simpa [Syn.shift] using h))

/-- An exclusive code bound obtained by replacing both parts of every signed cell by the cap. -/
def signedTableSearchBound (rows cols cap : PTm n) : PTm n :=
  succ (sequence (var 1) rows (sequence (var 1) cols (pairT cap cap)))

ipra_subst signedTableSearchBound [subst_sequence,subst_pairT,ConciseIPRA.PTm.subst_succ]

/-- A rectangular table whose cells are all at most `pairT cap cap` has a code below the bound
that the certificate search uses for a signed witness table of the same shape. The cell hypothesis
is a derivation under the row binder (`var 1`) and the column binder (`var 0`), about the cell
program `body` at these indices. -/
theorem table_lt_signed_bound (body : PTm 3) (R N x cap : PTm n)
    (h : lt (var 0) (Syn.shift (Syn.shift N)) :: (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
      ⊢[PRAAx] le (Syn.subst ![var 1, var 0, Syn.shift (Syn.shift x)] body)
        (Syn.shift (Syn.shift (pairT cap cap)))) :
    Γ ⊢[PRAAx] lt (table body R N x) (signedTableSearchBound R N cap) :=
  Order.lt_succ_of_le (table_le_cap body R N x (pairT cap cap) h)

end LeanProofs.IPRA.Analysis.TableBounds
