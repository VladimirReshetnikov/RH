import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.SequenceComposition

/-! # Rectangular tables as sequences of rows

`table f a b x` constructs a table with `a` rows and `b` columns.
The program `f` reads the row, column and parameter in that order.
Use `table_lookup` to recover its result at a bounded pair of indices.

The declarations retain their original namespaces for existing proofs.
New clients can open `LeanProofs.IPRA.Foundations.Table`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry subst_sequence sequence_length sequence_decode)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Analysis.GaussianPolynomialDeterminantTerms

/-- Read a table code at a zero-based row and column. -/
def cell (M r j : PTm n) : PTm n := entry (entry M r) j
ipra_subst cell

end Analysis.GaussianPolynomialDeterminantTerms

namespace Analysis.GaussianRationalFiberVandermonde

open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)

/-- A fixed cell body reads numerical row, column and persistent data. -/
def rowBody (f : PTm 3) : PTm 2 := Syn.subst ![fstT (var 1),var 0,sndT (var 1)] f
def row (f : PTm 3) (b x r : PTm n) : PTm n := sequence (rowBody f) b (pairT r x)
def tableBody (f : PTm 3) : PTm 2 := row f (fstT (var 1)) (sndT (var 1)) (var 0)
def table (f : PTm 3) (a b x : PTm n) : PTm n := sequence (tableBody f) a (pairT b x)

ipra_subst row
ipra_subst table

theorem row_body_at (f : PTm 3) (x r j : PTm n) : Γ ⊢[PRAAx]
    inst2 (rowBody f) j (pairT r x) ≐ Syn.subst ![r,j,x] f := by
  change Γ ⊢[PRAAx] inst2 (inst3 f (fstT (var 1)) (var 0) (sndT (var 1))) j (pairT r x) ≐ inst3 f r j x
  simp only [inst2, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 f (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

theorem row_length (f : PTm 3) (b x r : PTm n) : Γ ⊢[PRAAx] length (row f b x r) ≐ b := sequence_length _ _ _

theorem row_lookup (f : PTm 3) (b x r j : PTm n) (hj : Γ ⊢[PRAAx] lt j b) : Γ ⊢[PRAAx]
    entry (row f b x r) j ≐ Syn.subst ![r,j,x] f :=
  (sequence_decode (rowBody f) hj).eqTrans (row_body_at f x r j)

theorem row_congr (f : PTm 3) {b b' x x' r r' : PTm n}
    (hb : Γ ⊢[PRAAx] b ≐ b') (hx : Γ ⊢[PRAAx] x ≐ x') (hr : Γ ⊢[PRAAx] r ≐ r') : Γ ⊢[PRAAx]
    row f b x r ≐ row f b' x' r' := by
  ipra_congr (row f (var 0) (var 1) (var 2) : PTm 3) with [hb, hx, hr]

theorem table_body_at (f : PTm 3) (b x r : PTm n) : Γ ⊢[PRAAx]
    inst2 (tableBody f) r (pairT b x) ≐ row f b x r := by
  simp only [tableBody,inst2,subst_row,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact row_congr f (fst_pair _ _) (snd_pair _ _) (.eqRefl _)

theorem table_length (f : PTm 3) (a b x : PTm n) : Γ ⊢[PRAAx] length (table f a b x) ≐ a := sequence_length _ _ _

theorem table_row (f : PTm 3) (a b x r : PTm n) (hr : Γ ⊢[PRAAx] lt r a) : Γ ⊢[PRAAx]
    entry (table f a b x) r ≐ row f b x r :=
  (sequence_decode (tableBody f) hr).eqTrans (table_body_at f b x r)

theorem table_row_length (f : PTm 3) (a b x r : PTm n) (hr : Γ ⊢[PRAAx] lt r a) : Γ ⊢[PRAAx]
    length (entry (table f a b x) r) ≐ b := (congrFst (table_row f a b x r hr)).eqTrans (row_length f b x r)

theorem table_lookup (f : PTm 3) (a b x r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r a) (hj : Γ ⊢[PRAAx] lt j b) : Γ ⊢[PRAAx]
    cell (table f a b x) r j ≐ Syn.subst ![r,j,x] f :=
  (entry_congr (table_row f a b x r hr) (.eqRefl _)).eqTrans (row_lookup f b x r j hj)

def scalarShape (T a b : PTm n) : Fm PTm n := (length T ≐ a) ⋏ .all
  (lt (var 0) (Syn.shift a) ⟶ length (entry (Syn.shift T) (var 0)) ≐ Syn.shift b)
ipra_subst scalarShape [Syn.subst_shift, Syn.shift_subst]
theorem table_scalar_shape (f : PTm 3) (a b x : PTm n) : Γ ⊢[PRAAx] scalarShape (table f a b x) a b := by
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hr]
  exact table_row_length f _ _ _ (var 0) hr

#print axioms table_lookup
#print axioms table_scalar_shape

end Analysis.GaussianRationalFiberVandermonde

namespace Foundations.Table

export _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
export _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (rowBody row tableBody table subst_row subst_table row_body_at row_length row_lookup row_congr
   table_body_at table_length table_row table_row_length table_lookup scalarShape subst_scalarShape
   table_scalar_shape)

end Foundations.Table

end LeanProofs.IPRA
