import IPRADerivations.Foundations.Table
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.SpecializeTactic

/-! # Entrywise equality of rectangular table codes

Generated tables of prescribed dimensions agree exactly when their
entries agree. For arbitrary inputs, copy the indicated rectangle to
a new table. This gives a unique representative even if an input has
a different shape or contains unused data. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Analysis.RationalTableExt

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries sequence_ext)
open LeanProofs.IPRA.Foundations.Table (table table_row subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameList (X Y k : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))

def sameCells (X Y h k : PTm n) := Fm.all (lt (var 0) (Syn.shift h) ⟶
  sameList (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) (Syn.shift k))

ipra_subst sameList [Syn.subst_shift,Syn.shift_subst]
ipra_subst sameCells [Syn.subst_shift,Syn.shift_subst]

theorem list_ext (f g : PTm 2) (k x y : PTm n)
    (h : Γ ⊢[PRAAx] sameList (sequence f k x) (sequence g k y) k) :
    Γ ⊢[PRAAx] sequence f k x ≐ sequence g k y :=
  sequence_eq_of_entries f g k x y h

theorem row_ext (f g : PTm 3) (a b x y i : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b)
    (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (table f a b x) i ≐ entry (table g a b y) i := by
  ipra_specialize h at i as e with [hi] using [sameCells]
  exact sequence_ext _ _ b _ _ _ _ (table_row f a b x i hi) (table_row g a b y i hi) e

theorem table_ext (f g : PTm 3) (a b x y : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b) :
    Γ ⊢[PRAAx] table f a b x ≐ table g a b y := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [hi] with [h] using [subst_sameCells,subst_table]
  exact row_ext f g _ _ _ _ _ h hi

#print axioms list_ext
#print axioms row_ext
#print axioms table_ext

end LeanProofs.IPRA.Analysis.RationalTableExt

namespace LeanProofs.IPRA.Foundations.Table

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
export LeanProofs.IPRA.Analysis.RationalTableExt
  (sameList sameCells subst_sameList subst_sameCells list_ext row_ext table_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sameCells_at {A B M N i j : PTm n} (h : Γ ⊢[PRAAx] sameCells A B M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  ipra_specialize h at i as r with [hi] using [sameCells]
  ipra_elim r at j with [hj] using [sameList, cell]

private def coordinateBody : PTm 3 := cell (var 2) (var 0) (var 1)

/-- Copy the rectangle of `b` rows and `N` columns using the total cell decoder. -/
def coordinateTable (B b N : PTm n) : PTm n := table coordinateBody b N B

ipra_subst coordinateTable [subst_table]

/-- Copy the first `N` entries of row `i` into a new sequence. -/
def coordinateRow (B i N : PTm n) : PTm n := row coordinateBody N B i

ipra_subst coordinateRow [subst_row]

/-- Copying a rectangle and then reading a row agrees with copying that row directly. -/
theorem coordinate_row_at (B b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] entry (coordinateTable B b N) i ≐ coordinateRow B i N :=
  table_row coordinateBody b N B i hi

/-- Every in-range entry keeps its original code. -/
theorem coordinate_at (B b N : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (coordinateTable B b N) i j ≐ cell B i j := by
  refine (table_lookup coordinateBody b N B i j hi hj).eqTrans ?_
  simp only [coordinateBody, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

theorem coordinate_shape (B b N : PTm n) :
    Γ ⊢[PRAAx] scalarShape (coordinateTable B b N) b N :=
  table_scalar_shape _ _ _ _

theorem coordinate_congr {A B M N : PTm n} (h : Γ ⊢[PRAAx] sameCells A B M N) :
    Γ ⊢[PRAAx] coordinateTable A M N ≐ coordinateTable B M N := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [h] using [subst_sameCells, subst_coordinateTable, subst_table]
  exact (coordinate_at _ _ _ hi hj).eqTrans
    ((sameCells_at h hi hj).eqTrans (coordinate_at _ _ _ hi hj).eqSymm)

/-- Copying the chosen rectangle discards precisely the information
that cannot be observed by reading cells in that rectangle. -/
theorem coordinate_eq_iff (A B M N : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (coordinateTable A M N ≐ coordinateTable B M N) (sameCells A B M N) := by
  refine .andI ?_ (.impI (coordinate_congr Prf.hyp0))
  ipra_enter [h]
  unfold sameCells sameList
  ipra_enter [hi,hj] with [h] using [subst_coordinateTable]
  exact (coordinate_at _ _ _ hi hj).eqSymm.eqTrans
    ((entry_congr (entry_congr h (.eqRefl _)) (.eqRefl _)).eqTrans (coordinate_at _ _ _ hi hj))

/-- A generated table is already the representative of its rectangle. -/
theorem coordinate_of_table (f : PTm 3) (M N x : PTm n) :
    Γ ⊢[PRAAx] coordinateTable (table f M N x) M N ≐ table f M N x := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] using [subst_coordinateTable, subst_table]
  exact coordinate_at _ _ _ hi hj

theorem coordinate_idempotent (A M N : PTm n) :
    Γ ⊢[PRAAx] coordinateTable (coordinateTable A M N) M N ≐ coordinateTable A M N :=
  coordinate_of_table _ _ _ _

#print axioms coordinate_eq_iff
#print axioms coordinate_of_table
#print axioms coordinate_idempotent

end LeanProofs.IPRA.Foundations.Table
