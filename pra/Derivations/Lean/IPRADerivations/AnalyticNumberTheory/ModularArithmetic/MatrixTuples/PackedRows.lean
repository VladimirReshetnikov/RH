import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Rows of a packed residue matrix

A row is encoded as a single column of the transpose. Consequently
right multiplication acts by the transposed matrix on row codes. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d i j A B : PTm n}

def row (p m d A i : PTm n) := column p d (transpose p m d A) i

ipra_subst row [subst_column,subst_transpose]

theorem row_eq (p m d i : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] row p m d A i ≐ row p m d B i := by
  ipra_rw [e] using [subst_row]

theorem row_lt (m d A i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (row p m d A i) (pw p d) := column_lt _ _ _ hp

theorem row_at (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d (row p m d A i) j zero ≐ entry p m A i j :=
  (column_at _ _ hp hj).eqTrans (transpose_at _ hp hj hi)

theorem row_zero (d : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] row p m d zero i ≐ zero := by
  refine ext hp (column_size _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hj] with [hp,hi] using [subst_row,subst_entry]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hc) (zero_le _)] using [subst_entry]
  exact (row_at _ hp hi hj).eqTrans ((coef_zero_word hp _).eqTrans (coef_zero_word hp _).eqSymm)

theorem row_add (d A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] row p m d (add p m d A B) i ≐ add p d one (row p m d A i) (row p m d B i) := by
  unfold row
  ipra_rw [transpose_add m d A B hp] using [subst_column]
  exact column_add _ _ _ hp hi

theorem row_mul (l d A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] row p m d (mul p m l d A B) i ≐ mul p d l one (transpose p l d B) (row p m l A i) := by
  unfold row
  ipra_rw [transpose_mul m l d A B hp] using [subst_column]
  exact column_mul _ _ _ _ hp hi

def agreeRows (p m d A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    row (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift A) (var 0) ≐
    row (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift B) (var 0))

ipra_subst agreeRows [Syn.shift_subst,Syn.subst_shift,subst_row]

theorem agreeRows_at (h : Γ ⊢[PRAAx] agreeRows p m d A B) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] row p m d A i ≐ row p m d B i := by
  unfold agreeRows at h
  ipra_elim h at i with [hi] using [subst_row]

theorem ext_rows (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hb : Γ ⊢[PRAAx] lt B (size p m d))
    (h : Γ ⊢[PRAAx] agreeRows p m d A B) :
    Γ ⊢[PRAAx] A ≐ B := by
  refine ext hp ha hb ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [subst_entry,subst_agreeRows]
  refine (row_at _ hp hi hj).eqSymm.eqTrans (Prf.eqTrans ?_ (row_at _ hp hi hj))
  ipra_rw [agreeRows_at h hi] using [subst_entry]

#print axioms row_add
#print axioms row_mul
#print axioms ext_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
