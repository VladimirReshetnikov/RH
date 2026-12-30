import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSynthesisSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowAction

/-! # Tables indexed by a common list of matrices

The table for coordinate i collects row i of every matrix
in order. A common upper bound M on the widths lets the same
list parameter serve matrices of several different widths. -/

set_option autoImplicit false
set_option maxHeartbeats 1970000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N M i j t m : PTm n}

def schedule (N M y : PTm n) := pairT N (pairT M y)

ipra_subst schedule [subst_pairT]

def count : PTm 2 := fstT (var 1)

def units : PTm 2 := table scalarOne one (fstT (var 1)) zero

private def sliceBody (F : PTm 2) : PTm 3 :=
  cell (inst2 F (var 0) (sndT (var 2))) (fstT (var 2)) (var 1)

def slices (F : PTm 2) : PTm 2 :=
  let p := sndT (var 1)
  table (sliceBody F) (fstT (var 1)) (fstT p) (pairT (var 0) (sndT p))

theorem count_at (i N M y : PTm n) :
    Γ ⊢[PRAAx] inst2 count i (schedule N M y) ≐ N := by
  ipra_eval! [count,schedule]

theorem scheduled_lengths (s N M y : PTm n) :
    Γ ⊢[PRAAx] lengths count s (schedule N M y) N := by
  unfold lengths
  ipra_enter [_hi] using [subst_inst2,subst_schedule]
  exact le_congr (count_at _ _ _ _).eqSymm (.eqRefl _) (le_refl _)

theorem units_at (i M y : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (inst2 units i (schedule N M y)) zero t ≐ scalarOne := by
  have e : Γ ⊢[PRAAx] inst2 units i (schedule N M y) ≐ table scalarOne one N zero := by
    ipra_eval! [units,schedule,subst_table]
  refine (cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans ?_
  ipra_table (zero_lt_succ zero) ht [subst_scalarOne]

theorem slices_at (F : PTm 2) (i y : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (inst2 (slices F) i (schedule N M y)) t j ≐ cell (inst2 F t y) i j := by
  have e : Γ ⊢[PRAAx] inst2 (slices F) i (schedule N M y) ≐
      table (sliceBody F) N M (pairT i y) := by
    ipra_eval! [slices,schedule,subst_table,subst_pairT]
  refine (cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans ?_
  ipra_table ht hj [sliceBody,subst_cell,subst_inst2]

theorem slice_row (F : PTm 2) (i y : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] matEq (nextRow (inst2 (slices F) i (schedule N M y)) t m)
      (nextRow (inst2 F t y) i m) one m := by
  unfold matEq matEqRow
  ipra_enter [ha,hj] with [ht,hm] using
    [subst_nextRow,subst_inst2,subst_schedule,subst_cell,subst_rationalEq]
  ipra_rw [Order.eq_zero_of_lt_one ha] using [subst_cell,subst_rationalEq]
  exact rationalEq_of_eq ((nextRow_entry _ _ hj).eqTrans
    ((slices_at F _ _ ht (lt_of_lt_of_le hj hm)).eqTrans (nextRow_entry _ _ hj).eqSymm))

#print axioms count_at
#print axioms scheduled_lengths
#print axioms units_at
#print axioms slices_at
#print axioms slice_row

end LeanProofs.IPRA.Analysis.RationalRowProducts
