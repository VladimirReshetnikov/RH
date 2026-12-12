import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedTrace

/-! Read the last summand of a stored trace matrix by its
actual entries. The same determinant formula applies to the
replicated reference table and to the tail of a marked split. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open SpreadNeighborBlockDeterminant (trailing at_size subst_crop)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X C M N m i j k : PTm n}

def lastRow (X C M m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift X) (Syn.shift M+Syn.shift i) (Syn.shift M+var 0) ≐
      cell (Syn.shift C) (Syn.shift i) (var 0))

def lastBlock (X C M m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lastRow (Syn.shift X) (Syn.shift C) (Syn.shift M) (Syn.shift m) (var 0))

ipra_subst lastRow [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst lastBlock [Syn.subst_shift,Syn.shift_subst,subst_lastRow]

theorem last_at (h : Γ ⊢[PRAAx] lastBlock X C M m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell X (M+i) (M+j) ≐ cell C i j := by
  have a : Γ ⊢[PRAAx] lastRow X C M m i := by ipra_elim h at i with [hi] using [subst_lastRow]
  ipra_elim a at j with [hj] using [subst_cell]

theorem tail (s : Γ ⊢[PRAAx] N ≐ M+m) (h : Γ ⊢[PRAAx] lastBlock X C M m) :
    Γ ⊢[PRAAx] trailing X M N ≐ scalarDet C m := by
  refine (at_size _ (Common.monus_of_eq s)).eqTrans ?_
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h,s] using [subst_lastBlock,subst_cell,subst_crop,subst_valueEqual]
  have a := le_congr (.eqRefl _) s.eqSymm (le_add_left _ _)
  exact value_equal_of_code ((SpreadNeighborBlockDeterminant.read _ _ (le_trans hi a) (le_trans hj a)).eqTrans
    (last_at h hi hj))

theorem tiles_tail (C : PTm n) (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le (m*succ k) N) :
    Γ ⊢[PRAAx] trailing (tiles C m N) (m*k) (m*succ k) ≐ scalarDet C m := by
  apply tail (mul_succ _ _)
  ipra_enter [hi,hj] with [hm,h] using [subst_tiles,subst_cell]
  exact diagonal _ hm h hi hj

#print axioms tiles_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace
