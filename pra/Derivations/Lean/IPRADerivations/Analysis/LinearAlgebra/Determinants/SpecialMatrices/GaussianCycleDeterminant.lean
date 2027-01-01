import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant
import IPRADerivations.Core.Chain
import IPRADerivations.Core.InductTactics

/-! # Determinant of a cyclic column shift

Suppose each column before the last is the next basis vector
and the last column is the first basis vector. Transposition
identifies this table with the row selector that moves the first
row to the end. Its determinant is the cofactor sign. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.GaussianCycleDeterminant

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_symm)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLaplace (unitSign subst_unitSign)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant (subst_selector)
open private selector selector_last selector_other selector_det from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m i j : PTm n}

def cycleRow (A m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ delta (Syn.shift i) (succ (var 0)))

def cycle (A m : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
    cell (Syn.shift A) (var 0) (Syn.shift m) ≐ delta (var 0) zero ⋏
    cycleRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst cycleRow [subst_cell,subst_delta]
ipra_subst cycle [subst_cycleRow,subst_cell,subst_delta]

theorem cycle_at (h : Γ ⊢[PRAAx] cycle A m) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] cell A i m ≐ delta i zero ⋏ cycleRow A m i := by
  ipra_elim h at i with [hi] using [cycle,subst_cycleRow,subst_cell,subst_delta]

theorem cycle_step (h : Γ ⊢[PRAAx] cycle A m) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell A i j ≐ delta i (succ j) := by
  have e := (cycle_at h hi).andE₂
  ipra_elim e at j with [hj] using [cycleRow,subst_cell,subst_delta]

private theorem entry_eq (h : Γ ⊢[PRAAx] cycle A m) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (transpose A (succ m) (succ m)) i j ≐ cell (selector m) i j := by
  refine (transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [lt,eq] with [h,hj]
  · exact ipra_chain [cycle_step h hj lt,delta_symm _ _,← selector_other _ _ _ lt hj]
  · ipra_rw [eq] using [subst_cell]
    exact ipra_chain [(cycle_at h hj).andE₁,delta_symm _ _,← selector_last _ _ hj]

theorem determinant (h : Γ ⊢[PRAAx] cycle A m) :
    Γ ⊢[PRAAx] scalarDet A (succ m) ≐ unitSign m := by
  have sign := selector_det (Γ := Γ) m
  ipra_rw [add_zero] at sign using [subst_unitSign]
  refine ipra_chain [← scalar_det_transpose A (succ m),scalar_det_congr _ _ _ ?_,sign]
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [h] using [subst_cycle,subst_valueEqual,subst_cell,
    subst_transpose,subst_selector]
  exact value_equal_of_code (entry_eq h hi hj)

#print axioms subst_cycleRow
#print axioms subst_cycle
#print axioms cycle_at
#print axioms cycle_step
#print axioms determinant

end LeanProofs.IPRA.Analysis.GaussianCycleDeterminant
