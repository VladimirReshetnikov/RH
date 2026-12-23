import IPRADerivations.Algebra.FiniteSeries.ScalarPowerCalculus

/-! # Testing reconstruction by a row of powers

A column is a scalar program in the row index. Given an eigenvalue D
for the power row, a linear combination of columns has power sum equal
to D times the power sum of the combining coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {f r : PTm 2} {q F R S W m k x y j d u : PTm n}

/-- The column index is the first component of the parameter of f. -/
def weightedCell (f r : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let xy := sndT (var 1)
  inst2 r j (sndT xy) * inst2 f (var 0) (pairT j (fstT xy))

theorem weighted_cell_at (f r : PTm 2) (x y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedCell f r) i (pairT j (pairT x y)) ≐
      inst2 r j y * inst2 f i (pairT j x) := by
  ipra_eval! [weightedCell,subst_inst2,subst_pairT]

def columnSum (f r : PTm 2) : PTm 2 :=
  let k := fstT (var 1)
  let xy := sndT (var 1)
  ap2 (sumF (transposeBody (weightedCell f r))) k (pairT (var 0) xy)

theorem column_sum_at (f r : PTm 2) (k x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSum f r) i (pairT k (pairT x y)) ≐
      ap2 (sumF (transposeBody (weightedCell f r))) k (pairT i (pairT x y)) := by
  ipra_eval [columnSum,subst_ap2]

theorem column_term_at (f r : PTm 2) (x y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (transposeBody (weightedCell f r)) j (pairT i (pairT x y)) ≐
      inst2 r j y * inst2 f i (pairT j x) :=
  (transpose_at _ _ _ _).eqTrans (weighted_cell_at _ _ _ _ _ _)

variable [Coefficients]

theorem weighted_power_column (r : PTm 2) (y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eig : Γ ⊢[PRAAx] scalarPowerSum f q F R S W m (pairT j x) ≐
      coeffScale q F d (coeffPower q F R S W j)) :
    Γ ⊢[PRAAx] coeffScale q F d (inst2 (scalarPowerBody r) j (productData q F R S W y)) ≐
      inst2 (scalarPowerColumn (weightedCell f r)) j
        (productData q F R S W (pairT m (pairT x y))) := by
  refine (scalar_right_congr _ _ _ (scalar_power_body_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ((scale_scalar_congr _ _ _ (mul_comm d _)).eqTrans ?_)
  refine (scale_mul _ _ _ _ _ hq).eqSymm.eqTrans ((scalar_right_congr _ _ _ eig.eqSymm).eqTrans ?_)
  refine Prf.eqTrans ?_ (scalar_power_column_at _ _ _ _ _ _ _ _ _).eqSymm
  apply scalar_power_scale _ _ _ _ hq
  ipra_enter [_hi] using [subst_pairT,subst_inst2]
  exact (weighted_cell_at _ _ _ _ _ _).eqSymm

variable [ModularCoefficients]

theorem column_power_sum (r : PTm 2) (y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eig : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      scalarPowerSum f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift W) (Syn.shift m) (pairT (var 0) (Syn.shift x)) ≐
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift d)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift W) (var 0)))) :
    Γ ⊢[PRAAx] scalarPowerSum (columnSum f r) q F R S W m (pairT k (pairT x y)) ≐
      coeffScale q F d (scalarPowerSum r q F R S W k y) := by
  refine (scalar_power_exchange _ (transposeBody (weightedCell f r)) (weightedCell f r)
    q F R S W m k _ (pairT x y) (pairT x y) hq ?_ ?_).eqTrans ?_
  · ipra_enter [_hi] using [subst_pairT]
    exact column_sum_at _ _ _ _ _ _
  · ipra_enter [_hi,_hj]
    exact transpose_at _ _ _ _
  refine (fold_scale _ _ _ _ _ _ _ _ hq ?_).eqSymm
  ipra_enter [hj] with [hq] using [subst_productData,subst_pairT]
  exact weighted_power_column _ _ hq (eig.allOpen.wk.impE hj)

#print axioms weighted_cell_at
#print axioms column_sum_at
#print axioms column_term_at
#print axioms weighted_power_column
#print axioms column_power_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
