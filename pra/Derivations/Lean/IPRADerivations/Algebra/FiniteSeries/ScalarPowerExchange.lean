import IPRADerivations.Algebra.FiniteSeries.TwistedBlocks
import IPRADerivations.Algebra.FiniteSeries.FoldExchange
import IPRADerivations.Algebra.FiniteSeries.SumTranspose
import IPRADerivations.Algebra.FiniteSeries.TraceAtOne

/-! # Exchanging a scalar sum with a sum of powers

If c(i) is the sum of the entries in row i, weighting c(i) by W^i
and summing gives the sum of the separately weighted columns.
The row and column programs need agree only on the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarPowerSum (c : PTm 2) (q F R S W m x : PTm n) :=
  coeffSum (scalarPowerBody c) q F m (productData q F R S W x)
omit [Coefficients] in
ipra_subst scalarPowerSum [subst_coeffSum,subst_productData]

def scalarPowerColumn (g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  scalarPowerSum g (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (fstT (sndT c)) (pairT (var 0) (sndT (sndT c)))

theorem scalar_power_column_at (g : PTm 2) (q F R S W m z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalarPowerColumn g) j (productData q F R S W (pairT m z)) ≐
      scalarPowerSum g q F R S W m (pairT j z) := by
  ipra_eval [scalarPowerColumn,productData,subst_scalarPowerSum,subst_pairT]

/-- Move the column index from the parameter of a double fold into the scalar program. -/
private def scalarPowerCell (g : PTm 2) : PTm 2 :=
  let t := sndT (var 1)
  let x := sndT t
  inst2 g (var 0) (pairT (fstT t)
    (pairT (fstT x) (pairT (fstT (var 1)) (sndT x))))

omit [Coefficients] in
private theorem scalar_power_cell_at (g : PTm 2) (q F R S W z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalarPowerCell g) i (pairT j (productData q F R S W z)) ≐
      inst2 g i (productData q F R S W (pairT j z)) := by
  unfold productData
  ipra_eval! [scalarPowerCell,subst_inst2,subst_pairT]

private theorem scalar_power_columns (g : PTm 2) (q F R S W m k z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] doubleFold (transposeBody (scalarPowerCell (scalarPowerBody g))) q F m k (productData q F R S W z) ≐
      coeffSum (scalarPowerColumn g) q F k (productData q F R S W (pairT m z)) := by
  refine (fold_exchange _ (scalarPowerCell (scalarPowerBody g)) q F m k _ (productData q F R S W z) hq ?_).eqTrans ?_
  · ipra_enter [_hi,_hj]
    exact transpose_at _ _ _ _
  unfold doubleFold
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_doubleFoldData,subst_productData,subst_pairT]
  refine (double_fold_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_power_column_at _ _ _ _ _ _ _ _ _).eqSymm)
  unfold scalarPowerSum
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_productData,subst_pairT]
  exact scalar_power_cell_at _ _ _ _ _ _ _ _ _

theorem scalar_power_exchange [ModularCoefficients] (c f g : PTm 2) (q F R S W m k x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 c (var 0) (Syn.shift x) ≐ ap2 (sumF f) (Syn.shift k) (pairT (var 0) (Syn.shift y))))
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        inst2 f (var 0) (pairT (var 1) (Syn.shift (Syn.shift y))) ≐
        inst2 g (var 1) (pairT (var 0) (Syn.shift (Syn.shift z)))))) :
    Γ ⊢[PRAAx] scalarPowerSum c q F R S W m x ≐
      coeffSum (scalarPowerColumn g) q F k (productData q F R S W (pairT m z)) := by
  refine Prf.eqTrans ?_ (scalar_power_columns g q F R S W m k z hq)
  unfold scalarPowerSum doubleFold
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_productData,subst_doubleFoldData]
  have row := (cells.allOpen.wk.impE hi).allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at row
  ipra_rw [scalar_power_body_at,rows.allOpen.wk.impE hi,double_fold_at] using [subst_coeffScale]
  refine Prf.eqSymm (fold_scalar_multiples _ f _ _ _ _ _ _ hq ?_)
  ipra_enter [hj] using [subst_productData,subst_pairT,subst_coeffPower]
  ipra_rw [transpose_at,scalar_power_cell_at,scalar_power_body_at,row.wk.impE hj] using [subst_coeffScale]

#print axioms subst_scalarPowerSum
#print axioms scalar_power_column_at
#print axioms scalar_power_exchange

end LeanProofs.IPRA.Algebra.FiniteSeries
