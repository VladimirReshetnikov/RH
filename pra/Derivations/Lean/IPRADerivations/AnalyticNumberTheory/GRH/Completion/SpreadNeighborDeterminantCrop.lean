import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddedDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant

/-! A principal suffix is read with both coordinates shifted
by the same amount. Removing one more coordinate agrees with
the smaller table used by the first-block expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open TerminalFirstBlockDeterminant (tailTable tail_lookup subst_tailTable)
open SpreadNeighborPartMatrix (table subst_table at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N i j : PTm n}

def cropBody : PTm 2 :=
  let z := sndT (var 1)
  let a := fstT z
  cell (sndT z) (a+fstT (var 1)) (a+var 0)

def crop (X a N : PTm n) := table cropBody N (pairT a X)

def trailing (X a N : PTm n) := scalarDet (crop X a N) (monus N a)

ipra_subst crop [subst_table]
ipra_subst trailing [subst_crop,GaussianScalarDeterminant.subst_scalarDet]

theorem read (X a : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (crop X a N) i j ≐ cell X (a+i) (a+j) := by
  refine (at_cell cropBody _ hi hj).eqTrans ?_
  ipra_eval [cropBody,subst_cell]

theorem uncut (X N : PTm n) : Γ ⊢[PRAAx] scalarDet X N ≐ trailing X zero N := by
  unfold trailing
  ipra_rw [monus_zero] using [GaussianScalarDeterminant.subst_scalarDet]
  apply scalar_det_congr
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_crop]
  exact value_equal_of_code ((read _ zero hi hj).eqTrans
    (cell_congr (.eqRefl _) (zero_add _) (zero_add _))).eqSymm

theorem suffix (X a : PTm n) (h : Γ ⊢[PRAAx] le (succ M) N) :
    Γ ⊢[PRAAx] scalarDet (tailTable (crop X a N) M) M ≐ scalarDet (crop X (succ a) N) M := by
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h] using [subst_valueEqual,subst_cell,subst_tailTable,subst_crop]
  have u := le_trans hi (le_of_lt h)
  have v := le_trans hj (le_of_lt h)
  have f := le_trans (Common.succ_le_succ hi) h
  have g := le_trans (Common.succ_le_succ hj) h
  exact value_equal_of_code (((tail_lookup _ _ _ _ hi hj).eqTrans (read _ _ f g)).eqTrans
    ((cell_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)).eqTrans (read _ _ u v).eqSymm))

#print axioms suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
