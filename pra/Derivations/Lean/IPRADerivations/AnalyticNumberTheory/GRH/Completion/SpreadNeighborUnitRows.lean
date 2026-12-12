import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFirstUnits

/-! Replace the first M rows of a matrix by coordinate rows.
This leaves the trailing determinant unchanged, and preserves
the vanishing of both off-diagonal blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open SpreadNeighborPadding (block subst_block subst_mixed mixed_at flag_off)
open SpreadNeighborPartMatrix (table subst_table at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X A M N i j : PTm n}

def frontBody : PTm 2 :=
  let i := fstT (var 1)
  let z := sndT (var 1)
  sel (eqb (monus (succ i) (sndT z)) zero) (delta i (var 0)) (cell (fstT z) i (var 0))

def front (X M N : PTm n) := table frontBody N (pairT X M)

ipra_subst front [subst_table]

theorem read_front (X M : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (front X M N) i j ≐ sel (eqb (monus (succ i) M) zero) (delta i j) (cell X i j) := by
  refine (at_cell frontBody _ hi hj).eqTrans ?_
  ipra_eval [frontBody,sel,subst_cell,subst_delta]

theorem before (X : PTm n) (h : Γ ⊢[PRAAx] le M N) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] cell (front X M N) i j ≐ delta i j :=
  (read_front X M (le_trans hi h) hj).eqTrans (sel_one (eqb_of_eq hi))

theorem after (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le M i) : Γ ⊢[PRAAx] cell (front X M N) i j ≐ cell X i j :=
  (read_front X M hi hj).eqTrans (sel_zero (flag_off e))

theorem unit_front (X : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] units (front X M N) M N := by
  ipra_enter [hi,hj] with [h] using [subst_front,subst_cell,subst_delta]
  exact before _ h hi hj

theorem front_block (h : Γ ⊢[PRAAx] le M N) (b : Γ ⊢[PRAAx] block X A M N) :
    Γ ⊢[PRAAx] block (front X M N) (front X M N) M N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] using [subst_cell,subst_front]
    exact .eqRefl _
  · ipra_enter [hi,hj,e] with [h,b] using [subst_block,subst_front,subst_mixed]
    exact .andI ((before _ h hi hj).eqTrans
      (delta_unequal _ _ (Common.ne_of_lt (lt_of_lt_of_le hi e))))
      ((after _ hj (le_trans hi h) e).eqTrans (mixed_at b hi hj e).andE₂)

theorem offset_lt (h : Γ ⊢[PRAAx] le M N) (hi : Γ ⊢[PRAAx] lt i (monus N M)) :
    Γ ⊢[PRAAx] lt (M+i) N :=
  lt_congr (.eqRefl _) (eq_add_of_le h).eqSymm (by ipra_le sl hi)

theorem front_det (X : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] scalarDet (front X M N) N ≐ trailing X M N := by
  refine (remove (unit_front X h) h).eqTrans ?_
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h] using [subst_front,subst_crop,subst_cell,subst_valueEqual]
  have a := le_trans hi (Common.monus_le_self _ _)
  have b := le_trans hj (Common.monus_le_self _ _)
  exact value_equal_of_code ((read _ _ a b).eqTrans
    ((after _ (offset_lt h hi) (offset_lt h hj) (le_add_right _ _)).eqTrans (read _ _ a b).eqSymm))

#print axioms front_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
