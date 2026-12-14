import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.Algebra.FiniteSeries.SingleSlot

/-! # Exchange two finite sums of coefficients over a rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def doubleFoldData (q F k x : PTm n) := pairT (pairT q F) (pairT k x)
omit [Coefficients] in
ipra_subst doubleFoldData

def doubleFoldBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffSum f (fstT a) (sndT a) (fstT b) (pairT (var 0) (sndT b))

theorem double_fold_at (f : PTm 2) (q F k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (doubleFoldBody f) i (doubleFoldData q F k x) ≐
      coeffSum f q F k (pairT i x) := by
  ipra_eval [doubleFoldBody,doubleFoldData,subst_coeffSum]

def doubleFold (f : PTm 2) (q F m k x : PTm n) :=
  coeffSum (doubleFoldBody f) q F m (doubleFoldData q F k x)
omit [Coefficients] in
ipra_subst doubleFold [subst_coeffSum,subst_doubleFoldData]

private theorem add_column (f g : PTm 2) (q F i k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 f (var 0) (pairT (Syn.shift i) (Syn.shift x)) ≐
      inst2 g (Syn.shift i) (pairT (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] doubleFold g q F k (succ i) y ≐
      coeffAdd q F (doubleFold g q F k i y) (coeffSum f q F k (pairT i x)) := by
  refine fold_add (doubleFoldBody g) f (doubleFoldBody g) q F k
    (doubleFoldData q F i y) (pairT i x) (doubleFoldData q F (succ i) y) hq ?_
  ipra_enter [hj] using [subst_doubleFoldData,subst_pairT]
  refine (double_fold_at _ _ _ _ _ _).eqTrans ((coeff_sum_succ _ _ _ _ _).eqTrans ?_)
  exact sum_congr _ _ (double_fold_at _ _ _ _ _ _).eqSymm (row.allOpen.wk.impE hj).eqSymm

theorem fold_exchange (f g : PTm 2) (q F m k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        inst2 f (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))) ≐
        inst2 g (var 1) (pairT (var 0) (Syn.shift (Syn.shift y)))))) :
    Γ ⊢[PRAAx] doubleFold f q F m k x ≐ doubleFold g q F k m y := by
  ipra_induct_upto m using [subst_doubleFold]
  · refine (coeff_sum_zero _ _ _ _).eqTrans (Prf.eqSymm (fold_zero _ _ _ _ _ ?_))
    ipra_enter [_hi] using [subst_doubleFoldData]
    exact (double_fold_at _ _ _ _ _ _).eqTrans (coeff_sum_zero _ _ _ _)
  · ipra_step [ih,hi] with [hq] using [subst_doubleFold]
    ipra_scope i sh Δ shifting [q,F,k,x,y]
    have row := h.allOpen.wk2.impE hi
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ ih (double_fold_at _ _ _ _ _ _)).eqTrans ?_
    exact (add_column f g q' F' i k' x' y' hq row).eqSymm

#print axioms double_fold_at
#print axioms fold_exchange

end LeanProofs.IPRA.Algebra.FiniteSeries
