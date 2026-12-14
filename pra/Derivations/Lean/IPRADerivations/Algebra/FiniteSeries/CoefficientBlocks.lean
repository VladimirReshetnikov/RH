import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.Core.SumSplit

/-! Splitting and regrouping finite sums of coefficients into consecutive blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold_split (f : PTm 2) (p F x M K : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffSum f p F (M+K) x ≐
      coeffAdd p F (coeffSum f p F M x) (coeffSum (offB f) p F K (pairT M x)) := by
  ipra_induct K using [subst_coeffSum,subst_coeffAdd]
  · ipra_rw [add_zero,coeff_sum_zero (offB f)] using [subst_coeffSum,subst_coeffAdd]
    exact ((add_comm_vec _ _ _ _).eqTrans (empty_add_fold _ _ _ _ _ hp)).eqSymm
  · ipra_step [ih] with [hp] using [subst_coeffSum,subst_coeffAdd]
    ipra_rw [add_succ,coeff_sum_succ f,coeff_sum_succ (offB f),inst2_offB_pair]
      using [subst_coeffSum,subst_coeffAdd]
    exact (sum_congr _ _ ih (.eqRefl _)).eqTrans (add_assoc_vec _ _ _ _ _ hp)

/-- The sum of each block may be replaced directly by the corresponding coefficient. -/
theorem fold_blocks (f g : PTm 2) (p F w m x y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffSum (offB f) (Syn.shift p) (Syn.shift F) (Syn.shift w)
        (pairT (Syn.shift w * var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffSum f p F (w*m) x ≐ coeffSum g p F m y := by
  ipra_induct_upto m using [subst_coeffSum]
  · ipra_rw [mul_zero,coeff_sum_zero f,coeff_sum_zero g] using [subst_coeffSum]
  · ipra_step [ih,hi] with [hp] using [subst_coeffSum]
    ipra_rw [mul_succ,fold_split _ _ _ _ _ _ hp,coeff_sum_succ g] using [subst_coeffSum]
    exact sum_congr _ _ ih (h.allOpen.wk2.impE hi)

/-- Vanishing block sums suffice, even if individual coefficients are nonzero. -/
theorem fold_blocks_zero (f : PTm 2) (p F w m x : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffSum (offB f) (Syn.shift p) (Syn.shift F) (Syn.shift w)
        (pairT (Syn.shift w * var 0) (Syn.shift x)) ≐ coeffZero (Syn.shift p) (Syn.shift F))) :
    Γ ⊢[PRAAx] coeffSum f p F (w*m) x ≐ coeffZero p F := by
  ipra_induct_upto m using [subst_coeffSum,subst_coeffZero]
  · ipra_rw [mul_zero,coeff_sum_zero] using [subst_coeffSum]
  · ipra_step [ih,hi] with [hp] using [subst_coeffSum,subst_coeffZero]
    ipra_rw [mul_succ,fold_split _ _ _ _ _ _ hp] using [subst_coeffSum]
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (empty_add_empty _ _)

#print axioms fold_split
#print axioms fold_blocks
#print axioms fold_blocks_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
