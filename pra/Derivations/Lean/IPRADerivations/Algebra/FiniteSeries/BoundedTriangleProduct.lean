import IPRADerivations.Algebra.FiniteSeries.MonomialShift
import IPRADerivations.Algebra.FiniteSeries.PrefixProduct

/-! # Products of two coefficient sums of bounded support

The triangle of indices through m contains the rectangle i < a, j < b
when a + b ≤ m + 1. A diagonal decomposition of that triangle therefore
sums to the product of the two bounded sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def foldBound (f : PTm 2) (q F N x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift a) (var 0) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst foldBound [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_coeffZero]

private theorem full_prefix (g : PTm 2) (q F y a b m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (size : Γ ⊢[PRAAx] le (a+b) (succ m))
    (hg : Γ ⊢[PRAAx] foldBound g q F (succ m) y b) (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] inst2 (prefixBody g) (monus m i) (prefixData q F y) ≐ coeffSum g q F b y := by
  have live := lt_of_lt_of_le hi (le_trans (le_add_right a b) size)
  have split := (congrSucc ((eq_add_of_le (Common.le_of_lt_succ live)).eqTrans (add_comm _ _))).eqTrans
    (succ_add _ _).eqSymm
  have bound : Γ ⊢[PRAAx] le b (succ (monus m i)) :=
    le_of_add_le_add_right (le_congr (add_comm _ _) split (le_trans (add_le_add_right b (le_of_lt hi)) size))
  refine (prefix_at _ _ _ _ _).eqTrans (fold_extend _ _ _ _ _ _ hq bound ?_)
  have limit := Common.succ_le_succ (Common.monus_le_self (Γ := Γ) m i)
  unfold foldBound at hg
  ipra_enter [hj,hb] with [limit]
  exact (hg.allOpen.wk2.impE (lt_of_lt_of_le hj limit)).impE hb

theorem bounded_triangle_product (f g u : PTm 2) (q F R S x y z a b m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (size : Γ ⊢[PRAAx] le (a+b) (succ m))
    (hf : Γ ⊢[PRAAx] foldBound f q F (succ m) x a)
    (hg : Γ ⊢[PRAAx] foldBound g q F (succ m) y b)
    (rows : Γ ⊢[PRAAx] rowsThrough f g u q F R S x y z m) :
    Γ ⊢[PRAAx] coeffSum u q F (succ m) z ≐
      coeffMul q F R S (coeffSum f q F a x) (coeffSum g q F b y) := by
  refine (triangle_sum _ _ _ _ _ _ _ _ _ _ _ hq rows).eqTrans ?_
  unfold cauchy
  refine (fold_extend _ _ _ _ _ _ hq (le_trans (le_add_right a b) size) ?_).eqTrans ?_
  · unfold foldBound at hf
    ipra_enter [hi,ha] using [subst_crossData,subst_prefixData]
    refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ((hf.allOpen.wk2.impE hi).impE ha) (.eqRefl _)).eqTrans
      (empty_left_product _ _ _ _ _)
  · refine Prf.eqSymm ((coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans (fold_product _ _ _ _ _ _ _ _ _ _ hq ?_))
    ipra_enter [hi] with [hq,hF,size,hg] using [subst_crossData,subst_prefixData,subst_coeffSum,subst_foldBound]
    refine (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans (Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
    exact mul_pair_congr _ _ _ _ (.eqRefl _) (full_prefix _ _ _ _ _ _ _ _ hq size hg hi).eqSymm

#print axioms bounded_triangle_product

end LeanProofs.IPRA.Algebra.FiniteSeries
