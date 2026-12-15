import IPRADerivations.Algebra.FiniteSeries.TupleProduct
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-! # Adjacent swaps in a product of truncated series

The prefix preceding the swap may be empty. The suffix is handled by
induction on its length, so its entries need no normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (sumSwapBody sum_swap_body_at tau_before tau_after tau_left tau_right)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_pair (f : PTm 2) (q F R S N j x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetProduct (sumSwapBody f) q F R S N (succ (succ j)) (pairT j x) ≐
      jetProduct f q F R S N (succ (succ j)) x := by
  have pre : Γ ⊢[PRAAx] jetProduct (sumSwapBody f) q F R S N j (pairT j x) ≐
      jetProduct f q F R S N j x := by
    refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi]
    exact (sum_swap_body_at _ _ _ _).eqTrans (congrInst2 _ (tau_before _ _ hi) (.eqRefl _))
  have first := (sum_swap_body_at (Γ := Γ) f j j x).eqTrans (congrInst2 _ (tau_left j) (.eqRefl _))
  have last := (sum_swap_body_at (Γ := Γ) f j (succ j) x).eqTrans (congrInst2 _ (tau_right j) (.eqRefl _))
  ipra_rw [jet_product_succ (sumSwapBody f),jet_product_succ (sumSwapBody f),
    jet_product_succ f,jet_product_succ f,pre,first,last] using [subst_jetMul]
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)

theorem jet_product_swap (f : PTm 2) (q F R S N m j x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] jetProduct (sumSwapBody f) q F R S N m (pairT j x) ≐
      jetProduct f q F R S N m x := by
  have tail (t : PTm n) :
      Γ ⊢[PRAAx] jetProduct (sumSwapBody f) q F R S N (succ (succ j)+t) (pairT j x) ≐
        jetProduct f q F R S N (succ (succ j)+t) x := by
    ipra_induct t using [subst_jetProduct]
    · ipra_rw [add_zero] using [subst_jetProduct]
      exact swap_pair _ _ _ _ _ _ _ _ hq hF hR
    · ipra_step [ih] using [subst_jetProduct]
      ipra_rw [add_succ,jet_product_succ (sumSwapBody f),jet_product_succ f] using [subst_jetProduct]
      refine jet_mul_congr _ _ _ _ _ ih ((sum_swap_body_at _ _ _ _).eqTrans ?_)
      exact congrInst2 _ (tau_after _ _ (le_add_right _ _)) (.eqRefl _)
  ipra_rw [eq_add_of_le hj] using [subst_jetProduct]
  exact tail _

#print axioms jet_product_swap

end LeanProofs.IPRA.Algebra.FiniteSeries
