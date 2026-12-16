import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.GridFactors
import IPRADerivations.Foundations.GridStep

/-! # A product of distinct sums as a single sum over a finite grid -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.Grid

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (one_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m f x c : PTm n}

theorem sum_product (W : PTm 2) (f x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (sumF (weight W)) (pw m f) (pairT f (pairT m x)) ≐
      ap2 (prodF (totals W)) f (pairT m x) := by
  ipra_induct f
  · exact (one_bound _ _ _).eqTrans ((weight_at W _ _ _ _).eqTrans
      ((prod_zero _ _).eqTrans (prod_zero _ _).eqSymm))
  · ipra_step [ih] with [hm]
    ipra_rw [SumTactics.prod_succ' (totals W),totals_at,← ih,pw_succ,mul_comm (pw _ _) _]
    apply step (pw_one_le hm _)
    ipra_enter [hc] with [hm] using [subst_inst2]
    exact weight_step W _ hm hc

#print axioms sum_product

end LeanProofs.IPRA.Foundations.Grid
