import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.WordProjection
import IPRADerivations.Algebra.FiniteSeries.WeightedProduct

/-! # Support and projection of products indexed by a finite family -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_support_product (f g : PTm 2) (x q F R S N m y : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport f (Syn.shift x) (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetProduct g q F R S N m y) := by
  ipra_binduct_upto m using [subst_jetSupport,subst_jetProduct]
  · ipra_rw [jet_product_zero] using [subst_jetSupport]
    exact jet_support_const _ _ _ _ _ _ hz
  · ipra_step [ih,hi] with [closed] using [subst_jetSupport,subst_supportClosed,subst_jetProduct]
    ipra_rw [jet_product_succ] using [subst_jetSupport]
    exact jet_support_mul _ _ _ _ _ _ _ _ _ closed ih (h.allOpen.wk2.impE hi)

theorem jet_support_weighted_product (f g : PTm 2) (x q F R S N m W y : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport f (Syn.shift x) (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSupport f x q F N (weightedProduct g q F R S N m W y) := by
  unfold weightedProduct
  refine jet_support_product _ _ _ _ _ _ _ _ _ _ hz closed ?_
  ipra_enter [hi] with [hz,closed] using [subst_inst2,subst_supportClosed,subst_productData]
  ipra_rw [weighted_power_at] using [subst_jetSupport]
  exact jet_support_power _ _ _ _ _ _ _ _ _ hz closed (h.allOpen.wk.impE hi)

theorem word_table_weighted_product (g : PTm 2) (d U q F R S m W y : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (weightedProduct g q F R S (wordLength d U) m W y)) :
    let A := weightedProduct g q F R S (wordLength d U) m W y
    Γ ⊢[PRAAx] wordTable d U q F (wordProjection d U A) ≐ A := by
  dsimp only
  ipra_cases (zero_or_succ m) as [z,s] with [supp]
  · ipra_rw [z,weighted_product_zero] at supp using [subst_jetSupport,subst_weightedProduct]
    ipra_rw [z,weighted_product_zero] using [subst_wordTable,subst_wordProjection,subst_weightedProduct]
    exact word_table_projection _ _ _ _ _ _ supp
  · ipra_rw [s,weighted_product_succ] at supp using [subst_jetSupport,subst_weightedProduct]
    ipra_rw [s,weighted_product_succ] using [subst_wordTable,subst_wordProjection,subst_weightedProduct]
    exact word_table_projection _ _ _ _ _ _ supp

#print axioms jet_support_product
#print axioms jet_support_weighted_product
#print axioms word_table_weighted_product

end LeanProofs.IPRA.Algebra.FiniteSeries
