import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization

/-! # Product and scalar identities for logarithmic derivatives

In a finite coefficient system the scalar one may reduce a code.
Use it on a product before removing it from a successor step. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_log_product (q F R S N A B U V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetAdd q F N (mul (mul A U) B) (mul A (mul B V)) ≐
      mul (mul A B) (jetAdd q F N U V) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (jet_mul_add _ _ _ _ _ _ _ _ pos).eqSymm
  refine jet_add_congr _ _ _ ?_ (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)).eqTrans
    (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm

theorem jet_log_succ (q F R S N A U i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAdd q F N (jetScale q F N i U) U) ≐
      jetMul q F R S N A (jetScale q F N (succ i) U) := by
  refine (jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_scaled _ _ _ _ _ _ _ _ hq hF)
  refine Prf.eqTrans ?_ (jet_scale_succ _ _ _ _ _ hq).eqSymm
  exact jet_add_congr _ _ _ (jet_mul_scaled _ _ _ _ _ _ _ _ hq hF).eqSymm
    (jet_scale_one_product _ _ _ _ _ _ _ hq).eqSymm

#print axioms jet_log_product
#print axioms jet_log_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
