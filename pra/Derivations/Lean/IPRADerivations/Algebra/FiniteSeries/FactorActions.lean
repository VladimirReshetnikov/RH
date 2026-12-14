import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Distribute coefficients and integer weights over the factors of a product

For the natural scalars, the products of the old and new weights need
only agree modulo the coefficient modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_factor_action (q F R S N X Y A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let act := jetAct q F R S N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] act (coeffMul q F R S X Y) (mul A B) ≐ mul (act X A) (act Y B) := by
  intro act mul
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  exact jet_act_congr _ _ _ _ _ (.eqRefl _)
    ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_move_action _ _ _ _ _ _ _ _ hq hF hR))

variable [ModularCoefficients]

theorem jet_scale_product_congr (q F N a b c d A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (c*d) q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetScale q F N b A) ≐
      jetScale q F N c (jetScale q F N d A) := by
  apply sequence_congr_bounded jetScaleBody jetScaleBody
  ipra_enter [hi] with [hq,e] using [subst_jetScaleData,subst_jetScale,rem]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans (Prf.eqTrans ?_
    (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqSymm)
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
  ipra_rw [e] using [subst_coeffScale]

theorem jet_factor_scale (q F R S N a b c d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (e : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (c*d) q) :
    let scale := jetScale q F N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] scale a (scale b (mul A B)) ≐ mul (scale c A) (scale d B) := by
  intro scale mul
  refine (jet_scale_product_congr _ _ _ _ _ _ _ _ hq e).eqTrans ?_
  exact (jet_scale_congr _ _ _ (.eqRefl _) (jet_mul_scaled _ _ _ _ _ _ _ _ hq hF)).eqTrans
    (jet_scale_mul _ _ _ _ _ _ _ _ hq).eqSymm

#print axioms jet_factor_action
#print axioms jet_scale_product_congr
#print axioms jet_factor_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
