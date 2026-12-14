import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Multiplication produces normalized coefficient tables

Every term in a Cauchy product is fixed by scaling by one. The
same holds for the sum, even if the two inputs are arbitrary codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cauchy_scale_one (f g : PTm 2) (q F R S A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (cauchy f g q F R S A B m) ≐ cauchy f g q F R S A B m := by
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_crossData]
  ipra_rw [cross_at f g] using [subst_coeffScale]
  exact one_product _ _ _ _ _ _ hq

theorem jet_scale_one_product (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetMul q F R S N A B) ≐ jetMul q F R S N A B := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_jetScaleData,subst_jetMul,subst_productData]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans
    (cauchy_scale_one _ _ _ _ _ _ _ _ _ hq)

#print axioms cauchy_scale_one
#print axioms jet_scale_one_product

end LeanProofs.IPRA.Algebra.FiniteSeries
