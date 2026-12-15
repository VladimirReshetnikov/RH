import IPRADerivations.Algebra.FiniteAlgebra.Monic.EvenVector
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation

/-! # The additive projection along a quadratic generator

Keep the even coefficients in the extension and evaluate the resulting
polynomial at U in the base. In particular γ^(2i) maps to U^i and
γ^(2i+1) maps to zero for i below the degree of the base. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
  (evenVector subst_evenVector even_vector_zero even_vector_add even_vector_scale
   even_vector_basis even_vector_odd doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def evenData (q D R S U : PTm n) := packedEvalData q D R S U D
omit [Coefficients] in
ipra_subst evenData [subst_packedEvalData]

def evenRetraction : PTm 2 :=
  let D := sndT (sndT (var 1))
  inst2 packedEvalBody (evenVector D (var 0)) (var 1)

theorem even_retraction_at (q D R S U A : PTm n) :
    Γ ⊢[PRAAx] inst2 evenRetraction A (evenData q D R S U) ≐
      packedEval q D R S U D (evenVector D A) := by
  unfold evenData packedEvalData
  ipra_eval [evenRetraction,subst_inst2,subst_evenVector,subst_packedEval]

variable [CoordinateCoefficients]

theorem even_zero (q D : PTm n) :
    Γ ⊢[PRAAx] evenVector D (coeffZero q (two*D)) ≐ coeffZero q D := by
  rw [coordinate_zero, coordinate_zero]
  exact even_vector_zero q D

theorem even_add (q D A B : PTm n) :
    Γ ⊢[PRAAx] evenVector D (coeffAdd q (two*D) A B) ≐
      coeffAdd q D (evenVector D A) (evenVector D B) := by
  rw [coordinate_add, coordinate_add]
  exact even_vector_add q D A B

theorem even_scalar (q D a A : PTm n) :
    Γ ⊢[PRAAx] evenVector D (coeffScale q (two*D) a A) ≐ coeffScale q D a (evenVector D A) := by
  rw [coordinate_scale, coordinate_scale]
  exact even_vector_scale q D a A

variable [ModularCoefficients]

theorem even_additive (q D R S U : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdditive evenRetraction q (two*D) D (evenData q D R S U) := by
  refine Prf.andI ?_ ?_
  · refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
    exact (monic_eval_congr _ _ _ _ _ _ (even_zero q D)).eqTrans
      (monic_eval_zero _ _ _ _ _ _ hq)
  · ipra_enter with [hq] using [subst_homAdd,subst_evenData]
    unfold homAdd
    refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
    refine (monic_eval_congr _ _ _ _ _ _ (even_add _ _ _ _)).eqTrans ?_
    exact (monic_eval_add _ _ _ _ _ _ _ _ hq).eqTrans
      (sum_congr _ _ (even_retraction_at _ _ _ _ _ _).eqSymm (even_retraction_at _ _ _ _ _ _).eqSymm)

theorem even_scale (q D R S U : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homNatScale evenRetraction q (two*D) q D (evenData q D R S U) := by
  unfold homNatScale homScale
  ipra_enter with [hq] using [subst_inst2,subst_coeffScale,subst_evenData]
  refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ (even_scalar _ _ _ _)).eqTrans ?_
  exact (monic_eval_scale _ _ _ _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (even_retraction_at _ _ _ _ _ _).eqSymm)

variable [MonicCoefficients]

omit [CoordinateCoefficients] in
theorem even_power (q D R S r s U i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction (coeffPower q (two*D) r s (basis q (two*D) one) (two*i)) (evenData q D R S U) ≐
      coeffPower q D R S U i := by
  have hJ := doubled_degree D hD
  have e := generator_power q _ r s _ hq hJ hr (Order.mul_lt_mul_left Common.one_le_two hi)
  refine (congrInst2 evenRetraction e (.eqRefl _)).eqTrans ((even_retraction_at _ _ _ _ _ _).eqTrans ?_)
  exact (monic_eval_congr _ _ _ _ _ _ (even_vector_basis _ _ _ hq)).eqTrans
    (monic_eval_basis _ _ _ _ _ _ _ hq hD hR hi)

theorem odd_power (q D R S r s U i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction (coeffPower q (two*D) r s (basis q (two*D) one) (two*i+one))
      (evenData q D R S U) ≐ coeffZero q D := by
  have hJ := doubled_degree D hD
  have bound : Γ ⊢[PRAAx] lt (two*i+one) (two*D) :=
    lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _) (Order.mul_add_lt_mul hi (le_refl two))
  have e := generator_power q _ r s _ hq hJ hr bound
  refine (congrInst2 evenRetraction e (.eqRefl _)).eqTrans ((even_retraction_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans (monic_eval_congr _ _ _ _ _ _ ?_) (monic_eval_zero _ _ _ _ _ _ (le_trans Common.one_le_two hq))
  rw [coordinate_zero]
  exact even_vector_odd _ _ _ hq

#print axioms even_retraction_at
#print axioms even_additive
#print axioms even_scale
#print axioms even_power
#print axioms odd_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
