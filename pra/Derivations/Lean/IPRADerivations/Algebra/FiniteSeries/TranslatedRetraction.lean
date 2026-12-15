import IPRADerivations.Algebra.FiniteSeries.ScalarShiftImage
import IPRADerivations.Algebra.FiniteSeries.EvenRetraction

/-! # Recover the base generator under a scalar translation

The extension generator Y satisfies Y² + δ = X. Read the even
coefficients at X − δ to undo evaluation at Y² + δ. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}


def generatorDifference (q D R S δ : PTm n) :=
  coeffAdd q D (basis q D one) (coeffScale q D (pred q) (coeffScalar q D R S δ))
omit [Coefficients] in
ipra_subst generatorDifference [subst_coeffAdd, subst_basis, subst_coeffScale, subst_coeffScalar]

def translatedData (q D R S δ : PTm n) := evenData q D R S (generatorDifference q D R S δ)
omit [Coefficients] in
ipra_subst translatedData [subst_evenData, subst_generatorDifference]

variable [ModularCoefficients] [MonicCoefficients]

theorem generator_difference_add (q D R S δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffAdd q D (generatorDifference q D R S δ) (coeffScalar q D R S δ) ≐
      basis q D one := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  have step := generator_power q D R S one hq hD hR hD
  have fixed := (mul_pair_congr q D R S (.eqRefl _) step.eqSymm).eqTrans
    ((coeff_power_unit _ _ _ _ _ _ hq d hR).eqTrans step)
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ pos).eqSymm.eqTrans
    (cancel_scalar_right q D R S _ δ hq d hR fixed)

variable [CoordinateCoefficients]

theorem even_translated_power (q D R S r s δ i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction
      (coeffPower q (two*D) r s (translatedSquare q (two*D) r s (basis q (two*D) one) δ) i)
      (translatedData q D R S δ) ≐ coeffPower q D R S (basis q D one) i := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  refine Prf.eqTrans ?_ (coeff_power_congr _ _ _ _
    (generator_difference_add q D R S δ hq hD hR) (.eqRefl _))
  refine map_translated_square_power evenRetraction _ _ _ _ _ _ _ _ _ _ _ _ hq d hR
    (Common.one_le_two_mul D d) hr (even_additive _ _ _ _ _ pos) (even_scale _ _ _ _ _ pos) ?_
  ipra_enter [hj] with [hq,d,hR,hr,hi] using [subst_coeffPower,subst_translatedData,
    subst_generatorDifference,subst_basis,pw]
  exact even_power _ _ _ _ _ _ _ _ hq d hR hr (lt_of_lt_of_le hj hi)

theorem translated_retraction (f : PTm 2) (q D R S r s δ x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      translatedSquare q (two*D) r s (basis q (two*D) one) δ) :
    Γ ⊢[PRAAx] coeffRetraction f evenRetraction q D x (translatedData q D R S δ) := by
  have pos := le_trans Common.one_le_two hq
  refine monic_retract _ _ _ _ _ _ _ _ _ _ _ hq hD hR
    (Common.one_le_two_mul D (le_trans Common.one_le_two hD)) hr hom
    (even_additive _ _ _ _ _ pos) (even_scale _ _ _ _ _ pos) ?_
  unfold powerRead
  ipra_enter [hi] with [hq,hD,hR,hr,hx] using [subst_coeffPower,subst_inst2,subst_translatedData,
    subst_basis,subst_translatedSquare,pw]
  exact (congrInst2 evenRetraction (coeff_power_congr _ _ _ _ hx (.eqRefl _)) (.eqRefl _)).eqTrans
    (even_translated_power _ _ _ _ _ _ _ _ hq hD hR hr hi)

#print axioms generator_difference_add
#print axioms even_translated_power
#print axioms translated_retraction

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
