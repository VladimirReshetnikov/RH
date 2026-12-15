import IPRADerivations.Algebra.FiniteSeries.EvenProjection
import IPRADerivations.Algebra.FiniteSeries.ShiftedRetraction
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Reading the translated generator

Evaluate the even part at X − 1. This takes (1 + γ²)^i back to X^i
for each i below the base width. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}


def generatorMinusOne (q D R S : PTm n) :=
  coeffAdd q D (basis q D one) (coeffScale q D (pred q) (coeffUnit q D R S))
omit [Coefficients] in
ipra_subst generatorMinusOne [subst_coeffAdd,subst_basis,subst_coeffScale,subst_coeffUnit]

def evenShiftData (q D R S : PTm n) := evenData q D R S (generatorMinusOne q D R S)
omit [Coefficients] in
ipra_subst evenShiftData [subst_evenData,subst_generatorMinusOne]

variable [ModularCoefficients] [MonicCoefficients]

theorem generator_minus_one_add (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffAdd q D (generatorMinusOne q D R S) (coeffUnit q D R S) ≐
      basis q D one := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  have u := unit_square q D R S hq d hR
  have fixed := (scalar_right_congr q D one u.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans u)
  have basisEq := generator_power q D R S one hq hD hR hD
  have normalized := (coeff_power_unit q D R S (basis q D one) one hq d hR).eqTrans basisEq
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) ((add_comm_vec _ _ _ _).eqTrans
    (coeff_add_inverse _ _ _ pos fixed))).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) normalized.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans normalized)

theorem even_shifted_power [CoordinateCoefficients] (q D R S r s i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction
      (coeffPower q (two*D) r s (shiftedSquare q (two*D) r s (basis q (two*D) one)) i)
      (evenShiftData q D R S) ≐ coeffPower q D R S (basis q D one) i := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  refine Prf.eqTrans ?_ (coeff_power_congr _ _ _ _
    (generator_minus_one_add q D R S hq hD hR) (.eqRefl _))
  refine map_shifted_square_power evenRetraction _ _ _ _ _ _ _ _ _ _ _ hq d hR
    (Common.one_le_two_mul D d) hr (even_additive _ _ _ _ _ pos) (even_scale _ _ _ _ _ pos) ?_
  ipra_enter [hj] with [hq,d,hR,hr,hi] using [subst_coeffPower,subst_evenShiftData,
    subst_generatorMinusOne,subst_basis,pw]
  exact even_power _ _ _ _ _ _ _ _ hq d hR hr (lt_of_lt_of_le hj hi)

#print axioms generator_minus_one_add
#print axioms even_shifted_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
