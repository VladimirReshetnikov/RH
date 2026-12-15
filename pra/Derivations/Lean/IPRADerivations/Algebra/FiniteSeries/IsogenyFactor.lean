import IPRADerivations.Algebra.FiniteSeries.ProjectedInverse
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Removing a common factor without cancellation

The complementary factor K with KP = p works even for a zero
divisor P. Positive powers of P inherit both nilpotence and
vanishing under the chosen coefficient map. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_nilpotent_of_nilpotent (q D R S P j t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hj : Γ ⊢[PRAAx] le one j)
    (nil : Γ ⊢[PRAAx] coeffPower q D R S P t ≐ coeffZero q D) :
    Γ ⊢[PRAAx] coeffPower q D R S (coeffPower q D R S P j) t ≐ coeffZero q D := by
  refine (coeff_power_commute _ _ _ _ _ _ _ hq hD hR).eqTrans ?_
  ipra_rw [Common.pos_of_one_le hj,coeff_power_succ] using [subst_coeffPower]
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) nil).eqTrans (empty_product _ _ _ _ _)

theorem project_isogeny_power (q p D I R S r s P j : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I r s (pairT p I))
    (z : Γ ⊢[PRAAx] scalarVector p I one P ≐ coeffZero p I)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffPower q D R S P j) ≐ coeffZero p I := by
  ipra_rw [Common.pos_of_one_le hj,coeff_power_succ] using [subst_scalarVector,subst_coeffPower]
  refine (project_body _ _ _).eqSymm.eqTrans ((coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) ((project_body _ _ _).eqTrans z)).eqTrans
    (empty_product _ _ _ _ _)

variable [MonicCoefficients] [CoordinateCoefficients]

theorem isogeny_factor_action (q p D R S P K A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (factor : Γ ⊢[PRAAx] coeffMul q D R S K P ≐ coeffScale q D p (coeffUnit q D R S)) :
    Γ ⊢[PRAAx] coeffMul q D R S K (coeffMul q D R S P A) ≐ coeffScale q D p A := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_mul_assoc q D R S K P A hq hD hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ factor (.eqRefl A)).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [MonicCoefficients.monic_unit_action _ _ _ _ _ hq hD hR,scale_mul _ _ _ _ _ pos,
    Common.mul_one_right] using [subst_coeffScale]

theorem isogeny_extract (q p D R S P K A B j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (factor : Γ ⊢[PRAAx] coeffMul q D R S K P ≐ coeffScale q D p (coeffUnit q D R S))
    (eq : Γ ⊢[PRAAx] coeffMul q D R S P A ≐
      coeffScale q D (pw p j) (coeffMul q D R S P B)) :
    Γ ⊢[PRAAx] coeffScale q D p A ≐ coeffScale q D (pw p (succ j)) B := by
  have pos := le_trans Common.one_le_two hq
  have act := fun X => isogeny_factor_action q p D R S P K X hq hD hR factor
  refine (act A).eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl K) eq).eqTrans ?_)
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans ?_
  refine (scalar_right_congr _ _ _ (act B)).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [pw_succ] using [subst_coeffScale]

#print axioms power_nilpotent_of_nilpotent
#print axioms project_isogeny_power
#print axioms isogeny_factor_action
#print axioms isogeny_extract

end LeanProofs.IPRA.Algebra.FiniteSeries
