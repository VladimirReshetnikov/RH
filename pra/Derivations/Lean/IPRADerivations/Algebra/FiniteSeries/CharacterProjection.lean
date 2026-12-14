import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers

/-! # Project a character onto exponents divisible by its period

Summing the powers of Z^j over one period gives m times the unit
when m divides j. In every other case the difference from one is
invertible, so the geometric sum vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_one select_zero)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem geom_sum_unit (q F R S m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S U) ≐ coeffScale q F m U := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  have sq := unit_square q F R S hq hF hR
  have norm := (scalar_right_congr _ _ one sq.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans sq)
  refine (fold_constant_scale geomBody q F m _ one (coeffUnit q F R S) pos ?_).eqTrans ?_
  · ipra_enter [_hi] with [hq,hF,hR,norm] using [subst_geomArgs,subst_coeffUnit,subst_coeffScale,pw]
    exact (geom_at _ _ _ _ _ _).eqTrans ((coeff_unit_power _ _ _ _ _ hq hF hR).eqTrans norm.eqSymm)
  · ipra_rw [Common.mul_one_right] using [subst_coeffScale]

theorem character_sum_hit (q F R S Z m j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (hit : Γ ⊢[PRAAx] rem j m ≐ zero) :
    Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S (coeffPower q F R S Z j)) ≐
      coeffScale q F m (coeffUnit q F R S) := by
  have eq := (root_power_rem q F R S Z m j hz).eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) hit).eqTrans (coeff_power_zero _ _ _ _ _))
  ipra_rw [eq] using [subst_coeffSum,subst_geomArgs]
  exact geom_sum_unit _ _ _ _ _ hq hF hR

theorem character_sum_miss (q F R S Z m j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (miss : Γ ⊢[PRAAx] neg (rem j m ≐ zero)) :
    Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S (coeffPower q F R S Z j)) ≐
      coeffZero q F := by
  have root := separated_power q F R S Z m j hq hF hR hm hz miss
  unfold separatedRoot separatedFromOne at root
  have period := root.andE₁
  have sep := root.andE₂
  ipra_obtain inv := sep with [hq,hF,hR,period] using [pw,subst_coeffPower,subst_coeffMul,
    subst_coeffUnit,subst_coeffSum,subst_geomArgs,subst_coeffZero]
  exact geom_sum_zero _ _ _ _ _ _ _ hq hF hR period inv

theorem character_sum (q F R S Z m j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m) :
    Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S (coeffPower q F R S Z j)) ≐
      coeffScale q F (select (eqb (rem j m) zero) zero m) (coeffUnit q F R S) := by
  ipra_cases (eq_or_ne (rem j m) zero) as [hit,miss] with [hq,hF,hR,hm,hz]
  · ipra_rw [select_one _ _ _ (eqb_of_eq hit)] using [subst_coeffScale]
    exact character_sum_hit _ _ _ _ _ _ _ hq hF hR hz.andE₁ hit
  · ipra_rw [select_zero _ _ _ (eqb_of_ne miss)] using [subst_coeffScale]
    exact (character_sum_miss _ _ _ _ _ _ _ hq hF hR hm hz miss).eqTrans
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ (le_trans Common.one_le_two hq) (rem_zero _)).eqSymm

#print axioms geom_sum_unit
#print axioms character_sum_hit
#print axioms character_sum_miss
#print axioms character_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
