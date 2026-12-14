import IPRADerivations.Algebra.FiniteSeries.CharacterProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CharacterIndex

/-! # Extract the exponents in a prescribed residue class

With V inverse to Z^a, the sum over i of (Z^j V)^i is m on the
class j ≡ a mod m and zero elsewhere. No division by m is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (characterIndex subst_characterIndex character_index_period character_index_eq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_one select_zero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_character (q F R S Z V m j a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z a) V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z j) V ≐
      coeffPower q F R S Z (characterIndex m j a) := by
  have pos := le_trans Common.one_le_two hq
  have eq := (root_power_eq _ _ _ _ _ _ _ _ root (character_index_period m j a hm).eqSymm).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) eq).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans pair)
    (.eqRefl _)).eqTrans (coeff_power_unit _ _ _ _ _ _ hq hF hR)

variable [ModularCoefficients]

theorem shifted_character_sum (q F R S Z V m j a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z a) V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffSum geomBody q F m
      (geomArgs q F R S (coeffMul q F R S (coeffPower q F R S Z j) V)) ≐
        coeffScale q F (select (eqb (rem j m) (rem a m)) zero m) (coeffUnit q F R S) := by
  have eq := shifted_character q F R S Z V m j a hq hF hR hm hz.andE₁ pair
  ipra_rw [eq] using [subst_coeffSum,subst_geomArgs]
  have iff := character_index_eq m j a hm
  ipra_cases (eq_or_ne (rem j m) (rem a m)) as [hit,miss] with [hq,hF,hR,hm,hz,iff]
  · ipra_rw [select_one _ _ _ (eqb_of_eq hit)] using [subst_coeffScale]
    exact character_sum_hit _ _ _ _ _ _ _ hq hF hR hz.andE₁ (iff.andE₂.impE hit)
  · ipra_rw [select_zero _ _ _ (eqb_of_ne miss)] using [subst_coeffScale]
    refine (character_sum_miss _ _ _ _ _ _ _ hq hF hR hm hz ?_).eqTrans
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ (le_trans Common.one_le_two hq) (rem_zero _)).eqSymm
    exact .impI (miss.wk.impE (iff.andE₁.wk.impE Prf.hyp0))

#print axioms shifted_character
#print axioms shifted_character_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
