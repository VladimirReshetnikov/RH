import IPRADerivations.Algebra.DividedPowers.NumeralNorm
import IPRADerivations.Algebra.DividedPowers.LinearAction
import IPRADerivations.Algebra.FiniteSeries.LiftNormSeparator

/-! # The element 1 + α at the inert prime 3

For α² = −7 the identity 2(1+α)⁴ = 1 + 3(5−16α)
gives the inverse norm and all eight powers of the lift
are separated. No choice of a basis for the algebra is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le subst_num)
open OrdinaryRing (linearSpeed)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def septicNormError (q F R S α : PTm n) :=
  coeffMul q F R S (coeffUnit q F R S)
    (coeffAdd q F (coeffScalar q F R S (num 5))
      (coeffScale q F (pred q) (coeffScale q F (num 16) α)))
omit [Coefficients] in
ipra_subst septicNormError [subst_coeffMul,subst_coeffUnit,subst_coeffAdd,subst_coeffScalar,
  subst_coeffScale,subst_num]

variable [ModularCoefficients]

private theorem constant_table_neg (d : TableContext Γ) (a : PTm n) :
    constantTable d (coeffScale d.q d.F (pred d.q) a) = -constantTable d a :=
  of_table_const_neg d a

private theorem norm_polynomial (d : TableContext Γ) (α : PTm n)
    (sqα : Γ ⊢[PRAAx] coeffMul d.q d.F d.R d.S α α ≐
      coeffScale d.q d.F (pred d.q) (coeffScalar d.q d.F d.R d.S (num 7))) :
    let Z := linearSpeed d.q d.F d.R d.S one one α
    let V := coeffAdd d.q d.F (coeffScalar d.q d.F d.R d.S (num 5))
      (coeffScale d.q d.F (pred d.q) (coeffScale d.q d.F (num 16) α))
    constantTable d Z ^ 4 * 2 = 1 + 3 * constantTable d V := by
  have h := constant_table_congr d sqα
  unfold coeffScalar at h
  rw [constant_table_mul, constant_table_neg, constant_table_scale_num, constant_table_one] at h
  have u := constant_table_congr d (coeff_unit_one _ _ _ d.S d.hq d.hF d.hR)
  dsimp only [linearSpeed, coeffScalar]
  rw [constant_table_add, constant_table_mul, u, constant_table_one,
    constant_table_add, constant_table_neg, constant_table_scale_num,
    constant_table_scale_num, constant_table_one]
  norm_num at h ⊢
  linear_combination (2 * constantTable d α ^ 2 + 8 * constantTable d α - 2) * h

theorem septic_norm_three (k F R S α : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) F))
    (sqα : let q := pw (num 3) k
      Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S (num 7))) :
    let q := pw (num 3) k
    Γ ⊢[PRAAx] inverseNormResidue (num 3) k F R S (linearSpeed q F R S one one α) two
      (septicNormError q F R S α) := by
  let q := pw (num 3) k
  have hq : Γ ⊢[PRAAx] le two q := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let d : TableContext Γ := ⟨q, F, R, S, one, hq, hF, hR⟩
  refine numeral_inverse_norm 3 2 k F R S (linearSpeed q F R S one one α)
    (coeffAdd q F (coeffScalar q F R S (num 5))
      (coeffScale q F (pred q) (coeffScale q F (num 16) α))) hq hF hR ?_
  norm_num
  exact norm_polynomial d α sqα

theorem septic_primitive_three (k F R S α : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) F))
    (sqα : let q := pw (num 3) k
      Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S (num 7))) :
    let q := pw (num 3) k
    let Z := linearSpeed q F R S one one α
    Γ ⊢[PRAAx] inverseNormResidue (num 3) k F R S Z two (septicNormError q F R S α) ⋏
      primitiveResidue (num 3) k F R S (coeffLift (num 3) k F R S Z) (pred (pw (num 3) two)) := by
  have seed := septic_norm_three k F R S α hk hF hR sqα
  exact .andI seed (coeff_lift_primitive_three _ _ _ _ _ _ hk hF hR seed)

#print axioms subst_septicNormError
#print axioms septic_norm_three
#print axioms septic_primitive_three

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
