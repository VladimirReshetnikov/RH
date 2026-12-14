import IPRADerivations.Algebra.DividedPowers.ImaginaryLift

/-! # An eighth root of unity at seven

Use the square lift with parameter 7 and right hand coefficient 1
to get 2v² = 8 − 7 = 1. Given i² = −1, the element η = (1+i)v
then has square i. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def eighthLift (q F R S i j k : PTm n) :=
  let U := coeffUnit q F R S
  let p := coeffScale q F (num 7) U
  coeffMul q F R S (coeffAdd q F U i) (squareLift q F R S p U j k)
omit [Coefficients] in
ipra_subst eighthLift [subst_coeffMul,subst_coeffAdd,subst_coeffScale,subst_coeffUnit,subst_squareLift]

variable [ModularCoefficients] (c : TableContext Γ)

theorem constant_scalar_nilpotent (p k : PTm n) (div : Γ ⊢[PRAAx] dvd c.q (pw p k)) :
    let a := coeffScale c.q c.F p (coeffUnit c.q c.F c.R c.S)
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S a k ≐ coeffZero c.q c.F :=
  (coeff_power_scaled_unit _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ (table_modulus_pos c) div)

theorem eighth_lift (i j k : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (div : Γ ⊢[PRAAx] dvd c.q (pw (num 7) k))
    (hi : constantTable c i ^ 2 = -1) :
    let η := constantTable c (eighthLift c.q c.F c.R c.S i j k)
    η ^ 2 = constantTable c i ∧ η ^ 4 = -1 := by
  intro η
  let U := coeffUnit c.q c.F c.R c.S
  let p := coeffScale c.q c.F (num 7) U
  let v := squareLift c.q c.F c.R c.S p U j k
  have hp : constantTable c p = 7 := by
    unfold p U
    rw [constant_table_scale,table_scalar_num,constant_table_one]
    norm_num
  have hv : 2 * constantTable c v ^ 2 = 1 := by
    refine (constant_square_lift c p U j k inv (constant_scalar_nilpotent c _ _ div)).trans ?_
    unfold U
    rw [hp,constant_table_one]
    norm_num
  have hη : η ^ 2 = constantTable c i := by
    change constantTable c (coeffMul c.q c.F c.R c.S (coeffAdd c.q c.F U i) v) ^ 2 = _
    unfold U
    rw [constant_table_mul,constant_table_add,constant_table_one,mul_pow]
    linear_combination constantTable c v ^ 2 * hi + constantTable c i * hv
  exact ⟨hη,by linear_combination (η ^ 2 + constantTable c i) * hη + hi⟩

#print axioms subst_eighthLift
#print axioms constant_scalar_nilpotent
#print axioms eighth_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
