import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.DividedPowers.TableHalving
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse
import IPRADerivations.Algebra.FiniteSeries.ParameterNilpotence

/-! # Lifting a square root of minus one across a nilpotent ideal

Suppose γ² = X − 1 and Xᴺ = 0. The square lift gives 2v with
v² = 1 − X. Multiplying γv by the finite geometric sum in X
then gives an exact square root of minus one. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def imaginaryLift (q F R S γ X j N : PTm n) :=
  let z := coeffScale q F (num 8) (coeffUnit q F R S)
  let v := coeffScale q F (halfUnit q) (squareLift q F R S X z j N)
  coeffMul q F R S (coeffMul q F R S γ v) (geometric q F R S X N)
omit [Coefficients] in
ipra_subst imaginaryLift [subst_coeffMul,subst_coeffScale,subst_coeffUnit,subst_halfUnit,
  subst_squareLift,subst_geometric]

variable [ModularCoefficients] (c : TableContext Γ)

theorem constant_geometric (X N : PTm n)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F) :
    (1 - constantTable c X) * constantTable c (geometric c.q c.F c.R c.S X N) = 1 := by
  have h := constant_table_congr c (geometric_inverse _ _ _ _ _ _ (table_modulus_pos c) c.hF nil)
  rw [constant_table_add,constant_table_one,constant_table_mul] at h
  linear_combination -h

/-- The same correction factor lifts a square root of `a * (X - 1)` to one
of `-a`. Only the error term X needs to be nilpotent. -/
theorem imaginary_lift_scaled (a : Carrier c) (γ X j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hγ : constantTable c γ ^ 2 = a * (constantTable c X - 1)) :
    constantTable c (imaginaryLift c.q c.F c.R c.S γ X j N) ^ 2 = -a := by
  let z := coeffScale c.q c.F (num 8) (coeffUnit c.q c.F c.R c.S)
  let lift := squareLift c.q c.F c.R c.S X z j N
  let v := coeffScale c.q c.F (halfUnit c.q) lift
  have hv : constantTable c v ^ 2 = 1 - constantTable c X := by
    have hz : constantTable c z = 8 := by
      unfold z
      rw [constant_table_scale,table_scalar_num,constant_table_one]
      norm_num
    have eq : 2 * constantTable c lift ^ 2 = 8 - constantTable c X * constantTable c z :=
      constant_square_lift c X z j N inv nil
    rw [← table_double_half c odd lift,hz] at eq
    apply table_two_cancel c odd
    apply table_two_cancel c odd
    apply table_two_cancel c odd
    unfold v
    linear_combination eq
  let g := geometric c.q c.F c.R c.S X N
  change constantTable c (coeffMul c.q c.F c.R c.S (coeffMul c.q c.F c.R c.S γ v) g) ^ 2 = _
  rw [constant_table_mul,constant_table_mul,mul_pow,mul_pow,hγ,hv]
  have hg : (1 - constantTable c X) * constantTable c g = 1 := constant_geometric c X N nil
  linear_combination -a * ((1 - constantTable c X) * constantTable c g + 1) * hg

theorem imaginary_lift (γ X j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hγ : constantTable c γ ^ 2 = constantTable c X - 1) :
    constantTable c (imaginaryLift c.q c.F c.R c.S γ X j N) ^ 2 = -1 := by
  exact imaginary_lift_scaled c 1 γ X j N odd inv nil (by rw [_root_.one_mul, hγ])

#print axioms subst_imaginaryLift
#print axioms constant_geometric
#print axioms imaginary_lift_scaled
#print axioms imaginary_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
