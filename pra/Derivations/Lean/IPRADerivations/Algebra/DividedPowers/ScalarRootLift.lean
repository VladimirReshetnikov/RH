import IPRADerivations.Algebra.DividedPowers.ImaginaryLift
import IPRADerivations.Algebra.DividedPowers.TableSquareRoot
import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Lifting a square root of a negative unit

If γ² = X − δ and bδ = 1, then γ² = δ(bX − 1). Apply the finite
square-root correction to bX, which has the same nilpotence bound as X.
Multiplication by the unit fixes the output code even if γ was unreduced.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarRootLift (q F R S γ X b j N : PTm n) :=
  coeffMul q F R S (coeffUnit q F R S)
    (imaginaryLift q F R S γ (coeffScale q F b X) j N)

omit [Coefficients] in
ipra_subst scalarRootLift [subst_coeffMul, subst_coeffUnit, subst_imaginaryLift, subst_coeffScale]

variable (c : TableContext Γ)

theorem scalar_root_fixed (γ X b j N : PTm n) :
    FixedCoefficient c (scalarRootLift c.q c.F c.R c.S γ X b j N) :=
  (FixedCoefficient.unit c).mul _

variable [ModularCoefficients]

theorem scalar_root_lift (γ X δ b j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (unit : Γ ⊢[PRAAx] rem (b * δ) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hγ : constantTable c γ ^ 2 = constantTable c X - tableScalar c δ) :
    constantTable c (scalarRootLift c.q c.F c.R c.S γ X b j N) ^ 2 = -tableScalar c δ := by
  unfold scalarRootLift
  rw [constant_table_mul, constant_table_one, _root_.one_mul]
  refine imaginary_lift_scaled c _ _ _ _ _ odd inv ?_ ?_
  · exact (coeff_power_scaled _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
      ((scalar_right_congr _ _ _ nil).eqTrans (scalar_zero_vec _ _ _))
  · rw [hγ, constant_table_scale, _root_.mul_sub, ← _root_.mul_assoc,
      table_scalar_inverse c δ b unit, _root_.one_mul, _root_.mul_one]

theorem scalar_root_square (γ X δ b j N : PTm n)
    (len : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (unit : Γ ⊢[PRAAx] rem (b * δ) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hγ : constantTable c γ ^ 2 = constantTable c X - tableScalar c δ) :
    let α := scalarRootLift c.q c.F c.R c.S γ X b j N
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ) :=
  coeff_scalar_square_of_table c _ _ len (scalar_root_fixed c γ X b j N)
    (scalar_root_lift c γ X δ b j N odd inv unit nil hγ)

#print axioms subst_scalarRootLift
#print axioms scalar_root_fixed
#print axioms scalar_root_lift
#print axioms scalar_root_square

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
