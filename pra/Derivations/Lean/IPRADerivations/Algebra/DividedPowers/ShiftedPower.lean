import IPRADerivations.Algebra.DividedPowers.ExtensionRoots
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare

/-! # Read shifted squares and scalar powers in the table ring

The weight may be a signed inverse of two. Neither reading
needs an inverse for X or a lower bound on table length. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem constant_shifted_square (γ : PTm n) :
    constantTable c γ ^ 2 = constantTable c (shiftedSquare c.q c.F c.R c.S γ) - 1 := by
  unfold shiftedSquare
  rw [constant_table_add,constant_table_power_two,constant_table_one]
  ring

theorem constant_scalar_power (X u : PTm n) (D p : ℕ)
    (h : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X (num D) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F u (coeffUnit c.q c.F c.R c.S))) :
    constantTable c X ^ D = (p : Carrier c) * tableScalar c u := by
  rw [← constant_table_power_num,constant_table_congr c h,constant_table_scale_num]
  rfl

theorem constant_negative_power (X : PTm n) (D p : ℕ)
    (h : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X (num D) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F (pred c.q) (coeffUnit c.q c.F c.R c.S))) :
    constantTable c X ^ D = -(p : Carrier c) := by
  rw [constant_scalar_power c X _ D p h,table_scalar_neg_one]
  ring

theorem constant_negative_half_power (X j : PTm n) (D p : ℕ)
    (inv : Γ ⊢[PRAAx] rem (j * two) c.q ≐ one)
    (h : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X (num D) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F (pred c.q * j) (coeffUnit c.q c.F c.R c.S))) :
    2 * constantTable c X ^ D = -(p : Carrier c) := by
  have hu : tableScalar c (pred c.q * j) = -tableScalar c j := by
    refine (constant_table_congr c (scale_mul _ _ _ _ _ (table_modulus_pos c)).eqSymm).trans ?_
    exact of_table_const_neg c _
  have hj := table_scalar_inverse c (num 2) j inv
  rw [table_scalar_num] at hj
  norm_num at hj
  rw [constant_scalar_power c X _ D p h,hu]
  linear_combination -(p : Carrier c) * hj

#print axioms constant_shifted_square
#print axioms constant_scalar_power
#print axioms constant_negative_power
#print axioms constant_negative_half_power

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
