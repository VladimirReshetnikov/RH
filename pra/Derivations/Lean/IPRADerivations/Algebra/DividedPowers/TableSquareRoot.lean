import IPRADerivations.Algebra.DividedPowers.TableAffineRows
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # Reading a square root of a negative integer from a constant table

An exact equality of the raw coefficient codes follows from one
nonempty table, provided multiplication by the unit fixes the root. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_scalar_square_of_table (c : TableContext Γ) (α δ : PTm n)
    (hN : Γ ⊢[PRAAx] le one c.N)
    (fix : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α)
    (sq : constantTable c α ^ 2 = -tableScalar c δ) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐ coeffScale c.q c.F (pred c.q)
      (coeffScalar c.q c.F c.R c.S δ) := by
  refine of_table_const_exact c hN ?_ ?_ ?_
  · exact (coeff_mul_assoc _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ fix (.eqRefl _))
  · exact (coeff_scalar_right _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (scalar_right_congr _ _ _ (scalar_unit_fixed _ _ _ _ _ c.hq c.hF c.hR))
  · refine (constant_table_mul c α α).trans ?_
    rw [← _root_.pow_two, sq]
    exact (of_table_const_neg c _).symm

theorem coeff_square_of_table (c : TableContext Γ) (α : PTm n) (m : ℕ)
    (hN : Γ ⊢[PRAAx] le one c.N)
    (fix : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α)
    (sq : constantTable c α ^ 2 = -(m : Carrier c)) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐ coeffScale c.q c.F (pred c.q)
      (coeffScalar c.q c.F c.R c.S (num m)) := by
  refine coeff_scalar_square_of_table c α (num m) hN fix ?_
  rw [sq, tableScalar, constant_table_scale_num, constant_table_one, _root_.mul_one]

#print axioms coeff_scalar_square_of_table
#print axioms coeff_square_of_table

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
