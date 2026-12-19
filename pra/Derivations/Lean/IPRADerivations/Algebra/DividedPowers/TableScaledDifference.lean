import IPRADerivations.Algebra.DividedPowers.TablePrimeRow
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # Read an equality of scaled constants modulo a principal ideal

A table multiple of a constant can be replaced by the initial row
when the other terms are constant. The unit acts by reduction, so
the scaled representatives obtained this way are equal as codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_scaled_constant (c : TableContext Γ) (a X Y : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : tableScalar c a * constantTable c X = tableScalar c a * constantTable c Y) :
    Γ ⊢[PRAAx] coeffScale c.q c.F a X ≐ coeffScale c.q c.F a Y := by
  have fixed (W : PTm n) :
      Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
        (coeffScale c.q c.F a W) ≐ coeffScale c.q c.F a W := by
    refine (UnitReduction.unit_action _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
    refine (scale_mul _ _ _ _ _ (table_modulus_pos c)).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  rw [← constant_table_scale, ← constant_table_scale] at eq
  exact of_table_const_exact c hn (fixed X) (fixed Y) eq

theorem scaled_constant_difference (c : TableContext Γ) (p ρ X Y : PTm n)
    (hd : Γ ⊢[PRAAx] le one c.N)
    (eq : ∃ Z : Carrier c, tableScalar c p * constantTable c X =
      tableScalar c p * constantTable c Y + tableScalar c p * constantTable c ρ * Z) :
    ∃ E : PTm n, Γ ⊢[PRAAx] coeffScale c.q c.F p X ≐
      coeffScale c.q c.F p (coeffAdd c.q c.F Y (coeffMul c.q c.F c.R c.S ρ E)) := by
  obtain ⟨Z,hZ⟩ := eq
  induction Z using table_ind c
  rename_i T
  have h := congrArg (row c zero hd) hZ
  rw [row_add c zero hd, _root_.mul_assoc (tableScalar c p) (constantTable c ρ),
    row_scalar c zero hd p, row_scalar c zero hd p, row_scalar c zero hd p,
    row_act c zero hd ρ, row_constant c hd X, row_constant c hd Y, row_table c zero hd T] at h
  let W := coeffAdd c.q c.F Y (coeffMul c.q c.F c.R c.S ρ (entry T zero))
  refine ⟨entry T zero, exact_scaled_constant c p X W hd ?_⟩
  unfold W
  rw [constant_table_add, constant_table_mul, _root_.mul_add]
  exact h

#print axioms exact_scaled_constant
#print axioms scaled_constant_difference

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
