import IPRADerivations.Algebra.DividedPowers.OddMapCalibration

/-! # Recover the normalized slope before choosing polynomial rows

The denominator slope may be given as an equality in the target
coefficient ring. A base preimage can then be scaled in the source
and the result read back in the extension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {c : TableContext Γ}

theorem normalize_mapped_slope (f : PTm 2) (x D δ j b : PTm n) {y : Carrier c}
    (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (scale : Γ ⊢[PRAAx] homNatScale f c.q D c.q c.F x)
    (read : y = constantTable c (inst2 f b x)) :
    y = tableScalar c δ * constantTable c (inst2 f (coeffScale c.q D j b) x) := by
  have map := coeff_map_scale f c.q D c.q c.F x j j b (hom_nat_scale_at f c.q D c.q c.F x j scale)
  rw [constant_table_congr c map, constant_table_scale, ← _root_.mul_assoc,
    table_scalar_inverse c δ j inv, _root_.one_mul, read]

#print axioms normalize_mapped_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
