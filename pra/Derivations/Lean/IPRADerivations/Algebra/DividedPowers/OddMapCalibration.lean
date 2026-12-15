import IPRADerivations.Algebra.DividedPowers.OddMapQuadratic

/-! # Read a common parameter from a denominator table

At a quadratic map of degree δ, multiply row one by a modular
inverse of δ. If the row is the image of a base coefficient, this
calculation can be done in the base before applying the map. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {c : TableContext Γ} {T : PTm n} {t : ℕ} {Q : Polynomial (Carrier c)}

theorem slope_calibration (δ j : PTm n) (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (rows : PolynomialRows c T (t+2) Q) :
    Q.coeff 1 = tableScalar c δ * constantTable c (coeffScale c.q c.F j (entry T one)) := by
  rw [constant_table_scale, ← _root_.mul_assoc, table_scalar_inverse c δ j inv, _root_.one_mul]
  exact (rows.row 1 (by omega)).symm

theorem mapped_slope_calibration (f : PTm 2) (x D δ j b : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (scale : Γ ⊢[PRAAx] homNatScale f c.q D c.q c.F x)
    (rows : PolynomialRows c T (t+2) Q)
    (read : Γ ⊢[PRAAx] entry T one ≐ inst2 f b x) :
    Q.coeff 1 = tableScalar c δ * constantTable c (inst2 f (coeffScale c.q D j b) x) := by
  have map := coeff_map_scale f c.q D c.q c.F x j j b (hom_nat_scale_at f c.q D c.q c.F x j scale)
  have h := (scalar_right_congr c.q c.F j read).eqTrans map.eqSymm
  exact (slope_calibration δ j inv rows).trans
    (congrArg (tableScalar c δ * ·) (constant_table_congr c h))

#print axioms slope_calibration
#print axioms mapped_slope_calibration

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
