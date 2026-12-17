import IPRADerivations.Algebra.DividedPowers.ResidueUnitLift
import IPRADerivations.Algebra.DividedPowers.TablePowerRule

/-! # Invertibility of a divided-power table from its constant term modulo a divisor

The counterpart of `OrdinaryRing.jet_unit_of_residue_inverse_any` for the ring
of divided-power tables: if the constant term of a table has an inverse in the
packet modulo a divisor `Q` of `q`, and `q ∣ Q^k` for a term `k`, then the
table is a unit modulo `q` (`table_unit_of_residue_inverse_any`). The inverse
of the constant term modulo `q` is the one of `residue_unit_lift`, and
`table_unit_of_constant_inverse` does the rest. With `Q = p` and `q = p^k`:
a divided-power table over `ℤ/p^k` is invertible as soon as its constant term
is invertible modulo `p`, for every `k` and every length. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A divided-power table whose constant term has an inverse in the packet modulo a divisor `Q`
of `q` is a unit modulo `q`, when `q` divides `Q^k` for a term `k`. -/
theorem table_unit_of_residue_inverse_any (c : TableContext Γ) (Q T k : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q)
    (hk : Γ ⊢[PRAAx] dvd c.q (pw Q k)) (A b : PTm n)
    (inv : Γ ⊢[PRAAx] coeffMul Q c.F (residueRelation c.q Q c.F c.R) T (entry A zero) b ≐
      coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) :
    IsUnit (ofTable c A) := by
  obtain ⟨w, hw⟩ := residue_unit_lift c.q Q c.F c.R c.S T (entry A zero) b k
    c.hq hQ c.hF c.hR dv hk inv
  exact table_unit_of_constant_inverse c A w
    ((coeff_mul_comm c.q c.F c.R c.S w (entry A zero) (table_modulus_pos c) c.hF).eqTrans hw)

#print axioms table_unit_of_residue_inverse_any

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
