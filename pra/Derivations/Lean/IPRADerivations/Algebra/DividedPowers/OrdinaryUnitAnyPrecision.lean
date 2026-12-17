import IPRADerivations.Algebra.DividedPowers.ResidueUnitLift
import IPRADerivations.Algebra.DividedPowers.OrdinaryUnitCriterion

/-! # Invertibility of an ordinary series from its constant term modulo a divisor, at any precision

`jet_unit_of_residue_inverse` needs a numeral `N` with `q ∣ Q^N`, because it
goes through a nilpotent ideal of the series ring. The conclusion holds with
a term exponent: if the constant term of a series has an inverse in the
packet modulo a divisor `Q` of `q`, and `q ∣ Q^k` for a term `k`, then the
series is a unit modulo `q` (`jet_unit_of_residue_inverse_any`). The inverse
of the constant term modulo `q` is the one of `residue_unit_lift`, and
`jet_unit_of_constant_inverse` does the rest. With `Q = p` and `q = p^k`:
a series over `ℤ/p^k` is invertible as soon as its constant term is
invertible modulo `p`, for every `k`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A series whose constant term has an inverse in the packet modulo a divisor `Q` of `q` is a
unit modulo `q`, when `q` divides `Q^k` for a term `k`. -/
theorem jet_unit_of_residue_inverse_any (c : TableContext Γ) (Q T k : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q)
    (hk : Γ ⊢[PRAAx] dvd c.q (pw Q k)) (A b : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (inv : Γ ⊢[PRAAx] coeffMul Q c.F (residueRelation c.q Q c.F c.R) T (entry A zero) b ≐
      coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) :
    IsUnit (ofJet c A) := by
  obtain ⟨w, hw⟩ := TableRing.residue_unit_lift c.q Q c.F c.R c.S T (entry A zero) b k
    c.hq hQ c.hF c.hR dv hk inv
  exact jet_unit_of_constant_inverse c A w hn
    ((coeff_mul_comm c.q c.F c.R c.S w (entry A zero) (table_modulus_pos c) c.hF).eqTrans hw)

#print axioms jet_unit_of_residue_inverse_any

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
