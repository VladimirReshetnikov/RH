import IPRADerivations.Algebra.DividedPowers.TableUnitIff
import IPRADerivations.Algebra.DividedPowers.TableUnitAnyPrecision
import IPRADerivations.Algebra.DividedPowers.OrdinaryUnitAnyPrecision
import IPRADerivations.Algebra.DividedPowers.ReductionSameTables
import IPRADerivations.Algebra.DividedPowers.OrdinaryReduction

/-! # Units and reduction of the modulus, at any precision

`reduction_isUnit_iff` and `jet_reduction_isUnit_iff` say that a table or a
series over a monic packet modulo `q` is a unit exactly when its reduction
modulo a divisor `Q` is, provided `q ∣ Q^N` for a numeral `N`: they pass
through a nilpotent ideal, and nilpotency needs a numeral exponent.

The equivalences hold with a term exponent, at positive length
(`reduction_isUnit_iff_any`, `jet_reduction_isUnit_iff_any`). A unit of the
reduced ring has an invertible constant term modulo `Q`
(`table_constant_inverse_of_unit`); that inverse lifts to the packet modulo `q`
for `q ∣ Q^k` with `k` a term (`residue_unit_lift`); and a table with an
invertible constant term is a unit (`table_unit_of_constant_inverse`). No
ideal is used. With `Q = p`, `q = p^k`: a table or a series over `ℤ/p^k` is a
unit exactly when it is one modulo `p`, uniformly in `k`. -/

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

/-- If `q` divides `Q^k` for a term `k`, a table of positive length is invertible exactly when
its reduction modulo `Q` is invertible. -/
theorem reduction_isUnit_iff_any (c : TableContext Γ) (Q T k : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hk : Γ ⊢[PRAAx] dvd c.q (pw Q k))
    (hn : Γ ⊢[PRAAx] le one c.N) (e : Carrier c) :
    IsUnit (reductionMap c Q T c.N hQ dv (le_refl c.N) e) ↔ IsUnit e := by
  constructor
  · intro h
    induction e using table_ind c with
    | _ A =>
      rw [reductionMap_table] at h
      obtain ⟨b, hb⟩ := table_constant_inverse_of_unit (reducedContext c Q T c.N hQ) A hn h
      exact table_unit_of_residue_inverse_any c Q T k hQ dv hk A b
        ((coeff_mul_comm Q c.F (residueRelation c.q Q c.F c.R) T (entry A zero) b
          (le_trans Common.one_le_two hQ) c.hF).eqTrans hb)
  · exact fun h => h.map _

#print axioms reduction_isUnit_iff_any

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing (reducedContext)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `q` divides `Q^k` for a term `k`, a series of positive length is invertible exactly when
its reduction modulo `Q` is invertible. -/
theorem jet_reduction_isUnit_iff_any (c : TableContext Γ) (Q T k : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hk : Γ ⊢[PRAAx] dvd c.q (pw Q k))
    (hn : Γ ⊢[PRAAx] le one c.N) (e : Jet c) :
    IsUnit (jetReductionMap c Q T hQ dv e) ↔ IsUnit e := by
  constructor
  · intro h
    induction e using jet_ind c with
    | _ A =>
      rw [jetReductionMap_ofJet] at h
      obtain ⟨b, hb⟩ := jet_constant_inverse_of_unit (reducedContext c Q T c.N hQ) A hn h
      exact jet_unit_of_residue_inverse_any c Q T k hQ dv hk A b hn
        ((coeff_mul_comm Q c.F (residueRelation c.q Q c.F c.R) T (entry A zero) b
          (le_trans Common.one_le_two hQ) c.hF).eqTrans hb)
  · exact fun h => h.map _

#print axioms jet_reduction_isUnit_iff_any

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
