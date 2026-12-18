import IPRADerivations.Algebra.DividedPowers.TableInternalPower
import IPRADerivations.Algebra.DividedPowers.OrdinaryPower

/-! # Internal powers at numeral exponents are the powers of the ring

`tablePow` and `jetPow` take an exponent that is a term. At a numeral they are
the natural powers of the ring of divided-power tables and of the ring of
ordinary truncated series (`tablePow_num`, `jetPow_num`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The internal power of a class of tables at a numeral is the natural power. -/
theorem tablePow_num (A : Carrier c) (d : ℕ) : tablePow c A (num d) = A ^ d := by
  induction d with
  | zero => exact (tablePow_zero c A).trans (pow_zero A).symm
  | succ d ih =>
    exact (tablePow_succ c A (num d)).trans ((congrArg (· * A) ih).trans (pow_succ A d).symm)

#print axioms tablePow_num

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The internal power of a class of series at a numeral is the natural power. -/
theorem jetPow_num (A : Jet c) (d : ℕ) : jetPow c A (num d) = A ^ d := by
  induction d with
  | zero => exact (jetPow_zero c A).trans (pow_zero A).symm
  | succ d ih =>
    exact (jetPow_succ c A (num d)).trans ((congrArg (· * A) ih).trans (pow_succ A d).symm)

#print axioms jetPow_num

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
