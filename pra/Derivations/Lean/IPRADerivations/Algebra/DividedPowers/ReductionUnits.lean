import IPRADerivations.Algebra.DividedPowers.ReductionQuotient
import IPRADerivations.Algebra.DividedPowers.TablePolynomialScalar
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Units of a table ring are detected modulo a nilpotent divisor

Let `(q, F, R, S)` be a monic packet and `Q` a divisor of `q` such that `q`
divides a power `Q^N` with a numeral exponent; for example `Q = p` and
`q = p^k` with `k ≤ N`. Then the scalar `Q` is nilpotent in the ring of
divided-power tables (`table_scalar_nilpotent`), the kernel of the reduction
modulo `Q` is a nilpotent ideal, and a table is invertible exactly when its
reduction modulo `Q` is invertible (`reduction_isUnit_iff`).

`table_scalar_pow` and `table_scalar_zero_of_dvd` are the two facts about
scalars: `tableScalar c a ^ N = tableScalar c (a^N)`, and the scalar of a
multiple of the modulus is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scalar of a multiple of the modulus is zero. -/
theorem table_scalar_zero_of_dvd (c : TableContext Γ) {m : PTm n}
    (h : Γ ⊢[PRAAx] dvd c.q m) : tableScalar c m = 0 := by
  have z : tableScalar c (zero : PTm n) = 0 :=
    (show tableScalar c (num 0) = ((0 : ℕ) : Carrier c) from table_scalar_num c 0).trans
      Nat.cast_zero
  exact (table_scalar_residue c (h.eqTrans (rem_zero c.q).eqSymm)).trans z

/-- A power of a scalar is the scalar of the power. -/
theorem table_scalar_pow (c : TableContext Γ) (a : PTm n) (N : ℕ) :
    tableScalar c a ^ N = tableScalar c (pw a (num N)) := by
  induction N with
  | zero =>
    have one_scalar : tableScalar c one = 1 :=
      (show tableScalar c (num 1) = ((1 : ℕ) : Carrier c) from table_scalar_num c 1).trans
        Nat.cast_one
    rw [_root_.pow_zero]
    exact ((table_scalar_residue c (congrAp2 remF (pw_zero a) (.eqRefl c.q))).trans
      one_scalar).symm
  | succ N ih =>
    rw [_root_.pow_succ, ih, ← table_scalar_mul]
    exact (table_scalar_residue c (congrAp2 remF (pw_succ a (num N)) (.eqRefl c.q))).symm

/-- A scalar some numeral power of which is a multiple of the modulus is nilpotent. -/
theorem table_scalar_nilpotent (c : TableContext Γ) (Q : PTm n) (N : ℕ)
    (h : Γ ⊢[PRAAx] dvd c.q (pw Q (num N))) : IsNilpotent (tableScalar c Q) :=
  ⟨N, (table_scalar_pow c Q N).trans (table_scalar_zero_of_dvd c h)⟩

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem reductionQuotientEquiv_mk (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (e : Carrier c) :
    reductionQuotientEquiv c Q T hQ dv (Ideal.Quotient.mk _ e) =
      reductionMap c Q T c.N hQ dv (le_refl c.N) e := rfl

/-- If `q` divides a numeral power of `Q`, a table is invertible exactly when its reduction modulo
`Q` is invertible. -/
theorem reduction_isUnit_iff (c : TableContext Γ) (Q T : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (N : ℕ) (hN : Γ ⊢[PRAAx] dvd c.q (pw Q (num N)))
    (e : Carrier c) :
    IsUnit (reductionMap c Q T c.N hQ dv (le_refl c.N) e) ↔ IsUnit e := by
  have nil : IsNilpotent (Ideal.span {tableScalar c Q}) := by
    refine ⟨N, ?_⟩
    rw [Ideal.span_singleton_pow, table_scalar_pow, table_scalar_zero_of_dvd c hN]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  rw [← nil.isUnit_quotient_mk_iff (x := e), ← reductionQuotientEquiv_mk c Q T hQ dv e]
  exact isUnit_map_iff (reductionQuotientEquiv c Q T hQ dv) _

#print axioms table_scalar_zero_of_dvd
#print axioms table_scalar_pow
#print axioms table_scalar_nilpotent
#print axioms reductionQuotientEquiv_mk
#print axioms reduction_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
