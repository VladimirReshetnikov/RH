import IPRADerivations.Algebra.DividedPowers.OrdinaryReduction
import IPRADerivations.Algebra.DividedPowers.ReductionUnits

/-! # Units of the ring of ordinary series are detected modulo a nilpotent divisor

The counterpart for `Jet c` of `TableRing.reduction_isUnit_iff`. For a monic
packet `(q, F, R, S)` and a divisor `Q` of `q` such that `q` divides `Q^N`
with a numeral `N`, an ordinary truncated series is invertible exactly when
its reduction modulo `Q` is invertible (`jet_reduction_isUnit_iff`). With
`Q = p` and `q = p^k`, `k ≤ N`, a series over `ℤ/p^k` is a unit as soon as it
is a unit modulo `p`.

Scalars of the two rings have the same underlying class of tables
(`scalar_val`), and products of scalars agree, so the facts on scalars come
from those of the table ring: `scalar_mul`, `scalar_pow`,
`scalar_zero_of_dvd`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open TableRing (reducedContext)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- A scalar of the series ring has the class of the scalar of the table ring. -/
theorem scalar_val (c : TableContext Γ) (a : PTm n) :
    (scalar c a).val = TableRing.tableScalar c a := rfl

theorem scalar_mul (c : TableContext Γ) (a b : PTm n) :
    scalar c a * scalar c b = scalar c (a * b) := by
  unfold scalar
  rw [← constant_product]
  exact congrArg Jet.mk ((TableRing.constant_table_mul c _ _).trans
    (TableRing.table_scalar_mul c a b).symm)

theorem scalar_zero_of_dvd (c : TableContext Γ) {m : PTm n} (h : Γ ⊢[PRAAx] dvd c.q m) :
    scalar c m = 0 :=
  congrArg Jet.mk (TableRing.table_scalar_zero_of_dvd c h)

theorem scalar_pow (c : TableContext Γ) (a : PTm n) (N : ℕ) :
    scalar c a ^ N = scalar c (pw a (num N)) := by
  induction N with
  | zero =>
    rw [_root_.pow_zero]
    exact congrArg Jet.mk ((_root_.pow_zero _).symm.trans (TableRing.table_scalar_pow c a 0))
  | succ N ih =>
    rw [_root_.pow_succ, ih, scalar_mul]
    exact congrArg Jet.mk
      (TableRing.table_scalar_residue c (congrAp2 remF (pw_succ a (num N)) (.eqRefl c.q))).symm

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem jetReductionQuotientEquiv_mk (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (e : Jet c) :
    jetReductionQuotientEquiv c Q T hQ dv (Ideal.Quotient.mk _ e) =
      jetReductionMap c Q T hQ dv e := rfl

/-- If `q` divides a numeral power of `Q`, an ordinary truncated series is invertible exactly
when its reduction modulo `Q` is invertible. -/
theorem jet_reduction_isUnit_iff (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (N : ℕ)
    (hN : Γ ⊢[PRAAx] dvd c.q (pw Q (num N))) (e : Jet c) :
    IsUnit (jetReductionMap c Q T hQ dv e) ↔ IsUnit e := by
  have nil : IsNilpotent (Ideal.span {scalar c Q}) := by
    refine ⟨N, ?_⟩
    rw [Ideal.span_singleton_pow, scalar_pow, scalar_zero_of_dvd c hN]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  rw [← nil.isUnit_quotient_mk_iff (x := e), ← jetReductionQuotientEquiv_mk c Q T hQ dv e]
  exact isUnit_map_iff (jetReductionQuotientEquiv c Q T hQ dv) _

#print axioms scalar_val
#print axioms scalar_mul
#print axioms scalar_zero_of_dvd
#print axioms scalar_pow
#print axioms jetReductionQuotientEquiv_mk
#print axioms jet_reduction_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
