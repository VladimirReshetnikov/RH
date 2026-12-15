import IPRADerivations.Algebra.DividedPowers.TableHensel

/-! # A nonzero first digit gives a scalar unit at every precision

The inverse of 1 + pt is the fixed point of x ↦ 1 − ptx.
This construction applies even when the exponent of p in the
modulus has no numeral upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open Polynomial

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n}

theorem one_add_scalar_unit (hp : p.Prime) (hq : c.q = pw (num p) k) (t : PTm n) :
    IsUnit (1 + p * tableScalar c t) := by
  let f := (var 1 * var 0 : PTm 2)
  have hf : PreservesResidues f := by
    intro l Δ m a x y hm h
    simpa [f, inst2] using rem_mul_congr (Common.pos_of_one_le hm) (.eqRefl (rem a m)) h
  let b := pred c.q * t
  let x := contraction f (num p) (num 1) b k
  have pos := le_trans Common.one_le_two (num_prime (Γ := Γ) hp).andE₁
  have fixed : Γ ⊢[PRAAx] rem x c.q ≐ rem (num 1 + num p * (b * x)) c.q := by
    have h := contraction_fixed f hf (num p) (num 1) b k pos
    dsimp only at h
    rw [← hq] at h
    simpa [x, inst2, f] using h
  have value := table_scalar_residue c fixed
  rw [table_scalar_add, table_scalar_mul, table_scalar_mul, table_scalar_num, table_scalar_num] at value
  unfold b at value
  rw [table_scalar_mul, table_scalar_neg_one, Nat.cast_one] at value
  refine isUnit_iff_exists_inv.mpr ⟨tableScalar c x, ?_⟩
  linear_combination value

theorem unit_first_digit (hp : p.Prime) (hq : c.q = pw (num p) k)
    (a : ℤ) (ha : (a : ZMod p) ≠ 0) (t : PTm n) :
    IsUnit ((a : Carrier c) + p * tableScalar c t) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let j := ((a : ZMod p)⁻¹).val
  have jval : (j : ZMod p) = (a : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have div : (p : ℤ) ∣ (j : ℤ)*a - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, jval, inv_mul_cancel₀ ha, sub_self]
  obtain ⟨d, hd⟩ := div
  have eq := congrArg (fun z : ℤ => (z : Carrier c)) hd
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one] at eq
  obtain ⟨g, _, hg⟩ := scalar_polynomial_code c (C d)
  let D := inst2 g zero (pred c.q)
  have code : tableScalar c D = (d : Carrier c) := (hg zero).trans (aeval_C _ _)
  apply isUnit_of_mul_isUnit_right (x := (j : Carrier c))
  convert one_add_scalar_unit c hp hq (D + num j * t) using 1
  rw [table_scalar_add, table_scalar_mul, code, table_scalar_num]
  linear_combination eq

theorem unit_polynomial_value (hp : p.Prime) (hq : c.q = pw (num p) k)
    (a : ℤ) (P : ℤ[X]) (ha : (↑(P.eval a) : ZMod p) ≠ 0) (t : PTm n) :
    IsUnit (aeval ((a : Carrier c) + p * tableScalar c t) P) := by
  let Q := (taylor a P).divX.comp (C (p : ℤ) * Polynomial.X)
  obtain ⟨g, _, hg⟩ := scalar_polynomial_code c Q
  let x := tableScalar c t
  have read : tableScalar c (inst2 g t (pred c.q)) = aeval (p * x) (taylor a P).divX := by
    unfold Q at hg
    rw [hg, aeval_comp, map_mul, aeval_X, aeval_C, map_natCast]
  have eq : aeval ((a : Carrier c) + p*x) P = aeval (p*x) (taylor a P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, _root_.add_comm]
    rfl
  rw [eq, PrincipalResidue.split_eval, taylor_coeff_zero, ← read,
    _root_.mul_assoc, _root_.add_comm, ← table_scalar_mul]
  exact unit_first_digit c hp hq _ ha _

#print axioms unit_polynomial_value
#print axioms one_add_scalar_unit
#print axioms unit_first_digit

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
