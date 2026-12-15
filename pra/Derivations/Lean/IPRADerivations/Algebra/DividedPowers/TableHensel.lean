import IPRADerivations.Algebra.DividedPowers.TablePolynomialScalar
import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.HenselContraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.Foundations.NumeralArithmetic
import Mathlib.Algebra.Field.ZMod

/-! # A simple root lifts to a scalar code at arbitrary precision

The prime, polynomial and first digit are fixed. The exponent can be
an arbitrary positive term. Only the derivative at the first digit
needs inversion, and its inverse modulo p is chosen before iteration. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime not_dvd_num)
open Coefficients Polynomial

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)
  {p : ℕ} {k : PTm n}

theorem table_unit_of_coprime (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) {j : ℕ} (hj : ¬ p ∣ j) : IsUnit (j : Carrier c) := by
  have nonzero : Γ ⊢[PRAAx] neg (rem (num j) (num p) ≐ zero) :=
    .impI (not_dvd_num j p hp.pos (mt Nat.dvd_of_mod_eq_zero hj) (.eqRefl _) .hyp0)
  have inv := prime_power_inverse _ _ _ (num_prime hp) hk nonzero
  rw [← hq] at inv
  rw [← table_scalar_num]
  exact isUnit_iff_exists_inv.mpr ⟨_, table_scalar_inverse c _ _ inv⟩

theorem table_hensel (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (P : ℤ[X]) (a : ℤ)
    (root : (↑(P.eval a) : ZMod p) = 0) (simple : (↑(P.derivative.eval a) : ZMod p) ≠ 0) :
    ∃ x u : PTm n, aeval (tableScalar c x) P = 0 ∧
      tableScalar c x = (a : Carrier c) + p * tableScalar c u := by
  haveI : Fact p.Prime := ⟨hp⟩
  let j := ((↑(P.derivative.eval a) : ZMod p)⁻¹).val
  have jval : (j : ZMod p) = (↑(P.derivative.eval a) : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have hj : ¬ p ∣ j := by
    intro h
    exact inv_ne_zero simple (jval.symm.trans ((ZMod.natCast_eq_zero_iff j p).mpr h))
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp root
  have inverse : (p : ℤ) ∣ (j : ℤ) * P.derivative.eval a - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, jval, inv_mul_cancel₀ simple,
      sub_self]
  obtain ⟨d, hd⟩ := inverse
  have inv : (j : ℤ) * P.derivative.eval a = 1 + p*d :=
    (sub_eq_iff_eq_add.mp hd).trans (_root_.add_comm _ _)
  have pos := le_trans Common.one_le_two (num_prime (Γ := Γ) hp).andE₁
  obtain ⟨u, hu⟩ := scalar_fixed_point c (num p) k pos hq (-(j : ℤ)*b) (henselTail P a d p j)
  rw [table_scalar_num] at hu
  obtain ⟨f, _, read⟩ := scalar_polynomial_code c (C a)
  let A := inst2 f zero (pred c.q)
  have code : tableScalar c A = (a : Carrier c) := (read zero).trans (aeval_C _ _)
  have val : tableScalar c (A + num p * u) = (a : Carrier c) + p * tableScalar c u := by
    rw [table_scalar_add, table_scalar_mul, code, table_scalar_num]
  refine ⟨_, u, ?_, val⟩
  rw [val]
  exact root_of_contraction P a b d p j hb inv (table_unit_of_coprime c hp hq hk hj) _ hu

#print axioms table_unit_of_coprime
#print axioms table_hensel

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
