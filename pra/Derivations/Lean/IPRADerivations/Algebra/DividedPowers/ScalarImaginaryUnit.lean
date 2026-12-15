import IPRADerivations.Algebra.DividedPowers.TableHensel
import IPRADerivations.Algebra.DividedPowers.TableSquareRoot
import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Reversing a square by a scalar imaginary unit

At p congruent to 1 modulo 4, Hensel lifting gives a scalar
square root of −1. Negating any represented square therefore
requires no change in the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Polynomial Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n}

theorem scalar_imaginary_unit (hp : p.Prime) (mod4 : p % 4 = 1)
    (hq : c.q = pw (num p) k) (hk : Γ ⊢[PRAAx] le one k) :
    ∃ x : PTm n, tableScalar c x ^ 2 = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have sq : a^2 = -1 := (pow_two _).trans ha.symm
  have nz : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at sq
    exact neg_ne_zero.mpr one_ne_zero sq.symm
  have two' : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  norm_num at two'
  let P : Polynomial ℤ := Polynomial.X^2 + 1
  have root : (↑(P.eval (a.val : ℤ)) : ZMod p) = 0 := by
    simp [P, sq]
  have simple : (↑(P.derivative.eval (a.val : ℤ)) : ZMod p) ≠ 0 := by
    simpa [P] using mul_ne_zero two' nz
  obtain ⟨x, _, hx, _⟩ := table_hensel c hp hq hk P a.val root simple
  exact ⟨x, eq_neg_of_add_eq_zero_left (by simpa [P] using hx)⟩

theorem negative_square_code (hp : p.Prime) (mod4 : p % 4 = 1)
    (hq : c.q = pw (num p) k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (z δ : PTm n) (hz : constantTable c z ^ 2 = tableScalar c δ) :
    ∃ α : PTm n, FixedCoefficient c α ∧
      (Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
        coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) := by
  obtain ⟨x, hx⟩ := scalar_imaginary_unit c hp mod4 hq hk
  let α := coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (coeffScale c.q c.F x z)
  have fixed : FixedCoefficient c α := (FixedCoefficient.unit c).mul _
  refine ⟨α, fixed, coeff_scalar_square_of_table c α δ hn fixed ?_⟩
  unfold α
  rw [constant_table_mul, constant_table_one, _root_.one_mul, constant_table_scale, mul_pow, hx, hz,
    neg_one_mul]

#print axioms scalar_imaginary_unit
#print axioms negative_square_code

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
