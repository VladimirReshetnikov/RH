import IPRADerivations.Algebra.DividedPowers.TableHensel
import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.FourthPowerResidue

/-! # Square roots of scalar ratios in a table containing a nonsquare root

A unit ratio is a square modulo p either directly or after dividing by
a prescribed nonsquare. Only the scalar equation is lifted by Hensel.
In the second case multiply the lift by the given coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Polynomial Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n}

theorem scalar_square_ratio [Fact p.Prime] (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (odd : (2 : ZMod p) ≠ 0)
    {a b : ℤ} (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
    (sq : IsSquare ((b : ZMod p) / a)) :
    ∃ x : PTm n, a * tableScalar c x ^ 2 = b := by
  obtain ⟨y, hy⟩ := sq
  have root : (a : ZMod p) * y^2 = b := by
    rw [_root_.pow_two, ← hy, mul_div_cancel₀ _ ha]
  have nz : y ≠ 0 := by
    intro h
    apply hb
    rw [← root, h]
    simp
  let P : ℤ[X] := C a * Polynomial.X^2 - C b
  have r : (↑(P.eval (y.val : ℤ)) : ZMod p) = 0 := by simp [P, root]
  have s : (↑(P.derivative.eval (y.val : ℤ)) : ZMod p) ≠ 0 := by
    simpa [P] using mul_ne_zero ha (mul_ne_zero odd nz)
  obtain ⟨x, _, eq, _⟩ := table_hensel c hp hq hk P y.val r s
  exact ⟨x, sub_eq_zero.mp (by simpa [P] using eq)⟩

theorem square_ratio_extension [Fact p.Prime] (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (odd : (2 : ZMod p) ≠ 0)
    {a b δ : ℤ} (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
    (ns : ¬ IsSquare (δ : ZMod p)) (K : PTm n) (root : constantTable c K ^ 2 = δ) :
    ∃ z : PTm n, FixedCoefficient c z ∧ a * constantTable c z ^ 2 = b := by
  by_cases h : IsSquare ((b : ZMod p) / a)
  · obtain ⟨x, hx⟩ := scalar_square_ratio c hp hq hk odd ha hb h
    exact ⟨_, (FixedCoefficient.unit c).scale x, hx⟩
  have hd : (δ : ZMod p) ≠ 0 := fun e => ns (by rw [e]; exact ⟨0, by simp⟩)
  have sq : IsSquare ((b : ZMod p) / ↑(a * δ)) := by
    apply square_of_mul_nonsquare ns
    rw [Int.cast_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hd]
    exact h
  have prod : ((a * δ : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero ha hd
  obtain ⟨x, hx⟩ := scalar_square_ratio c hp hq hk odd prod hb sq
  refine ⟨_, ((FixedCoefficient.unit c).scale x).mul K, ?_⟩
  rw [constant_table_mul, mul_pow, root]
  rw [Int.cast_mul] at hx
  change (a : Carrier c) * (tableScalar c x ^ 2 * δ) = _
  linear_combination hx

#print axioms scalar_square_ratio
#print axioms square_ratio_extension

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
