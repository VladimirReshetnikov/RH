import IPRADerivations.Algebra.DividedPowers.TableHensel
import IPRADerivations.Algebra.DividedPowers.TableSquareRoot
import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveQuarter
import IPRADerivations.Foundations.NumeralArithmetic

/-! # Reversing a square by a scalar imaginary unit

At p congruent to 1 modulo 4, a primitive Teichmüller lift
gives an explicit scalar square root of −1. Negating any represented square therefore
requires no change in the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_remainder)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {k : PTm n}

theorem scalar_quarter {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one)
    (hq : c.q = pw p k) (hk : Γ ⊢[PRAAx] le one k) :
    tableScalar c (primitiveQuarter p k) ^ 2 = -1 := by
  let x := primitiveQuarter p k
  have data := primitive_quarter p k hp mod4 hk
  have fourth : tableScalar c (x*x*(x*x)) = tableScalar c one := by
    apply table_scalar_residue
    rw [hq]
    exact data.andE₁
  have scalarOne : tableScalar c one = 1 := by
    exact (table_scalar_num c 1).trans (Nat.cast_one)
  rw [table_scalar_mul,table_scalar_mul,scalarOne] at fourth
  have unit : IsUnit (tableScalar c (x*x + pred c.q)) := by
    have inv := prime_power_inverse p k _ hp hk data.andE₂
    rw [← hq] at inv
    exact isUnit_iff_exists_inv.mpr ⟨_, table_scalar_inverse c _ _ inv⟩
  rw [table_scalar_add,table_scalar_mul,table_scalar_neg_one] at unit
  apply unit.mul_right_cancel
  change (tableScalar c x ^ 2) * _ = _
  linear_combination fourth

theorem negative_square_code_at {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one)
    (hq : c.q = pw p k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (z δ : PTm n) (hz : constantTable c z ^ 2 = tableScalar c δ) :
    ∃ α : PTm n, FixedCoefficient c α ∧
      (Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
        coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) := by
  let x := primitiveQuarter p k
  have hx := scalar_quarter c hp mod4 hq hk
  let α := coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (coeffScale c.q c.F x z)
  have fixed : FixedCoefficient c α := (FixedCoefficient.unit c).mul _
  refine ⟨α, fixed, coeff_scalar_square_of_table c α δ hn fixed ?_⟩
  unfold α x
  rw [constant_table_mul, constant_table_one, _root_.one_mul, constant_table_scale, mul_pow, hx, hz,
    neg_one_mul]

variable {p : ℕ}

omit [Coefficients] [ModularCoefficients] in
private theorem mod_four (h : p % 4 = 1) : Γ ⊢[PRAAx] rem (num p) (num 4) ≐ one := by
  have a := num_remainder (Γ := Γ) p 4 (by decide)
  rw [h] at a
  exact a

theorem scalar_imaginary_unit (hp : p.Prime) (mod4 : p % 4 = 1)
    (hq : c.q = pw (num p) k) (hk : Γ ⊢[PRAAx] le one k) :
    ∃ x : PTm n, tableScalar c x ^ 2 = -1 := by
  exact ⟨_,scalar_quarter c (num_prime hp) (mod_four mod4) hq hk⟩

theorem negative_square_code (hp : p.Prime) (mod4 : p % 4 = 1)
    (hq : c.q = pw (num p) k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (z δ : PTm n) (hz : constantTable c z ^ 2 = tableScalar c δ) :
    ∃ α : PTm n, FixedCoefficient c α ∧
      (Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
        coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) := by
  exact negative_square_code_at c (num_prime hp) (mod_four mod4) hq hk hn z δ hz

#print axioms scalar_quarter
#print axioms negative_square_code_at
#print axioms scalar_imaginary_unit
#print axioms negative_square_code

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
