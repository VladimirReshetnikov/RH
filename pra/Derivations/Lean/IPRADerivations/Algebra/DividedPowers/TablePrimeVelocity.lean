import IPRADerivations.Algebra.DividedPowers.TablePrimeRow
import IPRADerivations.Algebra.DividedPowers.RationalVelocity

/-! # Prime row of the horizontal coordinate and its velocity

At a point with zero constant coordinates, the cubic expresses
the horizontal coordinate as a sum of products of positive order.
Its prime row is therefore divisible by p. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem row_initial_zero {X : PTm n} (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F) :
    row c zero hn (ofTable c X) = 0 :=
  (constant_table_congr c hx).trans (constant_table_zero c)

theorem row_initial_unit {X : PTm n} (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffUnit c.q c.F c.R c.S) :
    row c zero hn (ofTable c X) = 1 :=
  (constant_table_congr c hx).trans (constant_table_one c)

theorem row_prime_cubic (p a x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one c.N) (hi : Γ ⊢[PRAAx] lt p c.N)
    (hx : row c zero hn (ofTable c x) = 0) (hy : row c zero hn (ofTable c y) = 0)
    (point : onCurve c a x y) :
    ∃ Z : Carrier c, row c p hi (ofTable c x) = tableScalar c p * Z := by
  let t := ofTable c
  have ah : row c zero hn (t a * t x) = 0 := by
    rw [row_zero_mul, hx]
    ring
  have sq : row c zero hn ((t x) ^ 2) = 0 := by
    rw [_root_.pow_two, row_zero_mul, hx]
    ring
  obtain ⟨A,ha⟩ := row_prime_mul c p hp hn hi (t y) (t y) hy
  obtain ⟨B,hb⟩ := row_prime_mul c p hp hn hi (t a * t x) (t y) ah
  obtain ⟨C,hc⟩ := row_prime_mul c p hp hn hi ((t x)^2) (t x) sq
  change t y ^ 2 + t a * t x * t y = t x + t x ^ 3 at point
  have eq := congrArg (row c p hi) point
  change row c zero hn (t y) = 0 at hy
  change row c zero hn (t x) = 0 at hx
  rw [row_add, row_add, _root_.pow_succ _ 2, _root_.pow_two (t y), ha, hb, hc, hy, hx] at eq
  refine ⟨A + B - C, ?_⟩
  change row c p hi (t x) = _
  linear_combination -eq

theorem row_prime_velocity (p a x y ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one c.N) (hi : Γ ⊢[PRAAx] lt p c.N)
    (hx : row c zero hn (ofTable c x) = 0) (hy : row c zero hn (ofTable c y) = 0)
    (point : onCurve c (jetConst c.q c.F (succ c.N) a) x y)
    (cal : ∃ Z : Carrier c, constantTable c ρ * row c p hi (ofTable c y) =
      -tableScalar c p + tableScalar c p * constantTable c ρ * Z) :
    let u := velocity c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a) x y
    ∃ Z : Carrier c, constantTable c ρ * row c p hi (ofTable c u) =
      -(2 * tableScalar c p) + tableScalar c p * constantTable c ρ * Z := by
  dsimp only
  obtain ⟨X,hX⟩ := row_prime_cubic c p _ x y hp hn hi hx hy point
  obtain ⟨Y,hY⟩ := cal
  refine ⟨2 * Y + constantTable c a * X, ?_⟩
  rw [of_table_velocity c _ _ _ _ (le_succ_self _), of_table_const_long c _ _ (le_succ_self _)]
  change constantTable c ρ * row c p hi (2 * ofTable c y + constantTable c a * ofTable c x) = _
  rw [_root_.two_mul, row_add, row_add, row_act, hX]
  linear_combination 2 * hY

#print axioms row_initial_zero
#print axioms row_initial_unit
#print axioms row_prime_cubic
#print axioms row_prime_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
