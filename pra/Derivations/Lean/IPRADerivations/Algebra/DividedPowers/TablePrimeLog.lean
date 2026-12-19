import IPRADerivations.Algebra.DividedPowers.TablePrimeRow

/-! # Comparing the prime row of a logarithmic derivative

Write D′ = B u = S D. Both B and S carry a factor ρ dividing p.
The row p of a product starting in positive order has a single
endpoint modulo p. Keeping the factor ρ gives control modulo pρ,
which permits a subsequent cancellation of p. -/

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

theorem row_prime_scaled_product (p ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one c.N) (hi : Γ ⊢[PRAAx] lt p c.N)
    (X Y : Carrier c) (hx : row c zero hn X = 0) :
    ∃ Z : Carrier c, row c p hi (constantTable c ρ * X * Y) =
      tableScalar c p * constantTable c ρ * Z +
      (constantTable c ρ * row c p hi X) * row c zero hn Y := by
  obtain ⟨Z,hZ⟩ := row_prime_mul c p hp hn hi X Y hx
  refine ⟨Z, ?_⟩
  rw [_root_.mul_assoc, row_act, hZ]
  ring

theorem row_prime_log (p ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one c.N) (hi : Γ ⊢[PRAAx] lt p c.N)
    (D B u S A V : Carrier c)
    (hD : row c zero hn D = 1) (hu : row c zero hn u = 0)
    (factor : ∃ L : Carrier c, tableScalar c p = constantTable c ρ * L)
    (hB : ∃ W : Carrier c, B = constantTable c ρ * W)
    (hS : ∃ Q : Carrier c, S = constantTable c ρ * Q ∧ row c zero hn Q = 0)
    (cal : ∃ Z : Carrier c, constantTable c ρ * row c p hi u =
      -(2 * tableScalar c p) + tableScalar c p * constantTable c ρ * Z)
    (read : ∃ Z : Carrier c, row c p hi S =
      tableScalar c p * V + tableScalar c p * constantTable c ρ * Z)
    (init : 2 * row c zero hn B = -(4 * constantTable c ρ * A))
    (eq : B * u = S * D) :
    ∃ Z : Carrier c, tableScalar c p * V =
      tableScalar c p * (4 * A) + tableScalar c p * constantTable c ρ * Z := by
  obtain ⟨L,hL⟩ := factor
  obtain ⟨W,rfl⟩ := hB
  obtain ⟨Q,rfl,hQ⟩ := hS
  obtain ⟨Z,hZ⟩ := cal
  obtain ⟨T,hT⟩ := read
  obtain ⟨E,hE⟩ := row_prime_scaled_product c p ρ hp hn hi u W hu
  obtain ⟨F,hF⟩ := row_prime_scaled_product c p ρ hp hn hi Q D hQ
  rw [row_act c zero hn ρ W] at init
  rw [row_act c p hi ρ Q] at hT
  rw [hZ] at hE
  rw [hD, hT] at hF
  have same := congrArg (row c p hi) ((_root_.mul_right_comm _ u W).trans eq)
  rw [hE,hF] at same
  refine ⟨E + Z * row c zero hn W - F - T, ?_⟩
  linear_combination -same - L * init - (2 * row c zero hn W + 4 * A) * hL

#print axioms row_prime_scaled_product
#print axioms row_prime_log

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
