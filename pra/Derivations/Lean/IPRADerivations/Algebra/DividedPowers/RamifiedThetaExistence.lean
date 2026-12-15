import IPRADerivations.Algebra.DividedPowers.RamifiedDenominatorRows
import IPRADerivations.Algebra.DividedPowers.OddMapFrobenius
import IPRADerivations.Algebra.DividedPowers.OddMapTests
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # A ramified theta test from an integral odd coordinate

Prime reduction supplies the normalized denominator. Use the same
initial coefficient map for its factorization and for the three
polynomials certifying the curve motion. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem exists_ramified_theta {L K : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    [CommRing K] {p r : ℕ} [CharP K p] {v y : L} {V P : Polynomial L}
    (π : L →+* K) (kernel : ∀ x, π x = 0 → y ∣ x)
    (first : OddCoordinate v y V P r) (prime : p.Prime) (degree : 2*r+1 = p)
    (twoUnit : IsUnit (2 : L)) (nz : y ≠ 0) (ramified : π y = 0)
    (c : TableContext Γ) (hd : Γ ⊢[PRAAx] le one c.N)
    (a z ρ : PTm n) (φ : L →+* Carrier c)
    (base : φ v = constantTable c a) (speed : φ y = constantTable c z)
    (factor : constantTable c ρ ∣ φ y) :
    ∃ A m T Q : PTm n,
      let N := succ (succ (succ m))
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S) ∧
      (Γ ⊢[PRAAx] T ≐ jetAdd c.q c.F N (jetUnit c.q c.F c.R c.S N)
        (jetAct c.q c.F c.R c.S N ρ Q)) ∧
      curveThetaTest c a (coeffZero c.q c.F) z (num p) m T
        (-(4 * constantTable c (coeffMul c.q c.F c.R c.S ρ A))) := by
  have den := (first.prime_reduction π prime degree twoUnit nz ramified).2.1
  obtain ⟨t, A, T, Q, ht, tail, rp, shift⟩ :=
    ramified_denominator_rows π kernel twoUnit nz first.p0 den c hd ρ φ factor
  obtain ⟨W, _, ids⟩ := first.integral_certificate twoUnit nz
  obtain ⟨m, U, B, C, hu, hb, ru, rb, rc⟩ := initial_action_rows c hd φ V P W first.v0 first.p0
  let ψ := (initialHom c hd).comp φ
  have atConstant (x : L) (w : PTm n) (h : φ x = constantTable c w) :
      ψ x = constantTable c w := by
    rw [RingHom.comp_apply, h]
    exact row_constant c hd w
  have id := ids.map ψ
  rw [atConstant _ _ base, atConstant _ _ speed] at id
  rw [Polynomial.map_pow] at rb
  rw [Polynomial.map_mul] at rc
  have exponent : tableScalar c (num p) = 2 * (r : Carrier c) + 1 := by
    rw [table_scalar_num, ← degree]
    push_cast
    rfl
  exact ⟨A, num t, T, Q, ht, tail, (odd_identity_tests (num p) _ id ru rb rc rp hu hb exponent shift).2⟩

#print axioms exists_ramified_theta

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
