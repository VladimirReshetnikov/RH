import IPRADerivations.Algebra.DividedPowers.TangentRealization
import IPRADerivations.Algebra.DividedPowers.OddActionExistence
import IPRADerivations.Algebra.FiniteSeries.IdentityRetraction

/-! # Motion and theta tests within one table algebra

When the tangent speed already belongs to the coefficient ring,
use the identity map. Normalize the denominator slope by multiplying
by the monic unit so that its code also works in the balance equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing OrdinaryRing RationalMap

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem internal_tangent_tests {r : ℕ} (p k D R S d a α j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num (2*r+1)) (pw p k) ≐ one)
    (square : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q D R S α α ≐ coeffScale q D (pred q) (coeffScalar q D R S (num (2*r+1)))) :
    let q := pw p k
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let δ := (num (2*r+1) : PTm n)
    let Y := translatedCoordinate p k D R S d a
    ∀ {V P : Polynomial (Carrier c)},
      TangentCoordinate (constantTable c a) (-((2*r+1 : ℕ) : Carrier c)) V P r →
      ∃ β g t T : PTm n, FixedCoefficient c β ∧
        tableScalar c δ * constantTable c β =
          initialMap c c _ _ (coeff_hom_identity q D R S zero) hd (P.coeff 1) ∧
        (Γ ⊢[PRAAx] jetRescale q D R S (succ d) α Y ≐ evalJet q D R S d (succ d) Y g) ∧
        (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q D R S) ∧
        curveThetaTest c a (coeffZero q D) α δ t T (constantTable c (quadraticShift q D δ β)) := by
  intro q c δ Y V P tangent
  obtain ⟨b, U, Q, W, ids, hv, hp0, slope, value⟩ :=
    tangent_realization (c := c) (b := c) tangent (coeff_hom_identity q D R S zero) hd a α j
      (ModularArithmetic.odd_power p k odd) inv square (RingHom.id _) rfl
  let β := coeffMul q D R S (coeffUnit q D R S) (coeffScale q D j b)
  have fixed : FixedCoefficient c β := (FixedCoefficient.unit c).mul _
  have weight : tableScalar c δ * constantTable c β = Q.coeff 1 := by
    change tableScalar c δ * constantTable c
      (coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (coeffScale c.q c.F j b)) = _
    rw [constant_table_mul, constant_table_one, _root_.one_mul, constant_table_scale,
      ← _root_.mul_assoc (tableScalar c δ), table_scalar_inverse c δ j inv, _root_.one_mul, slope]
    rfl
  have shift : constantTable c (quadraticShift q D δ β) = 2 * Q.coeff 1 := by
    change constantTable c (quadraticShift c.q c.F δ β) = _
    unfold quadraticShift
    rw [constant_table_two, constant_table_scale, weight]
  have degree : tableScalar c δ = 2 * (r : Carrier c) + 1 := by
    rw [table_scalar_num]
    push_cast
    rfl
  obtain ⟨g, t, T, motion, unit, theta⟩ := exists_translated_odd_tests ids hv hp0 p k D R S d a α δ
    (quadraticShift q D δ β) hp hq hD hR hd odd (RingHom.id _) rfl rfl degree shift
  exact ⟨β, g, t, T, fixed, weight.trans value, motion, unit, theta⟩

#print axioms internal_tangent_tests

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
