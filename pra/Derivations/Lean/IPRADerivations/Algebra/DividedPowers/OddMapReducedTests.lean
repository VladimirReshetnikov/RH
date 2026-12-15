import IPRADerivations.Algebra.DividedPowers.OddMapDescent
import IPRADerivations.Algebra.DividedPowers.OddMapTests

/-! # Two coded tests after reducing an integral model

Compute the velocity polynomial over the model. After reduction
there is no division by the speed and no unit test on the top
coefficient of the denominator. Read the shift from row one. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open RationalMap Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_map_reduced_tests {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {c : TableContext Γ} {a z A B T : PTm n} {m t d : ℕ} {V P : Polynomial R} {u y : R}
    (k : PTm n) (φ : R →+* Carrier c)
    (coordinate : OddCoordinate u y V P d) (twoUnit : IsUnit (2 : R)) (nz : y ≠ 0)
    (base : φ u = constantTable c a) (speed : φ y = constantTable c z)
    (ra : PolynomialRows c A (m+1) (V.map φ))
    (rb : PolynomialRows c B (m+1) ((P ^ 2).map φ))
    (rp : PolynomialRows c T (t+2) (P.map φ))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (exponent : tableScalar c k = 2 * (d : Carrier c) + 1) :
    ∃ D : Polynomial R, jacobian V P = Polynomial.C y * D ∧
      ∀ C : PTm n, PolynomialRows c C (m+1) ((P * D).map φ) →
        curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C ∧
        curveThetaTest c a (coeffZero c.q c.F) z k (num t) T (2 * rowValue c T 1) := by
  obtain ⟨D, jac, ids⟩ := coordinate.integral_certificate twoUnit nz
  refine ⟨D, jac, ?_⟩
  intro C rc
  have reduced := ids.map φ
  rw [base, speed] at reduced
  rw [Polynomial.map_pow] at rb
  rw [Polynomial.map_mul] at rc
  exact odd_identity_tests k _ reduced ra rb rc rp hA hB exponent
    (congrArg (2 * ·) (rp.row 1 (by omega)))

#print axioms odd_map_reduced_tests

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
