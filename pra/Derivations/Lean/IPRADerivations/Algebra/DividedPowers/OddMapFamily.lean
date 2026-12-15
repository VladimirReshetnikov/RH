import IPRADerivations.Algebra.DividedPowers.OddMapCalibration
import IPRADerivations.Algebra.DividedPowers.OddMapCommuting

/-! # Curve and theta tests calibrated by one other denominator

Only row one of the calibrating denominator is used. Its inverse
degree multiplier j gives the same coefficient for every map that
commutes with the calibrating coordinate. -/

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
  {c : TableContext Γ} {a z A B C T : PTm n} {m t d : ℕ} {V P D : Polynomial (Carrier c)}

theorem odd_map_family_tests {U Q E : Polynomial (Carrier c)} {y : Carrier c} {e r : ℕ}
    (k δ j S : PTm n)
    (anchor : OddMap (constantTable c a) y U Q E e)
    (degree : tableScalar c δ = 2 * (e : Carrier c) + 1)
    (square : y^2 = -tableScalar c δ)
    (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (rows : PolynomialRows c S (r+2) Q)
    (comm : CommuteCoordinates V P U Q d e)
    (map : OddMap (constantTable c a) (constantTable c z) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) (rp : PolynomialRows c T (t+2) P)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (exponent : tableScalar c k = 2 * (d : Carrier c) + 1) :
    let β := coeffScale c.q c.F j (entry S one)
    curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C ∧
    curveThetaTest c a (coeffZero c.q c.F) z k (num t) T
      ((tableScalar c k - constantTable c z ^ 2) * constantTable c β) := by
  intro β
  refine odd_map_tests k _ map ra rb rc rp hA hB exponent ?_
  rw [exponent]
  exact (map.toOddMapData.commuting_shift anchor comm degree.symm square
    (slope_calibration δ j inv rows)).symm

#print axioms odd_map_family_tests

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
