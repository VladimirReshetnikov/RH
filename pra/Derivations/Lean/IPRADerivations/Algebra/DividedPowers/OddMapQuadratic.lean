import IPRADerivations.Algebra.DividedPowers.OddMapTests
import IPRADerivations.Algebra.DividedPowers.QuadraticWeight
import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot

/-! # Odd map tests for a quadratic speed

At an odd modulus, a square root of −δ is a unit whenever δ has a
scalar inverse. For the shift 2δβ the only coefficient comparison
needed is P′(0) = δβ. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalMap Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_speed_unit (c : TableContext Γ) (δ j α : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (square : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) :
    IsUnit (constantTable c α) := by
  have sq : constantTable c α * constantTable c α = -tableScalar c δ :=
    (constant_table_mul c α α).symm.trans ((constant_table_congr c square).trans
      (of_table_const_neg c _))
  refine isUnit_iff_exists_inv.mpr ⟨-(constantTable c α * tableScalar c j), ?_⟩
  rw [_root_.mul_neg, ← _root_.mul_assoc, sq, _root_.neg_mul, _root_.neg_neg]
  exact table_scalar_inverse c δ j inv

theorem odd_map_quadratic_tests {c : TableContext Γ} {a α A B C T : PTm n}
    {m t d : ℕ} {V P D : Polynomial (Carrier c)} (δ j β : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * δ) c.q ≐ one)
    (square : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ))
    (map : OddMapData (constantTable c a) (constantTable c α) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) (rp : PolynomialRows c T (t+2) P)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (exponent : tableScalar c δ = 2 * (d : Carrier c) + 1)
    (linear : P.coeff 1 = tableScalar c δ * constantTable c β) :
    curvePolynomialCertificate c a (coeffZero c.q c.F) α (num m) A B C ∧
    curveThetaTest c a (coeffZero c.q c.F) α δ (num t) T
      (constantTable c (quadraticShift c.q c.F δ β)) := by
  have twoUnit : IsUnit (2 : Carrier c) :=
    isUnit_iff_exists_inv.mpr ⟨_, (table_double_half c odd _).trans (constant_table_one c)⟩
  have speed := quadratic_speed_unit c δ j α inv square
  refine odd_map_tests δ _ ⟨map, twoUnit, speed⟩ ra rb rc rp hA hB exponent ?_
  unfold quadraticShift
  rw [constant_table_two, constant_table_scale, linear]

#print axioms quadratic_speed_unit
#print axioms odd_map_quadratic_tests

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
