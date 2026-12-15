import IPRADerivations.Algebra.DividedPowers.OddMapEvaluation
import IPRADerivations.Algebra.DividedPowers.PolynomialRows
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Curve and theta tests from the rows of an odd map

The four input tables represent V, P², PD and P through fixed
degree bounds. Both certificates are checked at the variable length
of the table context. Only the linear coefficient of P is needed
to match the shift. -/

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

theorem odd_identity_certificate
    (map : OddIdentities (constantTable c a) (constantTable c z) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) :
    curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C := by
  let hist := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
  let x := sequence readX (succ c.N) hist
  unfold curvePolynomialCertificate
  dsimp only
  rw [of_table_const_long c _ a (le_succ_self _), ra.derivative.eval x, rb.derivative.eval x,
    rc.derivative.eval x, show succ (num m : PTm n) = num (m+1) from rfl,
    ra.eval x, rb.eval x, rc.eval x]
  exact map.eval_motion (ofTable c x)

theorem odd_identity_tests (k : PTm n) (e : Carrier c)
    (map : OddIdentities (constantTable c a) (constantTable c z) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) (rp : PolynomialRows c T (t+2) P)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (exponent : tableScalar c k = 2 * (d : Carrier c) + 1)
    (shift : e = 2 * P.coeff 1) :
    curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C ∧
    curveThetaTest c a (coeffZero c.q c.F) z k (num t) T e := by
  have cert := odd_identity_certificate map ra rb rc
  refine ⟨cert, curve_theta_of_map c _ _ _ _ _ A B C _ T e hA hB cert ?_⟩
  let hist := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
  let x := sequence readX (succ c.N) hist
  have exp : ofTable c (thetaExponent c k) = 2 * (d : Carrier c) + 1 :=
    (of_table_const_long c _ _ (le_succ_self _)).trans exponent
  have zeroRow : ofTable c (jetConst c.q c.F c.N (coeffZero c.q c.F)) = 0 :=
    constant_table_zero c
  dsimp only
  rw [exp, zeroRow, shift, show succ (num m : PTm n) = num (m+1) from rfl, ra.eval x, rb.eval x,
    show succ (num t : PTm n) = num (t+1) from rfl,
    show succ (num (t+1) : PTm n) = num (t+2) from rfl, rp.eval x]
  have first := rp.derivative.eval x
  have second := rp.derivative.derivative.eval x
  rw [show succ (num (t+1) : PTm n) = num (t+2) from rfl] at first second
  rw [show succ (num t : PTm n) = num (t+1) from rfl] at second
  rw [first, second]
  exact map.eval_theta (ofTable c x)

theorem odd_map_certificate
    (map : OddMap (constantTable c a) (constantTable c z) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) :
    curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C :=
  odd_identity_certificate map.identities ra rb rc

theorem odd_map_tests (k : PTm n) (e : Carrier c)
    (map : OddMap (constantTable c a) (constantTable c z) V P D d)
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D)) (rp : PolynomialRows c T (t+2) P)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (exponent : tableScalar c k = 2 * (d : Carrier c) + 1)
    (shift : e = 2 * P.coeff 1) :
    curvePolynomialCertificate c a (coeffZero c.q c.F) z (num m) A B C ∧
    curveThetaTest c a (coeffZero c.q c.F) z k (num t) T e :=
  odd_identity_tests k e map.identities ra rb rc rp hA hB exponent shift

#print axioms odd_map_tests
#print axioms odd_identity_certificate
#print axioms odd_identity_tests

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
