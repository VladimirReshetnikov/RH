import IPRADerivations.Algebra.DividedPowers.MarkedGaussian

/-! # Comparing theta functions computed at two marked points

Both histories have the same precision. Their shifts and the two
Gaussian corrections enter only through one additive balance. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem curve_marked_theta (a b A B t r m e E : PTm n)
    (change : Marked.Change (constantTable c a) (constantTable c A)
      (constantTable c t) (constantTable c r))
    (balance : constantTable c m^2 * (constantTable c b - constantTable c r^2 * constantTable c B) +
      constantTable c e - constantTable c E = constantTable c m^2 * constantTable c t) :
    let M := succ c.N
    let j := ofTable (atLength c M)
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let J := curveHistory c.q c.F c.R c.S A B c.N
    let z := coeffMul c.q c.F c.R c.S m r
    let D i q := j (jetRescale c.q c.F c.R c.S M i q)
    let G i := j (gaussian c.q c.F c.R c.S M i)
    (D z (sequence readT M J) * G E)^2 =
      (D m (sequence readT M H) * G e)^2 *
        (1 + constantTable (atLength c M) t * D m (sequence readX M H)) := by
  let z := coeffMul c.q c.F c.R c.S m r
  have short (x : PTm n) : ofTable c (jetConst c.q c.F (succ c.N) x) = constantTable c x :=
    of_table_const_long c _ _ (le_succ_self _)
  exact marked_theta_points c t r m e E
    (thetaPointAt c a b m _ rfl)
    (thetaPointAt c A B z _ (constant_table_mul c m r))
    (curve_constant_slope c a) (curve_constant_slope c A)
    (by rwa [short,short]) (by rwa [short,short])

#print axioms curve_marked_theta

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
