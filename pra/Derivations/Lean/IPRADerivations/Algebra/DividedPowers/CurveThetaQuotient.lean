import IPRADerivations.Algebra.DividedPowers.ThetaPolynomialTest
import IPRADerivations.Algebra.DividedPowers.ThetaPower
import IPRADerivations.Algebra.DividedPowers.TableEvaluationInitial
import IPRADerivations.Algebra.DividedPowers.CurveRationalMap

/-! # Theta quotient on a computed history

The correction factor Z has negative logarithmic derivative W.
The polynomial test needs only the derivative of W. All three
factors of the result retain the last row of the history. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

def curveThetaTest (a b z k m P : PTm n) (e : Carrier c) : Prop :=
  let M := succ c.N
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let X := sequence readX M H
  let D := jetRescale c.q c.F c.R c.S M z
  let A := jetConst c.q c.F M
  thetaPolynomialTest c (A a) X (D X) (A z) (thetaExponent c k) (A b) m P e

theorem curve_theta_corrected (a b z k m P W Z : PTm n)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (hW : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F)
    (hZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S)
    (sZ : slope c Z = -(ofTable c W) * ofTable c Z)
    (test : curveThetaTest c a b z k m P (slope c W)) :
    let M := succ c.N
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let X := sequence readX M H
    let T := sequence readT M H
    let D := jetRescale c.q c.F c.R c.S M z
    let j := ofTable (atLength c M)
    j (D T) = j (tablePower c.q c.F c.R c.S M T k) * j Z *
      j (evalTable c.q c.F c.R c.S (succ (succ m)) M X P) := by
  intro M H X T D j
  let Y := sequence readY M H
  let V := sequence readV M H
  let A := jetConst c.q c.F M
  let U := evalTable c.q c.F c.R c.S (succ (succ m)) M X P
  let dU := curveDerivative c.q c.F c.R c.S m M (A a) X Y P
  have init := curve_point_initial c a b
  have start := curve_theta_initial c a b
  have target := curve_theta_rescaled_initial c z a b
  have hm := curve_theta_motion c a b
  have src := curve_motion c a b
  have dst : thetaMotion c (A b) (D X) (D V) (D T) (ofTable c (A z)) := by
    unfold A
    rw [of_table_const_long c _ z (le_succ_self _)]
    exact curve_theta_rescaled c z a b
  have sf : slope c T = -(ofTable c V) * ofTable c T := by
    simpa only [_root_.one_mul] using hm.2
  exact theta_quotient_corrected c (A z) (thetaExponent c k) V (D V) W (D T)
    (tablePower c.q c.F c.R c.S M T k) Z U dU
    (eval_table_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR init.1 hP)
    target.2 (theta_power_initial c T k start.2) hZ
    (curve_derivative_initial _ _ _ _ _ _ _ _ _ _ (Common.one_le_succ _) init.1 init.2)
    start.1 target.1 hW (slope_curve_polynomial c m _ _ _ P src)
    dst.2 (slope_theta_power c T V k sf) sZ
    (theta_polynomial_log c m P (slope c W) (curve_constant_slope c a)
      (curve_constant_slope c z) (slope_theta_exponent c k) (curve_point c a b) src hm dst test)

#print axioms curve_theta_corrected

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
