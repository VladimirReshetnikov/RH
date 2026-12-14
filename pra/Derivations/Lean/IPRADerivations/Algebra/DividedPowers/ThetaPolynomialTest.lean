import IPRADerivations.Algebra.DividedPowers.ThetaQuotientCorrection
import IPRADerivations.Algebra.DividedPowers.TableSecondDerivative

/-! # Testing a theta polynomial at the original coordinate

Let D = P(x) and X be the rescaled x-coordinate. In a rational map
with denominator P², the last factor D²X in the test is the numerator.
An additive constant e allows the theta history to omit a quadratic
term whose coefficient need not belong to the ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap

variable [ModularCoefficients] (c : TableContext Γ)

def thetaPolynomialTest (a x X r k b m P : PTm n) (e : Carrier c) : Prop :=
  let t := ofTable c
  let E j := evalTable c.q c.F c.R c.S j (succ c.N) x
  let dP := polyDerivative c.q c.F (succ (succ m)) P
  let ddP := polyDerivative c.q c.F (succ m) dP
  let D := t (E (succ (succ m)) P)
  let Dx := t (E (succ m) dP)
  let Dxx := t (E m ddP)
  H (t a) (t x) * (Dxx * D - Dx ^ 2) + K (t a) (t x) * Dx * D =
    (t k * t x + (t k - t r ^ 2) * t b + e) * D ^ 2 - t r ^ 2 * (D ^ 2 * t X)

theorem theta_polynomial_log {a b x y X v V f F r k : PTm n} (m P : PTm n) (e : Carrier c)
    (ha : slope c a = 0) (hr : slope c r = 0) (hk : slope c k = 0)
    (point : onCurve c a x y) (move : motion c a x y 1)
    (h : thetaMotion c b x v f 1) (h' : thetaMotion c b X V F (ofTable c r))
    (test : thetaPolynomialTest c a x X r k b m P e) :
    let t := ofTable c
    let D := evalTable c.q c.F c.R c.S (succ (succ m)) (succ c.N) x P
    let dD := curveDerivative c.q c.F c.R c.S m (succ c.N) a x y P
    t D * slope c dD - t dD ^ 2 = -(t D) ^ 2 * (slope c (thetaQuotientSpeed c r k v V) - e) := by
  unfold thetaPolynomialTest at test
  dsimp only at test ⊢
  rw [curve_derivative_square c m a x y P point, slope_curve_derivative c m a x y P ha point move,
    theta_quotient_slope c hr hk h h']
  linear_combination test

#print axioms theta_polynomial_log

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
