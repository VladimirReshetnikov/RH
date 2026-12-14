import IPRADerivations.Algebra.DividedPowers.TableThetaInitial

/-! # First logarithmic derivative of the theta polynomial

The second-order polynomial test determines a first-order identity
for the evaluated denominator after multiplication by the speed.
The linear correction retains its sign in the solved equation. -/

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

open SeriesExpr (atom)

theorem theta_denominator_log (r k v V W D dD : PTm n)
    (iD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (idD : Γ ⊢[PRAAx] entry dD zero ≐ coeffZero c.q c.F)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (iW : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F)
    (sD : slope c D = ofTable c dD)
    (hlog : ofTable c D * slope c dD - (ofTable c dD) ^ 2 =
      -(ofTable c D) ^ 2 * (slope c (thetaQuotientSpeed c r k v V) - slope c W)) :
    ofTable c dD = (ofTable c k * ofTable c v - ofTable c r * ofTable c V + ofTable c W) * ofTable c D := by
  let e := atom (thetaQuotientSpeed c r k v V) - atom W
  let Q := tableEval c.q c.F c.R c.S (succ c.N) e
  have iQ := table_eval_initial c.q c.F c.R c.S (succ c.N) e (table_modulus_pos c) c.hF
    (Common.one_le_succ _) ⟨theta_quotient_initial c r k v V iv iV, iW⟩
  have sQ : slope c Q = slope c (thetaQuotientSpeed c r k v V) - slope c W :=
    (slope_eval c _ e (le_refl _)).trans (sub_eq_add_neg _ _).symm
  have val : ofTable c Q = ofTable c (thetaQuotientSpeed c r k v V) - ofTable c W :=
    (of_table_eval c _ e (le_succ_self _)).trans (sub_eq_add_neg _ _).symm
  have rel := table_log_derivative_zero c D dD Q _ _ iD idD iQ sD rfl sQ hlog
  rw [val, theta_quotient_value] at rel
  linear_combination rel

theorem curve_theta_log (a b α k m P e : PTm n)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : curveThetaTest c a b α k m P (constantTable c e)) :
    let M := succ c.N
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX M H
    let y := sequence readY M H
    let v := sequence readV M H
    let V := jetRescale c.q c.F c.R c.S M α v
    let W := jetMonomial c.q c.F M one e
    let D := evalTable c.q c.F c.R c.S (succ (succ m)) M x P
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let B := evalTable c.q c.F c.R c.S (succ m) M x dP
    let u := velocity c.q c.F c.R c.S M (jetConst c.q c.F M a) x y
    ofTable c B * ofTable c u =
      (tableScalar c k * ofTable c v - constantTable c α * ofTable c V + ofTable c W) * ofTable c D := by
  intro M H x y v V W D dP B u
  let A := jetConst c.q c.F M
  let t := sequence readT M H
  let res := jetRescale c.q c.F c.R c.S M α
  let dD := curveDerivative c.q c.F c.R c.S m M (A a) x y P
  have init := curve_point_initial c a b
  have move := curve_motion c a b
  have dst : thetaMotion c (A b) (res x) V (res t) (ofTable c (A α)) := by
    unfold A
    rw [of_table_const_long c _ α (le_succ_self _)]
    exact curve_theta_rescaled c α a b
  have test' : curveThetaTest c a b α k m P (slope c W) := by
    rw [show slope c W = constantTable c e from slope_linear c e]
    exact test
  have rel := theta_denominator_log c (A α) (thetaExponent c k) v V W D dD
    (eval_table_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR init.1 hP)
    (curve_derivative_initial _ _ _ _ _ _ _ _ _ _ (Common.one_le_succ _) init.1 init.2)
    (curve_theta_initial c a b).1 (curve_theta_rescaled_initial c α a b).1
    (linear_initial _ _ _ _ (Common.one_le_succ _)) (slope_curve_polynomial c m _ _ _ P move)
    (theta_polynomial_log c m P (slope c W) (curve_constant_slope c a)
      (curve_constant_slope c α) (slope_theta_exponent c k) (curve_point c a b) move
      (curve_theta_motion c a b) dst test')
  have αval : ofTable c (A α) = constantTable c α := of_table_const_long c _ α (le_succ_self _)
  have kval : ofTable c (thetaExponent c k) = tableScalar c k := of_table_const_long c _ _ (le_succ_self _)
  rw [αval, kval] at rel
  exact (of_table_curve_derivative c m (A a) x y P).symm.trans rel

#print axioms theta_denominator_log
#print axioms curve_theta_log

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
