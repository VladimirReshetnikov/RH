import IPRADerivations.Algebra.DividedPowers.TableThetaInitial
import IPRADerivations.Algebra.DividedPowers.QuadraticWeight
import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot

/-! # Calibrating the theta correction from the first denominator row

At a zero initial point the polynomial test forces e = 2P′(0).
When the linear coefficient comes from the base and the exponent
is invertible, the quadratic parameter can be computed downstairs.
The length of the polynomial is an arithmetic term. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
    (c : TableContext Γ)

theorem curve_theta_first_row (a z k m P e : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : curveThetaTest c a (coeffZero c.q c.F) z k m P (constantTable c e)) :
    constantTable c e = 2 * constantTable c (entry P one) := by
  let b := coeffZero c.q c.F
  let M := succ c.N
  let x := sequence readX M (curveHistory c.q c.F c.R c.S a b c.N)
  let X := jetRescale c.q c.F c.R c.S M z x
  let K := jetConst c.q c.F M
  have hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F := (curve_point_initial c a b).1
  have hX : row c zero hn (ofTable c X) = 0 :=
    row_initial_zero c hn (jet_rescale_initial_zero _ _ _ _ _ _ _ hx)
  have hb : row c zero hn (ofTable c (K b)) = 0 := by
    rw [show ofTable c (K b) = constantTable c b from of_table_const_long c _ _ (le_succ_self _),
      row_constant, constant_table_zero]
  refine (theta_polynomial_initial c (K a) x X (K z) (thetaExponent c k) (K b) m P e
    hn hx hX hb hP test).symm.trans ?_
  let dP := polyDerivative c.q c.F (succ (succ m)) P
  have hd : Γ ⊢[PRAAx] entry dP zero ≐ coeffScale c.q c.F one (entry P one) :=
    poly_derivative_at _ _ _ _ _ (Common.one_le_succ _)
  rw [row_table c zero hn, constant_table_congr c (eval_table_at_zero _ _ c.R c.S (succ m) c.N x dP
    (table_modulus_pos c) hx), constant_table_mul, constant_table_one, _root_.mul_one,
    constant_table_congr c hd]
  exact congrArg (2 * ·) (of_table_const_scale_one c _)

theorem curve_theta_calibrated (f : PTm 2) (x D a z k j m P B e : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (inv : Γ ⊢[PRAAx] rem (j * k) c.q ≐ one)
    (scale : Γ ⊢[PRAAx] homNatScale f c.q D c.q c.F x)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (linear : constantTable c (entry P one) = constantTable c (inst2 f B x))
    (test : curveThetaTest c a (coeffZero c.q c.F) z k m P (constantTable c e)) :
    let β := coeffScale c.q D j B
    curveThetaTest c a (coeffZero c.q c.F) z k m P
      (constantTable c (quadraticShift c.q c.F k (inst2 f β x))) := by
  intro β
  have map := coeff_map_scale f c.q D c.q c.F x j j B (hom_nat_scale_at f c.q D c.q c.F x j scale)
  have eq : constantTable c (quadraticShift c.q c.F k (inst2 f β x)) = constantTable c e := by
    unfold quadraticShift β
    rw [constant_table_two, constant_table_scale, constant_table_congr c map,
      constant_table_scale, ← _root_.mul_assoc (tableScalar c k), table_scalar_inverse c k j inv,
      _root_.one_mul, curve_theta_first_row c a z k m P e hn hP test, linear]
  rw [eq]
  exact test

#print axioms curve_theta_first_row
#print axioms curve_theta_calibrated

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
