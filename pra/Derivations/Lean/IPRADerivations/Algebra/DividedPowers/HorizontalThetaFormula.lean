import IPRADerivations.Algebra.DividedPowers.HorizontalThetaTest

/-! # The horizontal theta equation as an arithmetic formula

For D = P(X) and the weighted coordinate W, test
D D″ + W D² = D′² + (k X + e) D² after reduction. The chain
rule supplies D′ through the final row, so D″ uses the same
input history as the polynomial test. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tableLogBalance (q F R S d D V W U : PTm n) :=
  let mul := tableMul q F R S d
  let add := jetAdd q F d
  let red := jetAct q F R S d (coeffUnit q F R S)
  let sq := mul D D
  red (add (mul D (tableDiff d V)) (mul W sq)) ≐ red (add (mul V V) (mul U sq))

omit [Coefficients] in
ipra_subst tableLogBalance [subst_tableMul,subst_jetAdd,subst_jetAct,subst_coeffUnit,subst_tableDiff]

def horizontalThetaFormula (q F R S d a B k m P e : PTm n) :=
  let N := succ d
  let H := curveHistory q F R S a (coeffZero q F) d
  let X := sequence readX N H
  let Y := sequence readY N H
  let W := horizontalSquare q F R S d a B
  let D := evalTable q F R S (succ (succ m)) N X P
  let V := curveDerivative q F R S m N (jetConst q F N a) X Y P
  let K := jetConst q F N (coeffScalar q F R S k)
  let U := jetAdd q F d (tableMul q F R S d K X) (jetConst q F d e)
  tableLogBalance q F R S d D V W U

omit [Coefficients] in
ipra_subst horizontalThetaFormula [subst_curveHistory,subst_coeffZero,subst_sequence,
  subst_horizontalSquare,subst_evalTable,subst_curveDerivative,subst_jetConst,subst_coeffScalar,
  subst_jetAdd,subst_tableMul,subst_tableLogBalance]

variable (c : TableContext Γ)

theorem table_log_balance (D V W U : PTm n) :
    (Γ ⊢[PRAAx] tableLogBalance c.q c.F c.R c.S c.N D V W U) ↔
      ofTable c D * slope c V + ofTable c W * (ofTable c D * ofTable c D) =
      ofTable c V * ofTable c V + ofTable c U * (ofTable c D * ofTable c D) := by
  let mul := tableMul c.q c.F c.R c.S c.N
  let add := jetAdd c.q c.F c.N
  let sq := mul D D
  exact (of_table_eq c (A := add (mul D (tableDiff c.N V)) (mul W sq))
    (B := add (mul V V) (mul U sq))).symm

variable [ModularCoefficients]

theorem horizontal_theta_formula_iff (a B k m P e : PTm n) :
    (Γ ⊢[PRAAx] horizontalThetaFormula c.q c.F c.R c.S c.N a B k m P e) ↔
      horizontalThetaTest c a B k m P e := by
  let b := coeffZero c.q c.F
  let N := succ c.N
  let K := jetConst c.q c.F N
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let X := sequence readX N H
  let Y := sequence readY N H
  let V := curveDerivative c.q c.F c.R c.S m N (K a) X Y P
  have point := curve_point c a b
  have init (u : PTm n) : ofTable c (K u) = constantTable c u :=
    of_table_const_long c _ _ (le_succ_self _)
  have zero : ofTable c (K b) = 0 := (init _).trans (constant_table_zero c)
  have unit : ofTable c (K (coeffUnit c.q c.F c.R c.S)) = 1 := (init _).trans (constant_table_one c)
  unfold horizontalThetaFormula horizontalThetaTest thetaPolynomialTest
  dsimp only
  rw [table_log_balance, of_table_add, of_table_mul, ← _root_.pow_two (ofTable c V),
    curve_derivative_square c m (K a) X Y P point,
    slope_curve_derivative c m (K a) X Y P (curve_constant_slope c a) point (curve_motion c a b),
    zero,unit]
  unfold thetaExponent constantTable
  constructor <;> intro h <;> linear_combination h

theorem horizontal_theta_of_formula (a B k m P e : PTm n)
    (h : Γ ⊢[PRAAx] horizontalThetaFormula c.q c.F c.R c.S c.N a B k m P e) :
    horizontalThetaTest c a B k m P e :=
  (horizontal_theta_formula_iff c a B k m P e).mp h

#print axioms subst_tableLogBalance
#print axioms subst_horizontalThetaFormula
#print axioms table_log_balance
#print axioms horizontal_theta_formula_iff
#print axioms horizontal_theta_of_formula

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
