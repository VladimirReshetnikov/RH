import IPRADerivations.Algebra.DividedPowers.RationalVelocity
import IPRADerivations.Algebra.DividedPowers.TableChainRule

/-! # Second derivatives of polynomials along the translated cubic

For a polynomial P(x), the first derivative is represented at full table
length by P'(x) v, where v is the velocity in the x direction. Its square
and derivative depend on x alone when the curve parameter is constant. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def curveDerivative (q F R S m N a x y P : PTm n) :=
  tableMul q F R S N
    (evalTable q F R S (succ m) N x (polyDerivative q F (succ (succ m)) P))
    (velocity q F R S N a x y)
omit [Coefficients] in
ipra_subst curveDerivative [subst_tableMul,subst_evalTable,subst_polyDerivative,subst_velocity]

theorem curve_derivative_initial (q F R S m N a x y P : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero q F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (curveDerivative q F R S m N a x y P) zero ≐ coeffZero q F :=
  (table_mul_at _ _ _ _ _ _ _ _ hN).eqTrans
    (binomial_zero_right _ _ _ _ _ _ _ _
      ((jet_entry _ _).eqTrans (velocity_initial _ _ _ _ _ _ _ _ hN hx hy)))

variable (c : TableContext Γ)

theorem of_table_curve_derivative (m a x y P : PTm n) :
    let M := succ c.N
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    ofTable c (curveDerivative c.q c.F c.R c.S m M a x y P) =
      ofTable c (evalTable c.q c.F c.R c.S (succ m) M x dP) *
      ofTable c (velocity c.q c.F c.R c.S M a x y) :=
  of_table_mul_long c _ _ _ (le_succ_self _)

variable [ModularCoefficients]

theorem slope_curve_polynomial (m a x y P : PTm n) (v : motion c a x y 1) :
    slope c (evalTable c.q c.F c.R c.S (succ (succ m)) (succ c.N) x P) =
      ofTable c (curveDerivative c.q c.F c.R c.S m (succ c.N) a x y P) := by
  rw [slope_eval_table, slope_x_velocity c (succ c.N) a x y 1 (le_succ_self _) v,
    _root_.one_mul, of_table_curve_derivative]

theorem curve_derivative_square (m a x y P : PTm n) (point : onCurve c a x y) :
    let M := succ c.N
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    ofTable c (curveDerivative c.q c.F c.R c.S m M a x y P) ^ 2 =
      ofTable c (evalTable c.q c.F c.R c.S (succ m) M x dP) ^ 2 *
      RationalMap.H (ofTable c a) (ofTable c x) := by
  dsimp only
  rw [of_table_curve_derivative, _root_.mul_pow, velocity_square c _ _ _ _ (le_succ_self _) point]

theorem slope_curve_derivative (m a x y P : PTm n) (ha : slope c a = 0)
    (point : onCurve c a x y) (v : motion c a x y 1) :
    let M := succ c.N
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let ddP := polyDerivative c.q c.F (succ m) dP
    slope c (curveDerivative c.q c.F c.R c.S m M a x y P) =
      ofTable c (evalTable c.q c.F c.R c.S m M x ddP) *
        RationalMap.H (ofTable c a) (ofTable c x) +
      ofTable c (evalTable c.q c.F c.R c.S (succ m) M x dP) *
        RationalMap.K (ofTable c a) (ofTable c x) := by
  dsimp only
  unfold curveDerivative
  rw [slope_mul c _ _ _ (le_refl _), slope_eval_table,
    slope_x_velocity c (succ c.N) a x y 1 (le_succ_self _) v,
    slope_velocity c _ _ _ _ _ (le_refl _) ha v, _root_.one_mul, _root_.one_mul,
    _root_.mul_assoc, ← _root_.pow_two, velocity_square c _ _ _ _ (le_succ_self _) point]

#print axioms curve_derivative_initial
#print axioms of_table_curve_derivative
#print axioms slope_curve_polynomial
#print axioms curve_derivative_square
#print axioms slope_curve_derivative

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
