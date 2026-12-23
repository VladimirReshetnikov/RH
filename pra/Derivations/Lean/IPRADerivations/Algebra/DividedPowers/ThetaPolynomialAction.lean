import IPRADerivations.Algebra.DividedPowers.TableSlopeRestriction
import IPRADerivations.Algebra.DividedPowers.ThetaCoordinateExpressions
import IPRADerivations.Algebra.DividedPowers.ThetaPolynomialTest
import IPRADerivations.Algebra.DividedPowers.TableLength
import IPRADerivations.Foundations.SequencePrefixRules

/-! # Cleared coordinates at a unit speed from a theta polynomial test

The theta test supplies the first coordinate one row beyond the desired
precision. Differentiation recovers the velocity. The degree of P is an
arithmetic term, and P''' is evaluated by a sum that can be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequencePrefix (same_below_succ_of_through same_through_refl)
open Coefficients ThetaCoordinates

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- An extra working row in the evaluation does not affect the class
at the precision required for the chain rule. -/
theorem eval_table_extra_row (j x P : PTm n) :
    let t := ofTable (atLength c (succ c.N))
    t (evalTable c.q c.F c.R c.S j (succ (succ c.N)) x P) =
      t (evalTable c.q c.F c.R c.S j (succ c.N) x P) :=
  of_table_prefix (atLength c (succ c.N)) _ _ (same_below_succ_of_through
    (eval_table_agree c.q c.F c.R c.S j (succ (succ c.N)) (succ c.N) x x P c.N
      (Common.lt_succ_of_le (le_succ_self _)) (Common.lt_succ_of_le (le_refl _))
      (same_through_refl x c.N)))

variable [ModularCoefficients]

theorem theta_polynomial_action (a x X r k b m P e : PTm n) (w V : Carrier c)
    (ha : slope c a = 0) (hr : slope c r = 0) (hk : slope c k = 0) (he : slope c e = 0)
    (hb : ofTable (atLength c (succ c.N)) b = 0)
    (hw : w * ofTable c r = 1) (hX : slope c X = ofTable c r * V)
    (test : thetaPolynomialTest (atLength c (succ c.N)) a x X r k b m P
      (ofTable (atLength c (succ c.N)) e)) :
    let t := ofTable c
    let E j := evalTable c.q c.F c.R c.S j (succ c.N) x
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let ddP := polyDerivative c.q c.F (succ m) dP
    let D := t (E (succ (succ m)) P)
    let D₁ := t (E (succ m) dP)
    let D₂ := t (E m ddP)
    let D₃ := t (tableTaylor c.q c.F c.R c.S (succ c.N) m x (polyDerivative c.q c.F m ddP))
    let A := numerator (t a) (t k) (t e) (t x) D D₁ D₂
    let Ax := numeratorX (t a) (t k) (t e) (t x) D D₁ D₂ D₃
    D ^ 2 * t X = w ^ 2 * A ∧
      (D ^ 2) ^ 2 * V = w ^ 3 * (D ^ 2 * Ax - 2 * D₁ * D * A) * slope c x := by
  let T := ofTable (atLength c (succ c.N))
  let E j := evalTable c.q c.F c.R c.S j (succ c.N) x
  let dP := polyDerivative c.q c.F (succ (succ m)) P
  let ddP := polyDerivative c.q c.F (succ m) dP
  let D := E (succ (succ m)) P
  let D₁ := E (succ m) dP
  let D₂ := E m ddP
  let D₃ := tableTaylor c.q c.F c.R c.S (succ c.N) m x (polyDerivative c.q c.F m ddP)
  have eq : (numExpr a k e x D D₁ D₂).value T = (scaledExpr r D X).value T := by
    let L j Q := T (evalTable c.q c.F c.R c.S j (succ (succ c.N)) x Q)
    change RationalMap.H (T a) (T x) *
        (L m ddP * L (succ (succ m)) P - L (succ m) dP ^ 2) +
      RationalMap.K (T a) (T x) * L (succ m) dP * L (succ (succ m)) P =
      (T k * T x + (T k - T r ^ 2) * T b + T e) * L (succ (succ m)) P ^ 2 -
        T r ^ 2 * (L (succ (succ m)) P ^ 2 * T X) at test
    unfold L T at test
    rw [hb, MulZeroClass.mul_zero, _root_.add_zero, eval_table_extra_row c (succ (succ m)) x P,
      eval_table_extra_row c (succ m) x dP, eval_table_extra_row c m x ddP] at test
    rw [value_numExpr, value_scaledExpr, numerator]
    exact (congrArg (fun z => (T k * T x + T e) * T D ^ 2 - z) test).trans
      (sub_sub_cancel _ _)
  obtain ⟨h, dh⟩ := value_and_tangent_of_eq c _ _ eq
  have h₀ : slope c D = ofTable c D₁ * slope c x := slope_eval_table c (succ m) x P
  have h₁ : slope c D₁ = ofTable c D₂ * slope c x := slope_eval_table c m x dP
  have h₂ : slope c D₂ = ofTable c D₃ * slope c x := slope_table_taylor c m m x ddP (le_refl _)
  rw [value_numExpr, value_scaledExpr] at h
  rw [tangent_numExpr _ _ _ _ _ _ _ _ _ _ ha hk he h₀ h₁ h₂,
    tangent_scaledExpr _ _ _ _ _ _ _ _ hr h₀ hX] at dh
  exact cleared_coordinates hw h dh

#print axioms eval_table_extra_row
#print axioms theta_polynomial_action

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
