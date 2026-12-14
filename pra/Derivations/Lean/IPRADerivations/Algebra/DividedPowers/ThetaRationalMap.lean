import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient
import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate

/-! # A theta certificate from the numerator of a rational map

Both identities are tested in the source ring at the shorter
precision. The denominator must agree with the square of the
proposed theta polynomial there. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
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

theorem curve_polynomial_x (a b z m A B C : PTm n)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : curvePolynomialCertificate c a b z m A B C) :
    let M := succ c.N
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let X := sequence readX M H
    let E := evalTable c.q c.F c.R c.S (succ m) M X
    let D := jetRescale c.q c.F c.R c.S M z
    let t := ofTable c
    t (E B) * t (D X) = t (E A) := by
  intro M H X E D t
  have ix := (curve_point_initial c a b).1
  have h₁ := eval_table_zero_at_zero _ _ c.R c.S (succ m) c.N X A (table_modulus_pos c) ix hA
  have h₂ := eval_table_unit_at_zero _ _ _ _ (succ m) c.N X B c.hq c.hF c.hR ix hB
  have act := (curve_rational_map c a b z (E A) (E B) (E C) h₁ h₂
    (curve_map_of_polynomial c a b z m A B C h)).1
  have ht := congrArg (restrict (atLength c M) c.N (le_succ_self _)) act
  rw [map_mul, restrict_table, restrict_table, restrict_table] at ht
  exact ht

def thetaMapIdentity {R : Type*} [CommRing R] (a x r k b e A B P Px Pxx : R) : Prop :=
  B = P ^ 2 ∧ H a x * (Pxx * P - Px ^ 2) + K a x * Px * P =
    (k * x + (k - r ^ 2) * b + e) * P ^ 2 - r ^ 2 * A

theorem curve_theta_of_map (a b z k d A B C m P : PTm n) (e : Carrier c)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : curvePolynomialCertificate c a b z d A B C)
    (test :
      let M := succ c.N
      let hist := curveHistory c.q c.F c.R c.S a b c.N
      let X := sequence readX M hist
      let t := ofTable c
      let J u := t (jetConst c.q c.F c.N u)
      let f i Y := t (evalTable c.q c.F c.R c.S i M X Y)
      let dP := polyDerivative c.q c.F (succ (succ m)) P
      let ddP := polyDerivative c.q c.F (succ m) dP
      thetaMapIdentity (J a) (t X) (J z) (t (thetaExponent c k)) (J b) e
        (f (succ d) A) (f (succ d) B) (f (succ (succ m)) P) (f (succ m) dP) (f m ddP)) :
    curveThetaTest c a b z k m P e := by
  have hx := curve_polynomial_x c a b z d A B C hA hB h
  unfold curveThetaTest thetaPolynomialTest
  dsimp only at hx test ⊢
  rw [test.1] at hx
  rw [of_table_const_long c _ a (le_succ_self _), of_table_const_long c _ z (le_succ_self _),
    of_table_const_long c _ b (le_succ_self _), hx]
  exact test.2

#print axioms curve_polynomial_x
#print axioms curve_theta_of_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
