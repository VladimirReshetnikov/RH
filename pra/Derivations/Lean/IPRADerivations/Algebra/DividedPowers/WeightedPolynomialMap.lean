import IPRADerivations.Algebra.DividedPowers.WeightedRationalMap
import IPRADerivations.Algebra.DividedPowers.WeightedEvaluation
import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate
import IPRADerivations.Algebra.DividedPowers.TableEvaluationInitial

/-! # Evaluate the rational functions after weighting

The polynomials A, B and C carry ordinary coefficients. Their
degrees need not agree with the output precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open TableRing

variable [ModularCoefficients] (c : TableContext Γ)

theorem weighted_polynomial_map (w : PTm 2) (t a b z m A B C : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S (succ c.N) t)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : curvePolynomialCertificate c a b z m A B C) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let Y := W (sequence readY M H)
    let j := ofJet (atLength c M)
    let e := j (jetConst c.q c.F M a)
    let E P := j (evalJet c.q c.F c.R c.S (succ m) M X P)
    let D P := j (jetRescale c.q c.F c.R c.S M z P)
    E B * D X = E A ∧ E B ^ 2 * (2 * D Y + e * D X) = E C * (2 * j Y + e * j X) := by
  intro H M W X Y j e E D
  let x := sequence readX M H
  let f := evalTable c.q c.F c.R c.S (succ m) M x
  have ix := (curve_point_initial c a b).1
  have h₁ := eval_table_zero_at_zero _ _ c.R c.S (succ m) c.N x A (table_modulus_pos c) ix hA
  have h₂ := eval_table_unit_at_zero _ _ _ _ (succ m) c.N x B c.hq c.hF c.hR ix hB
  have p := weighted_rational_map c w t a b z (f A) (f B) (f C) hw (weights_mul hm)
    h₁ h₂ (curve_map_of_polynomial c a b z m A B C h)
  have eq (P : PTm n) : j (W (f P)) = E P :=
    weight_map_eval (atLength c M) w t (succ m) x P hw hm
  rw [← eq B, ← eq A, ← eq C]
  exact p

#print axioms weighted_polynomial_map

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
