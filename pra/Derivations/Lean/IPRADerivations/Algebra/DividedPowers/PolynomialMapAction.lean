import IPRADerivations.Algebra.DividedPowers.RationalAction
import IPRADerivations.Algebra.DividedPowers.WeightedPolynomialMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrigin
import IPRADerivations.Algebra.FiniteSeries.EvaluationComposition
import IPRADerivations.Algebra.FiniteSeries.CubicInitial

/-! # Construct the rational action on a single parameter

Evaluate the three source polynomials at the outer cubic coordinate
before substituting the parameter. This construction only inverts
two and a series with constant coefficient one. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open TableRing

def polynomialMapAction (q F R S d a m A B C : PTm n) :=
  let U := cubicIteration q F R S d a d
  let E := evalJet q F R S (succ m) (succ d) U
  rationalAction q F R S d a U (E A) (E B) (E C)
omit [Coefficients] in
ipra_subst polynomialMapAction [subst_rationalAction,subst_evalJet,subst_cubicIteration]

variable [ModularCoefficients] (c : TableContext Γ)

theorem polynomial_map_action (w : PTm 2) (t a b z m A B C X Y : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S (succ c.N) t)
    (hd : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (hx : let H := curveHistory c.q c.F c.R c.S a b c.N
          Γ ⊢[PRAAx] jetWeights w c.q c.F (succ c.N) t (sequence readX (succ c.N) H) ≐ X)
    (hy : let H := curveHistory c.q c.F c.R c.S a b c.N
          Γ ⊢[PRAAx] jetWeights w c.q c.F (succ c.N) t (sequence readY (succ c.N) H) ≐ Y)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y
      (cubicIteration c.q c.F c.R c.S c.N a c.N))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : curvePolynomialCertificate c a b z m A B C) :
    Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) z Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y (polynomialMapAction c.q c.F c.R c.S c.N a m A B C) := by
  let N := succ c.N
  let j := ofJet (atLength c N)
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let E := evalJet c.q c.F c.R c.S (succ m) N U
  have u := cubic_iteration_initial c.q c.F c.R c.S c.N a c.N (table_modulus_pos c)
  refine rational_action_under_evaluation c a X Y U z (E A) (E B) (E C) hd odd low recover
    (eval_jet_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR u hB) ?_
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let W := jetWeights w c.q c.F N t
  let x := W (sequence readX N H)
  let y := W (sequence readY N H)
  let D := jetRescale c.q c.F c.R c.S N z
  have sub (P : PTm n) : j (evalJet c.q c.F c.R c.S c.N N Y (E P)) =
      j (evalJet c.q c.F c.R c.S (succ m) N x P) := by
    refine of_jet_congr _ ((eval_jet_comp _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR low
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqTrans ?_)
    exact eval_jet_congr _ _ _ _ _ _ (hx.eqTrans recover).eqSymm (.eqRefl _)
  have dx : j (D X) = j (D x) := of_jet_congr _ (jet_rescale_congr _ _ _ _ _ (.eqRefl _) hx.eqSymm)
  have dy : j (D Y) = j (D y) := of_jet_congr _ (jet_rescale_congr _ _ _ _ _ (.eqRefl _) hy.eqSymm)
  dsimp only [j, D, N] at sub dx dy ⊢
  rw [sub A, sub B, sub C, dx, dy, of_jet_congr (atLength c N) hx.eqSymm, of_jet_congr (atLength c N) hy.eqSymm]
  exact weighted_polynomial_map c w t a b z m A B C hw hm hA hB h

#print axioms polynomial_map_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
