import IPRADerivations.Algebra.DividedPowers.CoordinateAction
import IPRADerivations.Algebra.DividedPowers.PointAddition
import IPRADerivations.Algebra.FiniteSeries.EvaluationInitial

/-! # Add two polynomial actions on the second coordinate

Recover the first coordinates from the same polynomial U. The
actual first coordinate vanishes at zero, so evaluating at Y
detects the zero needed to invert Euler's denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def sumAction (q F R S d a U f g : PTm n) :=
  let ev := evalJet q F R S d (succ d)
  addY q F R S (succ d) a (ev f U) f (ev g U) g
omit [Coefficients] in
ipra_subst sumAction [subst_addY,subst_evalJet]

variable [ModularCoefficients] (c : TableContext Γ)

theorem sum_action (a X Y U r s f g : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y U)
    (act₁ : Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) r Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y f)
    (act₂ : Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) s Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y g)
    (h : sumAt c a X Y r s) :
    Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) (coeffAdd c.q c.F r s) Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y (sumAction c.q c.F c.R c.S c.N a U f g) := by
  have p := point_of_action c X Y U r f low recover act₁
  have t := point_of_action c X Y U s g low recover act₂
  let x := evalJet c.q c.F c.R c.S c.N (succ c.N) f U
  let z := evalJet c.q c.F c.R c.S c.N (succ c.N) g U
  have val := (entry_congr p.andE₁ (.eqRefl zero)).eqTrans
    (jet_rescale_initial_zero c.q c.F c.R c.S c.N r X hx)
  have red := jet_act_unit_vanish_of_eval _ _ _ _ _ Y x (table_modulus_pos c) c.hF low val
  have ix : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F :=
    (entry_congr (reduce_evaluation c f U).eqSymm (.eqRefl zero)).eqTrans
      (jet_vanish_at _ _ _ _ _ _ red (Common.one_le_succ c.N) (le_refl one))
  exact (represents_add c a X Y r s x f z g low ix p t h).andE₂.eqSymm

#print axioms sum_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
