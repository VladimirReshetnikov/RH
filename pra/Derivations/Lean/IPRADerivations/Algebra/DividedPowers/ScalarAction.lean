import IPRADerivations.Algebra.DividedPowers.IntegerAction
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # The second coordinate of a positive integer multiple

This polynomial depends on the coefficient packet, the curve
parameter and the multiplier. It uses no input Taylor data. -/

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

def scalarAction (q F R S d a m : PTm n) :=
  sndT (pointIteration q F R S (succ d) a (cubicIteration q F R S d a d)
    (indeterminateJet q F R S (succ d)) (pred m))
omit [Coefficients] in
ipra_subst scalarAction [subst_pointIteration,subst_cubicIteration,subst_indeterminateJet]

theorem scalar_action_of_multiple (q F R S d a X Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] multipleAt q F R S d a X Y (coeffUnit q F R S)
      (cubicIteration q F R S d a d) (indeterminateJet q F R S (succ d)) (pred m)) :
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffScalar q F R S m) Y ≐
      evalJet q F R S d (succ d) Y (scalarAction q F R S d a m) := by
  have same : Γ ⊢[PRAAx] coeffScalar q F R S m ≐ coeffScalar q F R S (succ (pred m)) := by
    ipra_congr (coeffScalar (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,Common.pos_of_one_le hm]
  exact (jet_rescale_congr _ _ _ _ _ same (.eqRefl _)).eqTrans h.andE₂.eqSymm

#print axioms scalar_action_of_multiple

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
