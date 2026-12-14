import IPRADerivations.Algebra.DividedPowers.ScalarAction
import IPRADerivations.Algebra.DividedPowers.PointActionSum
import IPRADerivations.Algebra.FiniteSeries.ActionComposition

/-! # An integral linear combination of a scalar and a second speed

If g acts at speed z, then g(F_v(t)) acts at speed vz. Combine
this polynomial with F_u(t) using the cubic recovery polynomial.
The resulting expression is independent of the input jet. -/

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

def linearSpeed (q F R S u v z : PTm n) :=
  coeffAdd q F (coeffScalar q F R S u) (coeffMul q F R S (coeffScalar q F R S v) z)
omit [Coefficients] in
ipra_subst linearSpeed [subst_coeffAdd,subst_coeffMul,subst_coeffScalar]

def linearAction (q F R S d a u v g : PTm n) :=
  let Fm := scalarAction q F R S d a
  sumAction q F R S d a (cubicIteration q F R S d a d)
    (Fm u) (evalJet q F R S d (succ d) (Fm v) g)
omit [Coefficients] in
ipra_subst linearAction [subst_sumAction,subst_cubicIteration,subst_scalarAction,subst_evalJet]

theorem composed_scalar_action (q F R S d a Y v z g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (scal : Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffScalar q F R S v) Y ≐
      evalJet q F R S d (succ d) Y (scalarAction q F R S d a v))
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z Y ≐ evalJet q F R S d (succ d) Y g) :
    let ev := evalJet q F R S d (succ d)
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffMul q F R S (coeffScalar q F R S v) z) Y ≐
      ev Y (ev (scalarAction q F R S d a v) g) :=
  rescale_action_composition _ _ _ _ _ _ _ _ _ _ hq hF hR low scal act

#print axioms composed_scalar_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
