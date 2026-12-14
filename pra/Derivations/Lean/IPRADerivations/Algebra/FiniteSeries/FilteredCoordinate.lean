import IPRADerivations.Algebra.FiniteSeries.CoordinateSubstitution
import IPRADerivations.Algebra.FiniteSeries.CoordinateGenerator
import IPRADerivations.Algebra.FiniteSeries.CongruenceAction
import IPRADerivations.Algebra.FiniteSeries.OrderPower

/-! # Transfer to a coordinate selected from the original series

Take H = X − E with E of order at least two. Once the selected
part of Y equals H(Y), the truncated inverse and the rescaling
polynomial in the new coordinate are both computed from E and f. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateAction (q F R S d E f : PTm n) :=
  conjugatedSeries q F R S d (jetScale q F (succ d) one E) (coordinateGenerator q F R S d E) f
omit [Coefficients] in
ipra_subst coordinateAction [subst_conjugatedSeries,subst_coordinateGenerator,subst_jetScale]

variable [ModularCoefficients]

theorem filtered_coordinate_action (q F R S d I Y E P f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (hy : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (change : Γ ⊢[PRAAx] congruencePart q F (succ d) I one Y ≐
      evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E))
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) P Y ≐ evalJet q F R S d (succ d) Y f) :
    let T := congruencePart q F (succ d) I one Y
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) P T ≐
      evalJet q F R S d (succ d) T (coordinateAction q F R S d E f) := by
  have inv := coordinate_generator_inverse _ _ _ _ _ _ _ _ hq hF hR hd fix change
  exact rescale_change_coordinate _ _ _ _ _ _ _ _ _ _ _ hq hF hR hd
    (congruence_part_vanish _ _ _ _ _ _ _ hy) (congruence_part_action_fixed _ _ _ _ _ _ _ _ _ fix)
    hy (jet_vanish_scale _ _ _ _ _ _ he) inv change act

#print axioms filtered_coordinate_action

end LeanProofs.IPRA.Algebra.FiniteSeries
