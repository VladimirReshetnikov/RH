import IPRADerivations.Algebra.FiniteSeries.OrbitAverage
import IPRADerivations.Algebra.FiniteSeries.ScaleResidue
import IPRADerivations.Algebra.FiniteSeries.CongruenceAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationHalf

/-! # Select a congruence class by an integral substitution -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def orbitProjection (q F R S d V g m r : PTm n) :=
  jetScale q F (succ d) r (orbitAverage q F R S d V g m)
omit [Coefficients] in
ipra_subst orbitProjection [subst_jetScale,subst_orbitAverage]

variable [ModularCoefficients]

theorem orbit_projection (q F R S d Z V Y g m a r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m)
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z a) V ≐ coeffUnit q F R S)
    (inv : Γ ⊢[PRAAx] rem (r*m) q ≐ one)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) Z Y ≐ evalJet q F R S d (succ d) Y g) :
    Γ ⊢[PRAAx] congruencePart q F (succ d) m a Y ≐
      evalJet q F R S d (succ d) Y (orbitProjection q F R S d V g m r) := by
  have pos := le_trans Common.one_le_two hq
  have avg := eval_orbit_average q F R S d Z V Y g m hq hF hR hd low act
  have proj := character_average q F R S (succ d) Z V Y m a hq hF hR hm hz pair fixed
  have norm := congruence_part_action_fixed _ _ _ _ _ m a _ _ fixed
  refine .eqSymm ((eval_jet_scale _ _ _ _ _ _ _ _ _ pos).eqTrans ?_)
  refine (jet_scale_congr _ _ _ (.eqRefl _) (avg.eqTrans proj)).eqTrans ?_
  refine (jet_scale_comp _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_scale_residue _ _ _ _ _ _ pos (inv.eqTrans (Euler.rem_small hq hq).eqSymm)).eqTrans ?_
  exact (jet_scale_congr _ _ _ (.eqRefl _) norm.eqSymm).eqTrans
    ((scale_one_action _ _ _ _ _ _ _ pos).eqTrans norm)

#print axioms orbit_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
