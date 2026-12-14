import IPRADerivations.Algebra.FiniteSeries.RescaleIteration

/-! # Composition of two polynomial actions on one parameter

If f and g realize the speeds r and s on the given jet Y, the
outer composition g(f(t)) realizes their product. Only Y must
start at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale_action_composition (q F R S d Y r s f g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (a : Γ ⊢[PRAAx] jetRescale q F R S (succ d) r Y ≐ evalJet q F R S d (succ d) Y f)
    (b : Γ ⊢[PRAAx] jetRescale q F R S (succ d) s Y ≐ evalJet q F R S d (succ d) Y g) :
    let ev := evalJet q F R S d (succ d)
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffMul q F R S r s) Y ≐ ev Y (ev f g) := by
  refine (jet_rescale_comp _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  ipra_rw [b,jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR,a] using [subst_jetRescale,subst_evalJet]
  exact (eval_jet_comp_same _ _ _ _ _ _ _ _ hq hF hR low).eqSymm

#print axioms rescale_action_composition

end LeanProofs.IPRA.Algebra.FiniteSeries
