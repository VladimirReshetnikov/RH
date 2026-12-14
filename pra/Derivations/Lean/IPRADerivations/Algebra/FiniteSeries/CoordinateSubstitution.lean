import IPRADerivations.Algebra.FiniteSeries.InverseEvaluation
import IPRADerivations.Algebra.FiniteSeries.RescaleEvaluation

/-! # Transfer a rescaling equation to another coordinate

For T = H(Y), Y = T + E(Y) and Y(Pz) = f(Y), the new outer
polynomial is H composed with f and the computed inverse iteration.
All compositions are truncated at d. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def conjugatedSeries (q F R S d E H f : PTm n) :=
  let ev := evalJet q F R S d (succ d)
  ev (inverseIteration q F R S d E d) (ev f H)
omit [Coefficients] in
ipra_subst conjugatedSeries [subst_evalJet,subst_inverseIteration]

theorem rescale_change_coordinate (q F R S d T Y E H P f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T)
    (hy : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F (succ d) T (evalJet q F R S d (succ d) Y E))
    (change : Γ ⊢[PRAAx] T ≐ evalJet q F R S d (succ d) Y H)
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) P Y ≐ evalJet q F R S d (succ d) Y f) :
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) P T ≐
      evalJet q F R S d (succ d) T (conjugatedSeries q F R S d E H f) := by
  let ev := evalJet q F R S d (succ d)
  let V := inverseIteration q F R S d E d
  have inv := eval_inverse q F R S d T Y E hq hF hR hd low fix hy he eq
  have left : Γ ⊢[PRAAx] jetRescale q F R S (succ d) P T ≐ ev Y (ev f H) := by
    unfold ev
    ipra_rw [change,jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR,act] using [subst_jetRescale,subst_evalJet]
    exact (eval_jet_comp_same _ _ _ _ _ _ _ _ hq hF hR hy).eqSymm
  exact left.eqTrans ((eval_jet_congr _ _ _ _ _ _ inv (.eqRefl _)).eqTrans
    (eval_jet_comp_same q F R S d T V (ev f H) hq hF hR low).eqSymm)

#print axioms rescale_change_coordinate

end LeanProofs.IPRA.Algebra.FiniteSeries
