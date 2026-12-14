import IPRADerivations.Algebra.FiniteSeries.CubicIteration
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct

/-! # Substitution into the cubic iteration

When the input vanishes to order j, substitution preserves a cubic
step at every output length up to j(d+1). For the formal iteration
in one variable it suffices that the constant term vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_cubic_step (q F R S d N T a Y X j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T j) (cut : Γ ⊢[PRAAx] le N (j * succ d)) :
    let ev := evalJet q F R S d N T
    Γ ⊢[PRAAx] ev (cubicStep q F R S (succ d) a Y X) ≐ cubicStep q F R S N a (ev Y) (ev X) := by
  have pos := le_trans Common.one_le_two hq
  have prod := fun A B => eval_jet_mul q F R S d N T A B j hq hF hR low cut
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _ ?_ ?_)
  · refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _ (prod Y Y) ?_)
    refine (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    exact jet_act_congr _ _ _ _ _ (.eqRefl _) (prod X Y)
  · refine (eval_jet_scale _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) ?_)
    exact (prod _ X).eqTrans (jet_mul_congr _ _ _ _ _ (prod X X) (.eqRefl _))

theorem eval_cubic_succ (q F R S d T a i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T) :
    let ev := evalJet q F R S d (succ d) T
    Γ ⊢[PRAAx] ev (cubicIteration q F R S d a (succ i)) ≐
      cubicStep q F R S (succ d) a T (ev (cubicIteration q F R S d a i)) := by
  have lin := (eval_jet_linear_term q F R S d (succ d) T _ hq hF hR hd
    (unit_square _ _ _ _ hq hF hR)).eqTrans fix
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (cubic_iteration_succ _ _ _ _ _ _ _)).eqTrans ?_
  refine (eval_cubic_step _ _ _ _ _ _ _ _ _ _ _ hq hF hR low
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqTrans ?_
  ipra_rw [lin] using [subst_cubicStep]

#print axioms eval_cubic_step
#print axioms eval_cubic_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
