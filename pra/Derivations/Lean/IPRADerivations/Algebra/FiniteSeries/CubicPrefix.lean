import IPRADerivations.Algebra.FiniteSeries.CubicIteration
import IPRADerivations.Algebra.FiniteSeries.JetProductPrefix
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # Contractive iteration for a cubic

For X and Y of positive order, the terms XY and X³ through degree
i + 1 depend only on X through degree i. This gives the same gain
for Y² + aXY − X³ with Y fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cubic_step_prefix (q F R S N a Y X Z i : PTm n)
    (hY : Γ ⊢[PRAAx] jetVanish q F N Y one) (hX : Γ ⊢[PRAAx] jetVanish q F N X one)
    (eq : Γ ⊢[PRAAx] sameThrough X Z i) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] sameThrough (cubicStep q F R S N a Y X) (cubicStep q F R S N a Y Z) (succ i) := by
  have fixed : Γ ⊢[PRAAx] sameThrough Y Y i := by
    unfold sameThrough
    ipra_enter [_hj]
    exact .eqRefl _
  have xy := jet_mul_next_prefix q F R S N X Y Z Y i hX hY hi eq fixed
  have xx := jet_mul_same_through q F R S N X X Z Z i (le_of_lt hi) eq eq
  have low := jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_mul q F R S N X X one one hX hX) (le_add_right _ _)
  have cube := jet_mul_next_prefix q F R S N _ X _ Z i low hX hi xx eq
  unfold cubicStep
  unfold sameThrough
  ipra_enter [hj] with [hi,xy,cube] using [subst_sameThrough,subst_jetAdd,subst_jetAct,subst_jetScale,subst_jetMul]
  have live := lt_of_le_of_lt hj hi
  refine (jet_add_at _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ live).eqSymm)
  refine sum_congr _ _ ?_ ?_
  · refine (jet_add_at _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ live).eqSymm)
    refine sum_congr _ _ (.eqRefl _) ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ live).eqSymm)
    exact mul_pair_congr _ _ _ _ (.eqRefl _) (same_through_at xy hj)
  · refine (jet_scale_at _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ live).eqSymm)
    exact scalar_right_congr _ _ _ (same_through_at cube hj)

#print axioms cubic_step_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
