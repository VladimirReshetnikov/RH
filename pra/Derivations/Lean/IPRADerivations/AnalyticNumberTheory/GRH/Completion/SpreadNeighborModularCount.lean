import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxCongruence

/-! Count simultaneous congruences by the same ranks as the
integral system, term by term. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (inst2_eqK rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def congruences (A : Program) (radius : PTm 1) : PTm 2 :=
  let u := var 1
  let y := sndT u
  residueCost A.base.forms A.params.targets (inst1 A.params.forms y)
    (inst1 A.base.size y) (inst1 radius u) (var 0) u

theorem modular_at (A : Program) (radius : PTm 1) (t w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (congruences A radius) w (pairT t y) ≐
      residueCost A.base.forms A.params.targets (inst1 A.params.forms y)
        (inst1 A.base.size y) (inst1 radius (pairT t y)) w (pairT t y) := by
  ipra_eval [congruences,subst_residueCost,subst_inst1]

theorem count_equal (A : Program) (radius : PTm 1) (t y : PTm n)
    (h : Γ ⊢[PRAAx] system A.base.forms A.params.targets (inst1 A.params.forms y)
      (inst1 A.base.size y) (pairT t y)) :
    Γ ⊢[PRAAx] inst2 (count (check A radius) radius A.base.size) t y ≐
      inst2 (count (congruences A radius) radius A.base.size) t y := by
  rw [count_at,count_at]
  unfold size rank
  apply sum_congr_bounded
  ipra_enter [_hw] with [h] using [subst_system,subst_base,subst_inst1]
  rw [inst2_sgB,inst2_sgB,inst2_eqK,inst2_eqK]
  refine congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (Common.congrEqb ?_ (.eqRefl _)))
  exact (check_at A radius _ _ _).eqTrans
    ((cost_eq _ _ h).eqTrans (modular_at A radius _ _ _).eqSymm)

#print axioms count_equal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
