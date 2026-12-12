import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryForms

/-! The extra square cancels at each word. Hence the count on
the stored compact class is the count of the simultaneous
congruences of its unscaled trace matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (inst2_eqK rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborBox (cost vector subst_vector check congruences check_at size subst_base
  system subst_system)
open SpreadNeighborShellCheck (trace_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unscaled_cost (A : Program) (Z : Family) (hf : A.base.forms = Z.forms)
    (hv : A.params.targets = Z.storedTargets) (hs : A.base.size = Z.size)
    (M R w t y : PTm n) (hn : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y)) :
    let N := inst1 A.base.size y
    Γ ⊢[PRAAx] cost A.forms A.target M N R w (pairT t y) ≐
      cost (A.ordinaryForms Z) Z.normTargets M N R w (pairT t y) := by
  dsimp only [cost]
  rw [hs] at hn ⊢
  apply sum_congr_bounded
  ipra_enter [_hj] with [hn] using [subst_inst1,subst_vector]
  exact (trace_at _ _ _ _ _ _).eqTrans
    ((A.unscaled_row Z hf hv _ _ _ _ hn).eqTrans (trace_at _ _ _ _ _ _).eqSymm)

def naturalCount (A : Program) (Z : Family) (radius : PTm 1) :=
  SpreadNeighborBox.count (congruences (A.unscaled Z) radius) radius A.base.size

def storedCount (A : Program) (radius : PTm 1) :=
  SpreadNeighborBox.count (check A.compact radius) radius A.base.size

theorem unscaled_count (A : Program) (Z : Family) (hf : A.base.forms = Z.forms)
    (hv : A.params.targets = Z.storedTargets) (hs : A.base.size = Z.size)
    (radius : PTm 1) (t y : PTm n)
    (h : Γ ⊢[PRAAx] system (A.ordinaryForms Z) Z.normTargets
      (inst1 A.params.forms y) (inst1 A.base.size y) (pairT t y)) :
    Γ ⊢[PRAAx] inst2 (A.storedCount radius) t y ≐ inst2 (A.naturalCount Z radius) t y := by
  refine Prf.eqTrans ?_ (SpreadNeighborBox.count_equal (A.unscaled Z) radius t y h)
  unfold storedCount
  rw [SpreadNeighborBox.count_at,SpreadNeighborBox.count_at]
  unfold size rank
  have hn := h.andE₁
  apply sum_congr_bounded
  ipra_enter [_hw] with [hn] using [subst_inst1,subst_base]
  rw [inst2_sgB,inst2_sgB,inst2_eqK,inst2_eqK]
  refine congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (Common.congrEqb ?_ (.eqRefl _)))
  exact (check_at A.compact radius _ _ _).eqTrans
    ((A.unscaled_cost Z hf hv hs _ _ _ _ _ hn).eqTrans
      (check_at (A.unscaled Z) radius _ _ _).eqSymm)

#print axioms unscaled_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
