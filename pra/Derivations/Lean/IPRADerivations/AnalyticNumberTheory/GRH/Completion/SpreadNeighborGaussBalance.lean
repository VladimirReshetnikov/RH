import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussIntegerSum

/-! The natural programs for the real weights satisfy every affine
mean test. Only a zero slope receives the full W² allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborSeries (balanced subst_balanced subst_cycle)
open SpreadNeighborSeries.System (cycles)
open GaussianRationalMetric (bounded)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared (Q W : PTm 1) (α a x A H : PTm n) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (cap : Γ ⊢[PRAAx] bounded (orbitSum Q W α a x) A (inst1 W x))
    (size : Γ ⊢[PRAAx] le (A*inst1 W x) (inst1 Q x*H)) :
    Γ ⊢[PRAAx] le (SpreadNeighborSeries.cycle (positive Q W) (inst1 Q x) α a x)
      (SpreadNeighborSeries.cycle (negative W) (inst1 Q x) α a x+inst1 Q x*H) := by
  have h := collect Q W (inst1 Q x) α a x (inst1 Q x) hw
  exact upper _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hw hw) hw
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (inst1 W x) size)) h cap
    (signed_real _ _ _)

theorem balance (Q W : PTm 1) (α a x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (ha : Γ ⊢[PRAAx] lt a (inst1 Q x)) (hk : Γ ⊢[PRAAx] lt α (inst1 Q x)) :
    let q := inst1 Q x
    let w := inst1 W x
    Γ ⊢[PRAAx] le (SpreadNeighborSeries.cycle (positive Q W) q α a x)
      (SpreadNeighborSeries.cycle (negative W) q α a x+q*(w*w*eqb α zero+num 11*w)) := by
  intro q w
  have p := le_trans Common.one_le_two hq
  ipra_rcases zero_or_succ α as z | s with [hq,hw,ha,hk,p]
  · refine cleared _ _ _ _ _ _ _ hw (full _ _ _ _ _ p hw) ?_
    ipra_rw [eqb_of_eq z]
    ipra_le!
  · have u := le_congr (.eqRefl _) (Euler.rem_small hq hk).eqSymm (Common.one_le_of_pos s)
    refine cleared _ _ _ _ _ _ _ hw (cancelled _ _ _ _ _ p hw ha u) ?_
    ipra_le!

theorem all_cycles (Q W : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    Γ ⊢[PRAAx] cycles (positive Q W) (negative W) (inst1 Q x) (inst1 W x) (num 11*inst1 W x) x := by
  unfold cycles
  ipra_enter [hk] with [hq,hw] using [subst_balanced,subst_inst1]
  unfold balanced
  ipra_enter [ha] with [hq,hw,hk] using [subst_cycle,subst_inst1]
  exact balance _ _ _ _ _ hq hw ha hk

#print axioms all_cycles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
