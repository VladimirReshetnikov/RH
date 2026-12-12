import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussParity

/-! At every nontrivial slope the actual signed score has a lower
bound as well as an upper one. Clearing the Gaussian comparison in
the negative direction costs four units per entry. No coprimality
of the slope is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborSeries (balanced subst_cycle cycle_at cycleBody orbitData subst_orbitData)
open GaussianRationalMetric (qnegative_represents)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRootAlgebra (re_neg)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled (W : PTm 1) (F : PTm 2) (q α a x : PTm n) :
    Γ ⊢[PRAAx] SpreadNeighborSeries.cycle (weighted W F) q α a x ≐
      inst1 W x*SpreadNeighborSeries.cycle F q α a x := by
  apply sum_scale_bounded
  ipra_enter [_hj] using [subst_orbitData,subst_inst1]
  ipra_rw [cycle_at,cycle_at]
  rw [weighted_at]
  exact .eqRefl _

theorem reverse (Q W : PTm 1) (α a x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (ha : Γ ⊢[PRAAx] lt a (inst1 Q x)) (hk : Γ ⊢[PRAAx] le one (rem α (inst1 Q x))) :
    Γ ⊢[PRAAx] le (SpreadNeighborSeries.cycle (bias W) (inst1 Q x) α a x)
      (SpreadNeighborSeries.cycle (realBody Q W) (inst1 Q x) α a x+inst1 Q x*num 4) := by
  have h := collect Q W (inst1 Q x) α a x (inst1 Q x) hw
  have b := bounded_negative _ _ _ hw (cancelled Q W α a x hq hw ha hk)
  apply Common.mul_cancel_le hw
  refine le_congr (scaled W (bias W) _ _ _ _)
    ((congrAdd (scaled W (realBody Q W) _ _ _ _) (.eqRefl (inst1 W x*(inst1 Q x*num 4)))).eqTrans
      (by ipra_ring)) ?_
  refine upper _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hw hw) hw (by ipra_le!)
    (qnegative_represents _ _ _ h) b ?_
  rw [re_neg,signed_real]
  unfold positive negative SpreadNeighborSeries.cycle
  ring

theorem reverse_balance (Q W : PTm 1) (α x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (hk : Γ ⊢[PRAAx] le one (rem α (inst1 Q x))) :
    Γ ⊢[PRAAx] balanced (bias W) (realBody Q W) (inst1 Q x) α (num 4) x := by
  unfold balanced
  ipra_enter [ha] with [hq,hw,hk] using [subst_cycle,subst_inst1]
  exact reverse _ _ _ _ _ hq hw ha hk

#print axioms reverse_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
