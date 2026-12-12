import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonVertices

/-! The coefficient estimates identify every scaled conjugate
valuation on the exact computed interval occupied by that slot.
Every computed vertex is tight, including repeats used for padding. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonConjugates

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalNewtonCriterion (value_at)
open TerminalNewtonEnvelope (estimates tight leading subst_tight subst_estimates)
open TerminalNewtonGrid (vertices)
open TerminalNewtonPath (walk start ordered subst_walk)
open TerminalNewtonPrefix (plateau)
open TerminalNewtonSecant (amount)
open TerminalNewtonTrace (slopes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (V : ZB) (P p L m y i : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hi : Γ ⊢[PRAAx] lt i m) (hL : Γ ⊢[PRAAx] le m L)
    (left : Γ ⊢[PRAAx] tight V P p L m y (walk P p m i)) :
    Γ ⊢[PRAAx] tight V P p L m y (walk P p m (succ i)) := by
  have top := leading _ _ _ _ _ _ env
  have ascending := (ordered P p m i hi env.andE₂.andE₁.andE₁ top.andE₁).andE₁
  ipra_cases (lt_or_le (walk P p m i) (walk P p m (succ i))) as [yes,no]
    with [ascending,env,hi,hL,left]
  · exact (TerminalNewtonVertices.next _ _ _ _ _ _ _ env hi hL
      (Common.one_le_monus_of_lt _ _ yes) left).andE₁
  · ipra_rw [le_antisymm no ascending] using [subst_tight]
    exact left

theorem at_vertex (V : ZB) (P p L m y i : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hi : Γ ⊢[PRAAx] le i m) (hL : Γ ⊢[PRAAx] le m L) :
    Γ ⊢[PRAAx] tight V P p L m y (walk P p m i) := by
  ipra_induct_upto i (by exact ⟨trivial,trivial⟩) using [subst_tight,subst_walk]
  · ipra_rw [start P p m] using [subst_tight]
    exact env.andE₂.andE₁
  · ipra_step [ih,hj] with [env,hi,hL] using [subst_tight,subst_walk,subst_estimates]
    exact step _ _ _ _ _ _ _ env (le_trans hj hi) hL ih

theorem in_segment (V : ZB) (P p L m y i t : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hi : Γ ⊢[PRAAx] lt i m) (hL : Γ ⊢[PRAAx] le m L)
    (lo : Γ ⊢[PRAAx] le (walk P p m i) t)
    (high : Γ ⊢[PRAAx] lt t (walk P p m (succ i))) :
    Γ ⊢[PRAAx] ZT.eq (amount P p L (walk P p m i) (walk P p m (succ i))) (V.val t y) := by
  have top := leading _ _ _ _ _ _ env
  have cap := (ordered P p m i hi env.andE₂.andE₁.andE₁ top.andE₁).andE₂
  have left := at_vertex _ _ _ _ _ _ _ env (le_of_lt hi) hL
  have h := TerminalNewtonVertices.next V P p L m y i env hi hL
    (Common.one_le_monus_of_lt _ _ (le_trans (Order.succ_le_succ lo) high)) left
  have same := plateau _ _ _ _ _ _ env.andE₁ lo high cap h.andE₂.andE₂
  exact ZT.derive ((ZT.toZ_eq h.andE₂.andE₁).trans (ZT.toZ_eq same).symm)

theorem at_grid (V : ZB) (P L m : PTm 1) (p i t x : PTm n)
    (env : Γ ⊢[PRAAx] estimates V (scalarAt P x) p (scalarAt L x) (scalarAt m x) (pairT p x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt m x))
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (lo : Γ ⊢[PRAAx] le (inst2 (vertices P m) i (pairT p x)) t)
    (high : Γ ⊢[PRAAx] lt t (inst2 (vertices P m) (succ i) (pairT p x))) :
    Γ ⊢[PRAAx] ZT.eq ((slopes P L (vertices P m)).val i (pairT p x)) (V.val t (pairT p x)) := by
  have h := in_segment V _ _ _ _ _ i t env hi hL
    (le_congr (TerminalNewtonGrid.read _ _ _ _ _) (.eqRefl _) lo)
    (lt_congr (.eqRefl _) (TerminalNewtonGrid.read _ _ _ _ _) high)
  exact ZT.derive ((ZT.toZ_eq (value_at P L m p i x)).trans (ZT.toZ_eq h))

#print axioms at_vertex
#print axioms at_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonConjugates
