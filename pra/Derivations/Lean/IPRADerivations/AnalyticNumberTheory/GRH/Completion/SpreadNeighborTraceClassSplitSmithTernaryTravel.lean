import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryOrbit

/-! A zero second difference makes all later values affine along
each orbit. Finiteness therefore forces the first difference to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {G : PTm 3} {T : PTm 2} {x L i j B k : PTm n}

theorem walk_zero (b : Γ ⊢[PRAAx] bound G x L j B) :
    Γ ⊢[PRAAx] walkBound G x L j B zero := by
  unfold walkBound
  ipra_enter [hi] with [b] using [subst_bound,subst_obs,subst_zabs,subst_drift]
  exact le_congr (drift_base _ _).eqSymm (.eqRefl _) (get b hi)

theorem walk_step (h : Γ ⊢[PRAAx] flow G T x L)
    (z : Γ ⊢[PRAAx] bound G x L (succ (succ j)) zero)
    (ih : Γ ⊢[PRAAx] walkBound G x L j B k) :
    Γ ⊢[PRAAx] walkBound G x L j B (succ k) := by
  unfold walkBound
  ipra_enter [hi] with [h,z,ih] using [subst_flow,subst_bound,subst_walkBound,subst_obs,subst_zabs,subst_drift]
  have a := act h (Syn.shift j) hi
  have c := act h (succ (Syn.shift j)) hi
  exact le_congr (drift_step _ a.andE₂ c.andE₂ (get z hi)).eqSymm (.eqRefl _) (walk_at ih a.andE₁)

private def walking (G : PTm 3) (x L j B k : PTm n) : BFm n :=
  .all L (.le (zabs (drift (obs G (Syn.shift x) (Syn.shift j) (var 0))
    (obs G (Syn.shift x) (succ (Syn.shift j)) (var 0)) (Syn.shift k))) (Syn.shift B))

theorem walk_all (k : PTm n) (h : Γ ⊢[PRAAx] flow G T x L)
    (b : Γ ⊢[PRAAx] bound G x L j B) (z : Γ ⊢[PRAAx] bound G x L (succ (succ j)) zero) :
    Γ ⊢[PRAAx] walkBound G x L j B k := by
  ipra_binduct k (walking G (Syn.shift x) (Syn.shift L) (Syn.shift j) (Syn.shift B) (var 0))
    using [subst_walkBound]
  · exact walk_zero b
  · ipra_step [ih] with [h,z] using [subst_flow,subst_bound,subst_walkBound]
    exact walk_step h z ih

theorem vanish (h : Γ ⊢[PRAAx] flow G T x L)
    (b : Γ ⊢[PRAAx] bound G x L j B) (z : Γ ⊢[PRAAx] bound G x L (succ (succ j)) zero) :
    Γ ⊢[PRAAx] bound G x L (succ j) zero := by
  have w := walk_all (succ B) h b z
  unfold bound
  ipra_enter [hi] with [b,w] using [subst_bound,subst_walkBound,subst_obs,subst_zabs]
  exact drift_stop (get b hi) (walk_at w hi)

#print axioms walk_step
#print axioms walk_all
#print axioms vanish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
