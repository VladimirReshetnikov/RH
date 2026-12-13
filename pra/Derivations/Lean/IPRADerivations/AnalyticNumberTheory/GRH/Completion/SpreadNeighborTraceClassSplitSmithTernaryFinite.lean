import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryTravel

/-! A finite orbit admitting all iterated integral differences divided
by three is constant. The induction starts at a bound of zero and
works backwards through the successive differences. -/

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

def collapse (G : PTm 3) (x L B k : PTm n) :=
  le k B ⟶ bound G x L (monus B k) k ⟶ bound G x L (succ (monus B k)) zero

ipra_subst collapse [subst_bound]

private def syntaxBound (G : PTm 3) (x L j B : PTm n) : BFm n :=
  .all L (.le (zabs (obs G (Syn.shift x) (Syn.shift j) (var 0))) (Syn.shift B))

private def syntaxCollapse (G : PTm 3) (x L B k : PTm n) : BFm n :=
  .imp (.le k B) (.imp (syntaxBound G x L (monus B k) k)
    (syntaxBound G x L (succ (monus B k)) zero))

private theorem relax (b : Γ ⊢[PRAAx] bound G x L j zero) :
    Γ ⊢[PRAAx] bound G x L j (succ zero) := by
  unfold bound
  ipra_enter [hi] with [b] using [subst_bound,subst_obs,subst_zabs]
  exact le_trans (get b hi) (zero_le _)

theorem collapse_zero (B : PTm n) (h : Γ ⊢[PRAAx] flow G T x L) :
    Γ ⊢[PRAAx] collapse G x L B zero := by
  unfold collapse
  ipra_enter [_hk,b] with [h]
  exact shrink_all h (relax b)

theorem collapse_step (h : Γ ⊢[PRAAx] flow G T x L) (ih : Γ ⊢[PRAAx] collapse G x L B k) :
    Γ ⊢[PRAAx] collapse G x L B (succ k) := by
  unfold collapse
  ipra_enter [hk,b] with [ih,h]
  have u := ih.impE (le_trans (le_succ_self _) hk)
  ipra_rw [Common.monus_succ_of_lt hk] at u using [subst_bound]
  exact vanish h b (u.impE (shrink_all h b))

theorem collapse_all (B k : PTm n) (h : Γ ⊢[PRAAx] flow G T x L) :
    Γ ⊢[PRAAx] collapse G x L B k := by
  ipra_binduct k (syntaxCollapse G (Syn.shift x) (Syn.shift L) (Syn.shift B) (var 0))
    using [subst_collapse]
  · exact collapse_zero _ h
  · ipra_step [ih] with [h] using [subst_collapse,subst_flow]
    exact collapse_step h ih

def firstSize (G : PTm 3) : PTm 2 := zabs (obs G (var 1) zero (var 0))

theorem first_bound (G : PTm 3) (x L : PTm n) :
    Γ ⊢[PRAAx] bound G x L zero (ap2 (sumF (firstSize G)) L x) := by
  unfold bound
  ipra_enter [hi] using [subst_zabs,subst_obs]
  simpa only [Syn.shift,firstSize,inst2,subst_zabs,subst_obs,Syn.subst_var,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one] using sum_term_le (firstSize G) (x := Syn.shift x) hi

theorem constant (h : Γ ⊢[PRAAx] flow G T x L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] le (zabs (obs G x one i)) zero := by
  let b := ap2 (sumF (firstSize G)) L x
  have u := (collapse_all b b h).impE (le_refl _)
  ipra_rw [monus_self] at u using [subst_bound]
  exact get (u.impE (first_bound G x L)) hi

#print axioms collapse_zero
#print axioms collapse_step
#print axioms collapse_all
#print axioms first_bound
#print axioms constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
