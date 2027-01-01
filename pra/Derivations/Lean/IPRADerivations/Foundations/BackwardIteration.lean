import IPRADerivations.Foundations.BackwardDemand
import IPRADerivations.Core.InductTactics

/-! # Iterating a term backwards from a terminal value

Use the backward demand schedule with a step given by an open term.
The arguments of the step are the stage, next value and fixed data.
Positivity requires only that a positive input gives a positive output. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BackwardIteration

open_ipra
open BackwardDemand (horizon subst_horizon horizon_final horizon_step
  backward subst_backward backward_zero backward_succ)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- At and beyond stage n the value is D. -/
def need (f : PTm 3) (x n D j : PTm k) := horizon (PTm.toPR f) n D j x

ipra_subst need [subst_horizon]

theorem need_end (f : PTm 3) (x n D : PTm k) :
    Γ ⊢[PRAAx] need f x n D n ≐ D :=
  horizon_final _ _ _ _

theorem need_step (f : PTm 3) (x n D j : PTm k) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] need f x n D j ≐ inst3 f j (need f x n D (succ j)) x :=
  (horizon_step (PTm.toPR f) n D j x hj).eqTrans (toPR_eq f ![j,need f x n D (succ j),x])

def preservesPositive (f : PTm 3) (x : PTm k) : Fm PTm k :=
  .all (.all (le one (var 0) ⟶ le one (inst3 f (var 1) (var 0) (Syn.shift (Syn.shift x)))))

ipra_subst preservesPositive [subst_inst3,Syn.subst_shift,Syn.shift_subst]

theorem preservesPositive_at {f : PTm 3} {x d : PTm k}
    (h : Γ ⊢[PRAAx] preservesPositive f x) (i : PTm k) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (inst3 f i d x) := by
  ipra_elims h at [i,d] with [hd] using [preservesPositive,subst_inst3]

theorem preservesPositive_of_rule {f : PTm 3} {x : PTm k}
    (rule : ∀ {l : ℕ} {Δ : List (Fm PTm l)} (i d y : PTm l),
      (Δ ⊢[PRAAx] le one d) → (Δ ⊢[PRAAx] le one (inst3 f i d y))) :
    Γ ⊢[PRAAx] preservesPositive f x := by
  unfold preservesPositive
  ipra_enter [hd] using [subst_inst3]
  exact rule _ _ _ hd

private theorem backward_positive (f : PTm 3) (x n D t : PTm k) (hd : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] preservesPositive f x) :
    Γ ⊢[PRAAx] le one (backward (PTm.toPR f) n D t x) := by
  ipra_induct t using [subst_backward]
  · exact le_congr (.eqRefl _) (backward_zero _ _ _ _).eqSymm hd
  · ipra_step [ih] with [pos] using [subst_preservesPositive,subst_backward]
    refine le_congr (.eqRefl _) (backward_succ (PTm.toPR f) _ _ _ _).eqSymm ?_
    exact le_congr (.eqRefl _) (toPR_eq f ![_,_,_]).eqSymm (preservesPositive_at pos _ ih)

theorem need_positive (f : PTm 3) (x n D j : PTm k) (hd : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] preservesPositive f x) :
    Γ ⊢[PRAAx] le one (need f x n D j) :=
  backward_positive f x n D (monus n j) hd pos

#print axioms subst_need
#print axioms need_end
#print axioms need_step
#print axioms subst_preservesPositive
#print axioms preservesPositive_at
#print axioms preservesPositive_of_rule
#print axioms need_positive

end LeanProofs.IPRA.Foundations.BackwardIteration
