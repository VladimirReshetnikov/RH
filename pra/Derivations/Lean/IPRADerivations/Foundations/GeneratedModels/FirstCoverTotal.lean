import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Descent
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration

/-! # Adding first-cover counts across stages

Every stage reads the same cutoff. Extending the cutoff can only
increase the total, even when the tests at different stages disagree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def totalBody (R : PTm 3) : PTm 2 :=
  length R (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def total (R : PTm 3) (N i y : PTm n) := ap2 (sumF (totalBody R)) N (pairT i y)

ipra_subst total

theorem total_body_at (R : PTm 3) (t i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (totalBody R) t (pairT i y) ≐ length R i (pairT t y) := by
  ipra_eval! [totalBody,subst_length]

theorem total_body_mono (R : PTm 3) (t y : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (inst2 (totalBody R) t (pairT a y)) (inst2 (totalBody R) t (pairT b y)) :=
  le_congr (total_body_at R t a y).eqSymm (total_body_at R t b y).eqSymm
    (FilteredEnumeration.rank_mono (keep R) hab (pairT t y))

theorem total_mono (R : PTm 3) (N y : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (total R N i y) (total R N j y) := by
  unfold total
  apply sum_le_params
  ipra_enter [_ht] with [h] using [subst_pairT]
  exact total_body_mono R _ _ h

def totalCounter (R : PTm 3) (N : PTm 1) : PTm 2 :=
  total R (inst1 N (var 1)) (var 0) (var 1)

theorem total_counter_at (R : PTm 3) (N : PTm 1) (i y : PTm n) :
    inst2 (totalCounter R N) i y = total R (inst1 N y) i y := by
  change Syn.subst ![i,y] (totalCounter R N) = _
  simp only [totalCounter,subst_total,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

#print axioms subst_total
#print axioms total_body_at
#print axioms total_body_mono
#print axioms total_mono
#print axioms total_counter_at

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
