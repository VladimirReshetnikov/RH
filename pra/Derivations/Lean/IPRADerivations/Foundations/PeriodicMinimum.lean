import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.ApproximateWitness

/-! # The minimum on one period

The running minimum includes both endpoints. If the period is positive
and the last score repeats the first, the least minimizer occurs before
the last endpoint. A cyclic shift preserves the minimum value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PeriodicMinimum

open_ipra
open ApproximateWitness (argmin argmin_spec argmin_tie)
open LeanProofs.IPRA.Probability.FiniteLaws (Mn mn_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q x y i : PTm n}

abbrev minValue (f : PTm 2) (Q x : PTm n) := Mn f Q x
ipra_subst minValue [Mn,subst_ap2]

theorem min_le (f : PTm 2) (hi : Γ ⊢[PRAAx] le i Q) :
    Γ ⊢[PRAAx] le (minValue f Q x) (inst2 f i x) :=
  mn_le f hi

theorem attained_lt (f : PTm 2) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] inst2 f Q x ≐ inst2 f zero x) :
    Γ ⊢[PRAAx] lt (argmin f Q x) Q ⋏ (inst2 f (argmin f Q x) x ≐ minValue f Q x) := by
  have a := argmin_spec (Γ := Γ) f Q x
  refine .andI (.orE (lt_or_eq_of_le a.andE₁) Prf.hyp0 ?_) a.andE₂
  ipra_branch e with [hx,hQ]
  have tie := (congrInst2 f e (.eqRefl x)).eqTrans hx
  exact lt_of_le_of_lt (argmin_tie f (zero_le Q) tie.eqSymm) hQ

theorem cyclic_shift (f : PTm 2) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] inst2 f Q x ≐ inst2 f zero x)
    (hy : Γ ⊢[PRAAx] inst2 f Q y ≐ inst2 f zero y)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ inst2 f (succ (var 0)) (Syn.shift x))) :
    Γ ⊢[PRAAx] minValue f Q x ≐ minValue f Q y := by
  have step_at {j : PTm n} (hj : Γ ⊢[PRAAx] lt j Q) :
      Γ ⊢[PRAAx] inst2 f j y ≐ inst2 f (succ j) x := by
    ipra_elim step at j with [hj] using [subst_inst2]
  apply le_antisymm
  · have a := attained_lt f hQ hy
    exact le_congr (.eqRefl _) ((step_at a.andE₁).eqSymm.eqTrans a.andE₂) (min_le f a.andE₁)
  · have at_succ {j : PTm n} (hj : Γ ⊢[PRAAx] lt j Q) :
        Γ ⊢[PRAAx] le (minValue f Q y) (inst2 f (succ j) x) :=
      le_congr (.eqRefl _) (step_at hj) (min_le f (le_of_lt hj))
    have wrap := Common.pos_of_one_le hQ
    have at_zero := le_congr (.eqRefl _) ((congrInst2 f wrap.eqSymm (.eqRefl x)).eqTrans hx)
      (at_succ (Common.pred_lt wrap))
    have a := argmin_spec (Γ := Γ) f Q x
    have prev := at_succ (Common.pred_lt_of_le hQ a.andE₁)
    refine le_congr (.eqRefl _) a.andE₂ (.orE (zero_or_succ (argmin f Q x)) ?_ ?_)
    · exact le_congr (.eqRefl _) (congrInst2 f Prf.hyp0.eqSymm (.eqRefl x)) at_zero.wk
    · exact le_congr (.eqRefl _) (congrInst2 f Prf.hyp0.eqSymm (.eqRefl x)) prev.wk

#print axioms min_le
#print axioms attained_lt
#print axioms cyclic_shift

end LeanProofs.IPRA.Foundations.PeriodicMinimum
