import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics

/-! # Reading an additive label of a finite sum by a fold

The array of labels can be supplied separately from the summands.
The operation only needs to agree with addition on the image of the
label map. No law on unused codes is required. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Foundations.SumLabelFold

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)

def advance (g : PTm 2) : PTm 4 :=
  inst3 op (var 1) (inst2 g (var 0) (var 2)) (var 3)

def fold (g : PTm 2) (N y w : PTm n) :=
  ap3 (recDef (inst2 L zero (var 1)) (advance op g)) N y w
ipra_subst fold [subst_ap3]

theorem fold_zero (g : PTm 2) (y w : PTm n) :
    Γ ⊢[PRAAx] fold L op g zero y w ≐ inst2 L zero w := by
  simpa only [fold,ap3,subst_inst2,Syn.subst_var,ConciseIPRA.PTm.subst_zero,Matrix.cons_val]
    using rec_zero_vecCons (Γ := Γ) (inst2 L zero (var 1) : PTm 2) (advance op g) ![y,w]

theorem fold_succ (g : PTm 2) (i y w : PTm n) :
    Γ ⊢[PRAAx] fold L op g (succ i) y w ≐ inst3 op (fold L op g i y w) (inst2 g i y) w := by
  simpa only [fold,ap3,advance,subst_inst3,subst_inst2,Syn.subst_var,Matrix.cons_val]
    using rec_succ_vecCons (Γ := Γ) (inst2 L zero (var 1) : PTm 2) (advance op g) i ![y,w]

def preservesAt (w a : PTm n) :=
  Fm.all (inst2 L (Syn.shift a + var 0) (Syn.shift w) ≐
    inst3 op (inst2 L (Syn.shift a) (Syn.shift w)) (inst2 L (var 0) (Syn.shift w)) (Syn.shift w))
ipra_subst preservesAt [subst_inst2,subst_inst3]

def preservesAdd (w : PTm n) := Fm.all (preservesAt L op (Syn.shift w) (var 0))
ipra_subst preservesAdd [subst_preservesAt]

theorem map_add (w a b : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w) :
    Γ ⊢[PRAAx] inst2 L (a+b) w ≐ inst3 op (inst2 L a w) (inst2 L b w) w := by
  have step : Γ ⊢[PRAAx] preservesAt L op w a := by
    ipra_elim law at a using [preservesAdd,subst_preservesAt]
  ipra_elim step at b using [preservesAt,subst_inst2,subst_inst3]

theorem map_sum (f g : PTm 2) (N x y w : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 L (inst2 f (var 0) (Syn.shift x)) (Syn.shift w) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] inst2 L (ap2 (sumF f) N x) w ≐ fold L op g N y w := by
  ipra_induct_upto N using [subst_inst2,subst_ap2,subst_fold]
  · exact (congrInst2 L (sum_zero f x) (.eqRefl w)).eqTrans (fold_zero L op g y w).eqSymm
  · ipra_step [ih,hi] with [law] using [subst_preservesAdd,subst_fold,subst_inst2,subst_ap2]
    refine (congrInst2 L (sum_succ' f _ _) (.eqRefl _)).eqTrans ?_
    refine (map_add L op _ _ _ law).eqTrans (Prf.eqTrans ?_ (fold_succ L op g _ _ _).eqSymm)
    exact congrInst3 op ih (row.allOpen.wk.wk.impE hi) (.eqRefl _)

#print axioms subst_fold
#print axioms fold_zero
#print axioms fold_succ
#print axioms subst_preservesAt
#print axioms subst_preservesAdd
#print axioms map_add
#print axioms map_sum

end LeanProofs.IPRA.Foundations.SumLabelFold
