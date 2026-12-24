import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PeriodicTranslation
import IPRADerivations.Foundations.SignedSums

/-! # Detecting a multiple of a prime power by two finite products

Apply an additive label to the two natural parts of each summand.
If the two lists have the same product, the total difference is a
multiple of the period, provided the label distinguishes some multiple
of the preceding prime power from zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold
open LeanProofs.IPRA.IntOrder (zabs)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)
variable {w y p k : PTm n}

theorem signed_label_multiple (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (inst2 L y w ≐ inst2 L zero w))
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L (pw p (succ k)) w ≐ inst2 L zero w)
    (same : Γ ⊢[PRAAx] inst2 L z.pos w ≐ inst2 L z.neg w) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs z) := by
  have norm := fun a => map_rem L op w a law period
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  refine signed_multiple L w z hp hy ?_ (periodic_translation L op _ hm law period) ?_
  · exact .impI (detect.wk.impE ((norm y).wk.eqTrans .hyp0))
  · exact (norm z.pos).eqSymm.eqTrans (same.eqTrans (norm z.neg))

def labelled (f g : PTm 2) (N a b w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 L (inst2 f (var 0) (Syn.shift a)) (Syn.shift w) ≐ inst2 g (var 0) (Syn.shift b))
ipra_subst labelled [subst_inst2]

def balanced (f g : ZB) (N a b w : PTm n) :=
  labelled L f.pos g.pos N a b w ⋏ labelled L f.neg g.neg N a b w ⋏
    (fold L op g.pos N b w ≐ fold L op g.neg N b w)
ipra_subst balanced [subst_labelled,subst_fold]

theorem signed_sum_multiple (f g : ZB) (N a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (inst2 L y w ≐ inst2 L zero w))
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L (pw p (succ k)) w ≐ inst2 L zero w)
    (row : Γ ⊢[PRAAx] balanced L op f g N a b w) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs (f.sum N a)) := by
  unfold balanced at row
  ipra_rcases row as ⟨pos,neg,eq⟩
  exact signed_label_multiple L op _ hp hy detect law period
    ((map_sum L op _ _ _ _ _ _ law pos).eqTrans
      (eq.eqTrans (map_sum L op _ _ _ _ _ _ law neg).eqSymm))

#print axioms signed_label_multiple
#print axioms subst_labelled
#print axioms subst_balanced
#print axioms signed_sum_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
