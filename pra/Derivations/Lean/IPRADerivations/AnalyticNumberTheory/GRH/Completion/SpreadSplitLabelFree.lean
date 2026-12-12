import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelSquare

/-! Intrinsic tests for a monic label. No linear factor
can have root zero or an M-th root of unity, and no monic
factor of positive degree can occur twice. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restricted (p M a : PTm n) :=
  a ≐ zero ⋎ rem (pw (rootOf p a) M) p ≐ one

def avoids (p r M w : PTm n) :=
  let sh := fun z : PTm n => Syn.shift (Syn.shift z)
  Fm.all (.all (lt (var 1) (sh p) ⟶ lt (var 0) (pw (sh p) (sh r)) ⟶
    restricted (sh p) (sh M) (var 1) ⟶
    neg (linear (sh p) (sh r) (var 1) (var 0) ≐ fullWord (sh p) (succ (sh r)) (sh w))))

def squarefree (p r w : PTm n) :=
  let sh := fun z : PTm n => Syn.shift (Syn.shift (Syn.shift z))
  Fm.all (.all (.all (
    let d := monus (succ (sh r)) (var 2+var 2)
    le one (var 2) ⟶ le (var 2+var 2) (succ (sh r)) ⟶
    lt (var 1) (pw (sh p) (var 2)) ⟶ lt (var 0) (pw (sh p) d) ⟶
    neg (repeated (sh p) (sh r) (var 2) d (var 1) (var 0) ≐
      fullWord (sh p) (succ (sh r)) (sh w)))))

ipra_subst restricted [rem,subst_ap2,subst_rootOf]
ipra_subst avoids [Syn.subst_shift,Syn.shift_subst,subst_linear,subst_fullWord,neg]
ipra_subst squarefree [Syn.subst_shift,Syn.shift_subst,subst_repeated,subst_fullWord,neg]

theorem incompatible {p r M w : PTm n}
    (h : Γ ⊢[PRAAx] allowed p r M w) (e : Γ ⊢[PRAAx] excluded p r M w) :
    Γ ⊢[PRAAx] Fm.bot :=
  Foundations.BoundedReflection.one_ne_zero _ (e.eqSymm.eqTrans h)

theorem avoids_of_allowed (p r M w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] allowed p r M w) :
    Γ ⊢[PRAAx] avoids p r M w := by
  unfold avoids neg
  ipra_enter [ha,hb,bad,e] with [hp,hm,h] using
    [subst_allowed,subst_restricted,subst_linear,subst_fullWord]
  exact incompatible h (exclude_root _ _ _ _ _ _ hp hm ha hb bad e)

theorem squarefree_of_allowed (p r M w : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] allowed p r M w) :
    Γ ⊢[PRAAx] squarefree p r w := by
  unfold squarefree neg
  ipra_enter [he,hd,ha,hb,e] with [hp,h] using [subst_allowed,subst_repeated,subst_fullWord]
  exact incompatible h (exclude_square _ _ _ _ _ _ _ _ hp he (eq_add_of_le hd) ha hb e)

#print axioms avoids_of_allowed
#print axioms squarefree_of_allowed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
