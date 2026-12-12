import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelList

/-! Every monic multiple of X or a listed linear factor
is excluded. The second block uses the rank of the root
among the roots of the power polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def excluded (p r M w : PTm n) := inst2 (listed products) w (data p r M) ≐ one

ipra_subst excluded

theorem exclude_slot (p r M w i v : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (one+length p M+succ r)) (hv : Γ ⊢[PRAAx] lt v (pw p r))
    (h : Γ ⊢[PRAAx] slot p r M i v ≐ w) :
    Γ ⊢[PRAAx] excluded p r M w :=
  hit _ _ _ _ _ (Order.mul_add_lt_mul hi hv)
    ((product_at _ _ _ _).eqTrans ((packed _ _ _ _ _ hp hv).eqTrans h))

theorem first (p M : PTm n) : Γ ⊢[PRAAx] factor p M zero ≐ zero :=
  yes _ _ (le_refl zero)

theorem next_factor (p M i : PTm n) :
    Γ ⊢[PRAAx] factor p M (succ i) ≐ constant p M i := by
  refine (no _ _ (Common.one_le_succ i)).eqTrans ?_
  ipra_rw [pred_succ] using [subst_constant]

theorem exclude_linear (p r M w i b : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] le i (length p M)) (hb : Γ ⊢[PRAAx] lt b (pw p r))
    (h : Γ ⊢[PRAAx] linear p r (factor p M i) b ≐ fullWord p (succ r) w) :
    Γ ⊢[PRAAx] excluded p r M w :=
  exclude_slot p r M w i b hp (by ipra_le! with [hi]) hb
    ((yes _ _ hi).eqTrans (encode _ _ _ _ h))

theorem exclude_root (p r M w a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] lt a p)
    (hb : Γ ⊢[PRAAx] lt b (pw p r))
    (bad : Γ ⊢[PRAAx] a ≐ zero ⋎ rem (pw (rootOf p a) M) p ≐ one)
    (h : Γ ⊢[PRAAx] linear p r a b ≐ fullWord p (succ r) w) :
    Γ ⊢[PRAAx] excluded p r M w := by
  have pos := le_trans Common.one_le_two hp
  ipra_cases bad as [z,u] with [pos,h,hp,hm,ha,hb]
  · refine exclude_linear p r M w zero b pos (zero_le _) hb ?_
    ipra_rw [(first p M).eqTrans z.eqSymm] using [subst_linear]
    exact h
  · ipra_obtain ⟨hi,e⟩ := locate p M a hp hm ha u
    refine exclude_linear p r M w (succ (position p M a)) b pos hi hb ?_
    ipra_rw [next_factor,e] using [subst_linear]
    exact h

#print axioms exclude_slot
#print axioms exclude_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
