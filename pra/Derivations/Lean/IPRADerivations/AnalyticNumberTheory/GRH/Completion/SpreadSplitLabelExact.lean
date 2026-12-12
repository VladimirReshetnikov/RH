import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelFree

/-! Recover a genuine forbidden divisor from every
match. Unused slots for a repeated factor of excessive
degree carry the out-of-range code. -/

set_option autoImplicit false
set_option maxHeartbeats 890000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_at (p M i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le i (length p M)) :
    let a := factor p M i
    Γ ⊢[PRAAx] lt a p ⋏ restricted p M a := by
  ipra_cases (zero_or_succ i) as [z,u] with [hp,hm,hi]
  · ipra_rw [z,first] using [subst_factor,subst_restricted]
    exact .andI (le_trans Common.one_le_two hp) (.orI₁ (.eqRefl _))
  · have r := root_at p M (pred i) hp hm (le_congr u (.eqRefl _) hi)
    have q : _ ⊢[PRAAx] factor p M i ≐ constant p M (pred i) := no _ _
      (show _ ⊢[PRAAx] lt zero i from Common.one_le_of_pos u)
    ipra_rw [q] using [subst_restricted]
    exact .andI r.andE₁ (.orI₂ r.andE₂)

theorem no_linear (p r M w i b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (hw : Γ ⊢[PRAAx] lt w (pw p (succ r))) (hi : Γ ⊢[PRAAx] le i (length p M))
    (hb : Γ ⊢[PRAAx] lt b (pw p r)) (h : Γ ⊢[PRAAx] avoids p r M w)
    (e : Γ ⊢[PRAAx] slot p r M i b ≐ w) : Γ ⊢[PRAAx] Fm.bot := by
  have a := factor_at _ _ _ hp hm hi
  have eq := decode _ _ (linear p r (factor p M i) b) _ hw ((yes _ _ hi).eqSymm.eqTrans e)
  ipra_elims h at [factor p M i,b] with [a.andE₁,hb,a.andE₂,eq]
    using [avoids,neg,subst_restricted,subst_linear,subst_fullWord]

theorem no_square (p r w e v : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le one e)
    (hw : Γ ⊢[PRAAx] lt w (pw p (succ r))) (h : Γ ⊢[PRAAx] squarefree p r w)
    (q : Γ ⊢[PRAAx] square p r e v ≐ w) : Γ ⊢[PRAAx] Fm.bot := by
  ipra_cases (lt_or_le (succ r) (e+e)) as [large,hd] with [hp,he,hw,h,q]
  · exact lt_irrefl _ _ (lt_congr (q.eqSymm.eqTrans (no _ _ large)) (.eqRefl _) hw)
  · let d := monus (succ r) (e+e)
    let a := rem v (pw p e)
    let b := rem (quo v (pw p e)) (pw p d)
    have ha : _ ⊢[PRAAx] lt a (pw p e) := (div_mod_at (Common.pos_of_one_le (pw_one_le hp e))).andE₂
    have hb : _ ⊢[PRAAx] lt b (pw p d) := (div_mod_at (Common.pos_of_one_le (pw_one_le hp d))).andE₂
    have eq := decode _ _ (repeated p r e d a b) _ hw ((yes _ _ hd).eqSymm.eqTrans q)
    ipra_elims h at [e,a,b] with [he,hd,ha,hb,eq] using [squarefree,neg,subst_repeated,subst_fullWord]

#print axioms factor_at
#print axioms no_linear
#print axioms no_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
