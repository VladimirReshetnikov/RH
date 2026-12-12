import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelLinear

/-! Pack the two coefficient words of P²B into one
block. If 2e+d=r+1 and e is positive, their combined
width e+d is at most r. -/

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

theorem square_at (p r e d a b : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (deg : Γ ⊢[PRAAx] succ r ≐ e+e+d) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] square p r e (b*pw p e+a) ≐ strip (pw p (succ r)) (repeated p r e d a b) := by
  have he := le_congr (.eqRefl _) deg.eqSymm (le_add_right _ _)
  have hd := (congrMonus deg (.eqRefl (e+e))).eqTrans (add_monus' _ _)
  have q := BlockSum.qr_block (i := b) (Common.pos_of_one_le (pw_one_le hp e)) ha
  have u := (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le hp d)) hb).andE₂
  refine (yes _ _ he).eqTrans ?_
  ipra_rw [hd,q.andE₁,q.andE₂,u] using [subst_repeated,subst_strip]

theorem exclude_square (p r M w e d a b : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le one e)
    (deg : Γ ⊢[PRAAx] succ r ≐ e+e+d)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (h : Γ ⊢[PRAAx] repeated p r e d a b ≐ fullWord p (succ r) w) :
    Γ ⊢[PRAAx] excluded p r M w := by
  let L := length p M
  have small : Γ ⊢[PRAAx] le (d+e) r := by ipra_le! with [deg,he]
  have packed := Order.mul_add_lt_mul hb ha
  have bound := le_congr (pw_add p d e) (.eqRefl _) (pw_le_pw_exp hp small)
  refine exclude_slot p r M w (L+e) _ hp (by ipra_le! with [small] using [L])
    (lt_of_lt_of_le packed bound) ?_
  have large : Γ ⊢[PRAAx] lt L (L+e) := by ipra_le! with [he]
  refine (no _ _ large).eqTrans (Prf.eqTrans ?_ (encode _ _ _ _ h))
  ipra_rw [add_monus'] using [subst_square]
  exact square_at _ _ _ _ _ _ hp deg ha hb

#print axioms square_at
#print axioms exclude_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
