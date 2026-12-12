import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelExact
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelCount

/-! Identify the computed label set in both directions.
Enumerate exactly the squarefree monic words with the required
root exclusions in increasing order. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem allowed_of_free (p r M w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one M) (hw : Γ ⊢[PRAAx] lt w (pw p (succ r)))
    (lin : Γ ⊢[PRAAx] avoids p r M w) (sq : Γ ⊢[PRAAx] squarefree p r w) :
    Γ ⊢[PRAAx] allowed p r M w := by
  unfold allowed data
  ipra_cases (eq_or_ne (inst2 (listed products) w (data p r M)) zero) as [ok,bad]
      with [hp,hm,hw,lin,sq]
  · exact ok
  · let j := index products (capacity p r M) (pairT p (pairT r M)) w
    have l := lookup products (capacity p r M) (pairT p (pairT r M)) w bad
    have e := (product_at p r M j).eqSymm.eqTrans l.andE₂
    let i := quo j (pw p r)
    let v := rem j (pw p r)
    have pos := le_trans Common.one_le_two hp
    have hv : _ ⊢[PRAAx] lt v (pw p r) := (div_mod_at (Common.pos_of_one_le (pw_one_le pos r))).andE₂
    apply Prf.botE
    ipra_cases (lt_or_le (length p M) i) as [high,low] with [pos,hp,hm,hw,lin,sq,e,hv]
    · exact no_square p r w _ v pos (Common.one_le_monus_of_lt _ _ high) hw sq
        ((no _ _ high).eqSymm.eqTrans e)
    · exact no_linear _ _ _ _ i v hp hm hw low hv lin e

def label (p r M i : PTm n) :=
  sel (opposite (listed products)) i (pw p (succ r)) (data p r M)

def ordinal (p r M w : PTm n) :=
  size (opposite (listed products)) w (data p r M)

ipra_subst label [sel,wit]
ipra_subst ordinal

theorem enumerate (p r M i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i (amount p r M)) :
    let w := label p r M i
    Γ ⊢[PRAAx] lt w (pw p (succ r)) ⋏ avoids p r M w ⋏ squarefree p r w ⋏ ordinal p r M w ≐ i := by
  intro w
  ipra_obtain ⟨bound,ok,rank⟩ := sel_spec (opposite (listed products)) hi
  have h : Γ ⊢[PRAAx] allowed p r M w := by
    simpa [allowed,w,label,inst2] using eq_of_eqK (listed products) zero ok
  exact .andI bound (.andI (avoids_of_allowed _ _ _ _ hp hm h)
    (.andI (squarefree_of_allowed _ _ _ _ (le_trans Common.one_le_two hp) h) rank))

theorem locate_label (p r M w : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (hw : Γ ⊢[PRAAx] lt w (pw p (succ r)))
    (lin : Γ ⊢[PRAAx] avoids p r M w) (sq : Γ ⊢[PRAAx] squarefree p r w) :
    let i := ordinal p r M w
    Γ ⊢[PRAAx] lt i (amount p r M) ⋏ label p r M i ≐ w := by
  have h : Γ ⊢[PRAAx] neg (inst2 (opposite (listed products)) w (data p r M) ≐ zero) := by
    apply eqK_ne (listed products) zero
    simpa [allowed,inst2] using allowed_of_free p r M w hp hm hw lin sq
  exact .andI (rank_lt_size _ hw h) (sel_rank _ hw h)

#print axioms allowed_of_free
#print axioms enumerate
#print axioms locate_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
