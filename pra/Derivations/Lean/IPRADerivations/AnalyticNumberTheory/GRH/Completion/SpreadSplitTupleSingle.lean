import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTuple
import IPRADerivations.Foundations.FilteredComposition

/-! # Single-word tuples

If every marked word is allowed, filtering the one-place tuples
by occurrence gives the marked list in its original order. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Tuples

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (exB_one)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel included retests sel_rank rank_lt_size rank_compose sel_compose sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (sel_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Signum (sg)
open SpreadSingular (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H K : PTm 2} {z u B x y i : PTm n}

theorem value_zero (h : Γ ⊢[PRAAx] lt u (base H z)) :
    Γ ⊢[PRAAx] value H z u zero ≐ sel H u (fstT z) (fstT (sndT z)) := by
  apply sel_congr H _ (.eqRefl _) (.eqRefl _)
  unfold digit
  ipra_rw [pw_zero,Division.quo_eq_mul (.eqRefl one) (one_mul u).eqSymm] using [rem,quo,subst_ap2]
  exact (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt h) h).andE₂

theorem retests_one (H K : PTm 2) (z : PTm n) :
    Γ ⊢[PRAAx] retests H K (occurs H K) (fstT (sndT z)) (sndT (sndT z)) (pairT one z) (fstT z) := by
  unfold retests
  ipra_enter [hw,hit] using [sg,subst_inst2,rank,subst_ap2]
  ipra_scope w sh Δ shifting [z]
  let u := rank H w (fstT (sndT z'))
  have hu : Δ ⊢[PRAAx] lt u (base H z') := rank_lt_size H hw hit
  have val := (value_zero hu).eqTrans (sel_rank H hw hit)
  have mark := (mark_at H K z' u zero).eqTrans (congrInst2 K val (.eqRefl _))
  exact (Common.congrSg (occurs_at H K one z' u)).eqTrans
    ((exB_one _ _).eqTrans (Common.congrSg mark))

theorem good_one (h : Γ ⊢[PRAAx] included K H y x B) :
    Γ ⊢[PRAAx] good H K one (params B x y) ≐ size K B y := by
  have t := retests_one (Γ := Γ) H K (params B x y)
  unfold params at t
  ipra_pair_simp at t using [retests,sg,subst_inst2,rank,subst_ap2,Syn.shift_subst,Syn.subst_shift]
  unfold good base params
  ipra_rw [pw_one] using [subst_size]
  ipra_pair_simp using [subst_size]
  exact rank_compose h t (le_refl _)

theorem sel_one (h : Γ ⊢[PRAAx] included K H y x B) (hi : Γ ⊢[PRAAx] lt i (size K B y)) :
    let a := params B x y
    let u := sel (occurs H K) i (pw (base H a) one) (pairT one a)
    Γ ⊢[PRAAx] value H a u zero ≐ sel K i B y := by
  intro a u
  have hu : Γ ⊢[PRAAx] lt u (pw (base H a) one) :=
    (sel_spec (occurs H K) (lt_congr (.eqRefl _) (good_one h).eqSymm hi)).andE₁
  refine (value_zero (lt_congr (.eqRefl _) (pw_one _) hu)).eqTrans ?_
  have t := retests_one (Γ := Γ) H K a
  unfold a params at t
  ipra_pair_simp at t using [retests,sg,subst_inst2,rank,subst_ap2,Syn.shift_subst,Syn.subst_shift]
  unfold u a base params
  ipra_rw [pw_one] using [Foundations.FilteredEnumerationCode.subst_sel,subst_size]
  ipra_pair_simp using [Foundations.FilteredEnumerationCode.subst_sel,subst_size]
  exact sel_compose h t hi

#print axioms good_one
#print axioms sel_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Tuples
