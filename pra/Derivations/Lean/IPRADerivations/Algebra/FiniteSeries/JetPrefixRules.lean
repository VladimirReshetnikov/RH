import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Foundations.SequencePrefixRules

/-! # Agreement through an index for the entrywise operations on jets, at two lengths

A jet operation that is computed entry by entry reads, for the entry of index
`i`, only the entries of index `i` of its arguments. So its result at a length
`N` and at a length `M`, on arguments that agree through `j`, agree through
`j` as soon as `j < N` and `j < M`. This is what a restriction of a statement
to a shorter length uses, one operation at a time:

* constants and the zero jet: `jet_const_agree`, `jet_zero_agree`;
* sum, scaling by a number, action of a coefficient:
  `jet_add_agree`, `jet_scale_agree`, `jet_act_agree`;
* rescaling of the variable and a coefficient map applied entrywise:
  `jet_rescale_agree`, `jet_map_agree`.

`jet_entry_through` restates agreement through `j` for the reader `jetEntry`,
in the form taken by the congruence lemmas for convolutions. The products
(`jet_mul_same_through`, `jet_power_same_through`) are in `JetProductPrefix`
and `PowerPrefix`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at same_through_sequence)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
/-- Agreement through `j`, read by `jetEntry` at the indices up to `i ≤ j`. -/
theorem jet_entry_through {A B i j : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B j)
    (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
      inst2 jetEntry (var 0) (Syn.shift A) ≐ inst2 jetEntry (var 0) (Syn.shift B)) := by
  ipra_enter [hl] with [h,hi] using [Foundations.SequencePrefix.subst_sameThrough]
  exact (jet_entry _ _).eqTrans
    ((same_through_at h (le_trans hl hi)).eqTrans (jet_entry _ _).eqSymm)

theorem jet_const_agree (q F N M X j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (jetConst q F N X) (jetConst q F M X) j :=
  same_through_sequence constantBody N M _ j hN hM

theorem jet_zero_agree (q F N M j : PTm n) (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (jetZero q F N) (jetZero q F M) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM] using [subst_jetZero]
  exact (jet_zero_at _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans
    (jet_zero_at _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm

theorem jet_add_agree (q F N M A B C D j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (left : Γ ⊢[PRAAx] sameThrough A C j)
    (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] sameThrough (jetAdd q F N A B) (jetAdd q F M C D) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,left,right] using
    [subst_jetAdd,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_add_at _ _ _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (jet_add_at _ _ _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact sum_congr _ _ (same_through_at left hl) (same_through_at right hl)

theorem jet_scale_agree (q F N M a A B j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (h : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetScale q F N a A) (jetScale q F M a B) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,h] using
    [subst_jetScale,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_scale_at _ _ _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (jet_scale_at _ _ _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact scalar_right_congr _ _ _ (same_through_at h hl)

theorem jet_act_agree (q F R S N M X A B j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (h : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetAct q F R S N X A) (jetAct q F R S M X B) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,h] using
    [subst_jetAct,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_act_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (jet_act_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (same_through_at h hl)

theorem jet_rescale_agree (q F R S N M z A B j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (h : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetRescale q F R S N z A) (jetRescale q F R S M z B) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,h] using
    [subst_jetRescale,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (jet_rescale_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (same_through_at h hl)

omit [Coefficients] in
theorem jet_map_agree (f : PTm 2) (N M x A B j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (h : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetMap f N x A) (jetMap f M x B) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,h] using
    [subst_jetMap,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_map_at f _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (jet_map_at f _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact congrInst2 f (same_through_at h hl) (.eqRefl _)

#print axioms jet_entry_through
#print axioms jet_const_agree
#print axioms jet_zero_agree
#print axioms jet_add_agree
#print axioms jet_scale_agree
#print axioms jet_act_agree
#print axioms jet_rescale_agree
#print axioms jet_map_agree

end LeanProofs.IPRA.Algebra.FiniteSeries
