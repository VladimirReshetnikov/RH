import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Foundations.SequencePrefix

/-! # Entries of table powers and table evaluations do not depend on the length

A table of length `N` is a truncated divided-power series. The entry of index
`i < N` of a product reads only the entries of index at most `i` of the
factors (`table_mul_at`: the binomial convolution has no length in it). So the
entries of index at most `j` of a power, of a Taylor sum and of an evaluation
are the same at every length above `j`, and they depend only on the entries of
index at most `j` of the argument:

* `table_power_agree`: `Z^m` at length `N` and `Z'^m` at length `M`;
* `table_taylor_agree`, `eval_table_agree`: the same for `Σ_{k<m} A_k Z^k`.

Here `Z` and `Z'` agree through `j` and `j < N`, `j < M`. With `Z' = Z` this is
independence of the length; with `M = N` it is the prefix property in the
argument. These are the table counterparts of `FiniteSeries.jet_power_length`
and `FiniteSeries.eval_jet_restrict`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def tableAgree (A B N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
omit [Coefficients] in
ipra_subst tableAgree [subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem through_of_table_agree {A B j : PTm n}
    (h : Γ ⊢[PRAAx] tableAgree A B (succ j)) :
    Γ ⊢[PRAAx] sameThrough A B j := by
  unfold sameThrough
  ipra_enter [hi]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hi)

omit [Coefficients] in
private theorem table_agree_at {A B N i : PTm n} (h : Γ ⊢[PRAAx] tableAgree A B N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  ipra_elim h at i with [hi] using [tableAgree,subst_entry]

omit [Coefficients] in
private theorem entries_through {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] sameThrough A B j) (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
      inst2 jetEntry (var 0) (Syn.shift A) ≐ inst2 jetEntry (var 0) (Syn.shift B)) := by
  ipra_enter [hl] with [h,hi] using [Foundations.SequencePrefix.subst_sameThrough]
  exact (jet_entry _ _).eqTrans
    ((same_through_at h (le_trans hl hi)).eqTrans (jet_entry _ _).eqSymm)

private theorem power_agree_succ (q F R S N M Z Z' j m : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j)
    (ih : Γ ⊢[PRAAx] tableAgree (tablePower q F R S N Z m) (tablePower q F R S M Z' m) (succ j)) :
    Γ ⊢[PRAAx] tableAgree (tablePower q F R S N Z (succ m)) (tablePower q F R S M Z' (succ m)) (succ j) := by
  unfold tableAgree
  ipra_enter [hi] with [hN,hM,same,ih] using [subst_tableAgree,subst_tablePower,Foundations.SequencePrefix.subst_sameThrough]
  have bound := Common.le_of_lt_succ hi
  refine (entry_congr (table_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (entry_congr (table_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
  refine (table_mul_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt bound hN)).eqTrans (Prf.eqTrans ?_
    (table_mul_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt bound hM)).eqSymm)
  exact binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (entries_through (through_of_table_agree ih) bound) (entries_through same bound)

/-- The entries of index at most `j` of `Z^m` at length `N` and of `Z'^m` at length `M` agree when
`Z`, `Z'` agree through `j`. -/
theorem table_power_agree (q F R S N M Z Z' j m : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j) :
    Γ ⊢[PRAAx] sameThrough (tablePower q F R S N Z m) (tablePower q F R S M Z' m) j := by
  apply through_of_table_agree
  ipra_binduct m using [subst_tableAgree,subst_tablePower]
  · unfold tableAgree
    ipra_enter [hi] with [hN,hM] using [subst_tablePower]
    have bound := Common.le_of_lt_succ hi
    refine (entry_congr (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
      (entry_congr (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqSymm)
    exact (sequence_decode constantBody (lt_of_le_of_lt bound hN)).eqTrans
      (sequence_decode constantBody (lt_of_le_of_lt bound hM)).eqSymm
  · ipra_step [ih] with [hN,hM,same] using [subst_tableAgree,subst_tablePower,Foundations.SequencePrefix.subst_sameThrough]
    exact power_agree_succ _ _ _ _ _ _ _ _ _ _ hN hM same ih

private theorem taylor_agree_succ (q F R S N M m Z Z' A j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j)
    (ih : Γ ⊢[PRAAx] tableAgree (tableTaylor q F R S N m Z A) (tableTaylor q F R S M m Z' A) (succ j)) :
    Γ ⊢[PRAAx] tableAgree (tableTaylor q F R S N (succ m) Z A)
      (tableTaylor q F R S M (succ m) Z' A) (succ j) := by
  unfold tableAgree
  ipra_enter [hi] with [hN,hM,same,ih] using [subst_tableAgree,subst_tableTaylor,Foundations.SequencePrefix.subst_sameThrough]
  have bound := Common.le_of_lt_succ hi
  have liveN := lt_of_le_of_lt bound hN
  have liveM := lt_of_le_of_lt bound hM
  refine (entry_congr (table_taylor_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (entry_congr (table_taylor_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
  refine (jet_add_at _ _ _ _ _ _ liveN).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ liveM).eqSymm)
  refine sum_congr _ _ (table_agree_at ih hi) ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ liveN).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ liveM).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (same_through_at (table_power_agree _ _ _ _ _ _ _ _ _ _ hN hM same) bound)

/-- The entries of index at most `j` of the Taylor sums of `Z` at length `N` and of `Z'` at length
`M` agree when `Z`, `Z'` agree through `j`. -/
theorem table_taylor_agree (q F R S N M m Z Z' A j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j) :
    Γ ⊢[PRAAx] sameThrough (tableTaylor q F R S N m Z A) (tableTaylor q F R S M m Z' A) j := by
  apply through_of_table_agree
  ipra_binduct m using [subst_tableAgree,subst_tableTaylor]
  · unfold tableAgree
    ipra_enter [hi] with [hN,hM] using [subst_tableTaylor]
    have bound := Common.le_of_lt_succ hi
    refine (entry_congr (table_taylor_zero _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
      (entry_congr (table_taylor_zero _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
    exact (jet_zero_at _ _ _ _ (lt_of_le_of_lt bound hN)).eqTrans
      (jet_zero_at _ _ _ _ (lt_of_le_of_lt bound hM)).eqSymm
  · ipra_step [ih] with [hN,hM,same] using [subst_tableAgree,subst_tableTaylor,Foundations.SequencePrefix.subst_sameThrough]
    exact taylor_agree_succ _ _ _ _ _ _ _ _ _ _ _ hN hM same ih

/-- The entries of index at most `j` of `A(Z)` at length `N` and of `A(Z')` at length `M` agree when
`Z`, `Z'` agree through `j`. -/
theorem eval_table_agree (q F R S d N M Z Z' A j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j) :
    Γ ⊢[PRAAx] sameThrough (evalTable q F R S d N Z A) (evalTable q F R S d M Z' A) j :=
  table_taylor_agree q F R S N M (succ d) Z Z' A j hN hM same

#print axioms table_power_agree
#print axioms table_taylor_agree
#print axioms eval_table_agree

end LeanProofs.IPRA.Algebra.DividedPowers
