import IPRADerivations.Algebra.FiniteSeries.SubstitutionPrefix
import IPRADerivations.Algebra.FiniteSeries.PowerPrefix

/-! # The entries of a truncated power and evaluation do not depend on the length

A jet of length `N` is a truncated series. The entry of index `i < N` of a
power `A^m`, of a Taylor sum `Σ_{k<m} c_k A^k` and of an evaluation `E(A)` is
the same at every truncation length above `i`: the product reads only the
entries of index at most `i` of its factors.

`jet_power_length`, `taylor_at_length` and `eval_jet_length` state this as
agreement through `j` of the jets computed at two lengths `N, M > j`. The
existing prefix lemmas (`jet_power_same_through`, `eval_jet_same_through`)
compare two arguments at one length; these compare two lengths at one argument.
Together they restrict an identity between evaluations to a shorter length. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def agreeBelow (A B N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
omit [Coefficients] in
ipra_subst agreeBelow [subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem through_of_agree {A B j : PTm n}
    (h : Γ ⊢[PRAAx] agreeBelow A B (succ j)) :
    Γ ⊢[PRAAx] sameThrough A B j := by
  unfold sameThrough
  ipra_enter [hi]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hi)

omit [Coefficients] in
private theorem agree_at {A B N i : PTm n} (h : Γ ⊢[PRAAx] agreeBelow A B N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  ipra_elim h at i with [hi] using [agreeBelow,subst_entry]

omit [Coefficients] in
private theorem through_refl (A j : PTm n) : Γ ⊢[PRAAx] sameThrough A A j := by
  unfold sameThrough
  ipra_enter [_hi]
  exact .eqRefl _

omit [Coefficients] in
private theorem through_entries {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] sameThrough A B j) (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ i)) ⟶
      inst2 jetEntry (var 0) (Syn.shift A) ≐ inst2 jetEntry (var 0) (Syn.shift B)) := by
  ipra_enter [hl] with [h,hi] using [subst_sameThrough]
  exact (jet_entry _ _).eqTrans
    ((same_through_at h (le_trans (Common.le_of_lt_succ hl) hi)).eqTrans (jet_entry _ _).eqSymm)

private theorem power_length_succ (q F R S N M A j m : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (ih : Γ ⊢[PRAAx] agreeBelow (jetPower q F R S N A m) (jetPower q F R S M A m) (succ j)) :
    Γ ⊢[PRAAx] agreeBelow (jetPower q F R S N A (succ m)) (jetPower q F R S M A (succ m)) (succ j) := by
  unfold agreeBelow
  ipra_enter [hi] with [hN,hM,ih] using [subst_agreeBelow,subst_jetPower]
  have bound := Common.le_of_lt_succ hi
  refine (jet_power_succ_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt bound hN)).eqTrans (Prf.eqTrans ?_
    (jet_power_succ_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt bound hM)).eqSymm)
  exact cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (through_entries (through_of_agree ih) bound) (through_entries (through_refl _ _) bound)

/-- The entries of index at most `j` of a power are the same at every length above `j`. -/
theorem jet_power_length (q F R S N M A j m : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (jetPower q F R S N A m) (jetPower q F R S M A m) j := by
  apply through_of_agree
  ipra_binduct m using [subst_agreeBelow,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_agreeBelow]
    unfold agreeBelow
    ipra_enter [hi] with [hN,hM] using [subst_jetUnit]
    have bound := Common.le_of_lt_succ hi
    exact (sequence_decode constantBody (lt_of_le_of_lt bound hN)).eqTrans
      (sequence_decode constantBody (lt_of_le_of_lt bound hM)).eqSymm
  · ipra_step [ih] with [hN,hM] using [subst_agreeBelow,subst_jetPower]
    exact power_length_succ _ _ _ _ _ _ _ _ _ hN hM ih

private theorem taylor_length_succ (f : PTm 2) (q F R S N M m A H j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (ih : Γ ⊢[PRAAx] agreeBelow (taylorAt f q F R S N m A H) (taylorAt f q F R S M m A H) (succ j)) :
    Γ ⊢[PRAAx] agreeBelow (taylorAt f q F R S N (succ m) A H)
      (taylorAt f q F R S M (succ m) A H) (succ j) := by
  unfold agreeBelow
  ipra_enter [hi] with [hN,hM,ih] using [subst_agreeBelow,subst_taylorAt]
  have bound := Common.le_of_lt_succ hi
  have liveN := lt_of_le_of_lt bound hN
  have liveM := lt_of_le_of_lt bound hM
  refine (entry_congr (taylor_at_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (entry_congr (taylor_at_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
  refine (jet_add_at _ _ _ _ _ _ liveN).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ liveM).eqSymm)
  refine sum_congr _ _ (agree_at ih hi) ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ liveN).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ liveM).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (same_through_at (jet_power_length _ _ _ _ _ _ _ _ _ hN hM) bound)

/-- The entries of index at most `j` of a Taylor sum are the same at every length above `j`. -/
theorem taylor_at_length (f : PTm 2) (q F R S N M m A H j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (taylorAt f q F R S N m A H) (taylorAt f q F R S M m A H) j := by
  apply through_of_agree
  ipra_binduct m using [subst_agreeBelow,subst_taylorAt]
  · unfold agreeBelow
    ipra_enter [hi] with [hN,hM] using [subst_taylorAt]
    have bound := Common.le_of_lt_succ hi
    refine (entry_congr (taylor_at_zero f _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
      (entry_congr (taylor_at_zero f _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
    exact (jet_zero_at _ _ _ _ (lt_of_le_of_lt bound hN)).eqTrans
      (jet_zero_at _ _ _ _ (lt_of_le_of_lt bound hM)).eqSymm
  · ipra_step [ih] with [hN,hM] using [subst_agreeBelow,subst_taylorAt]
    exact taylor_length_succ f _ _ _ _ _ _ _ _ _ _ hN hM ih

/-- The entries of index at most `j` of an evaluation `E(Z)` are the same at every length above `j`. -/
theorem eval_jet_length (q F R S d N M Z E j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S d N Z E) (evalJet q F R S d M Z E) j :=
  taylor_at_length jetEntry q F R S N M (succ d) Z E j hN hM

/-- Restriction of an evaluation to a shorter length and an argument that agrees through `j`. -/
theorem eval_jet_restrict (q F R S d N M Z Z' E j : PTm n)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift j) ⟶
      entry (Syn.shift (evalJet q F R S d N Z E)) (var 0) ≐
        entry (Syn.shift (evalJet q F R S d M Z' E)) (var 0)) := by
  have one := eval_jet_length q F R S d N M Z E j hN hM
  have two := eval_jet_same_through q F R S d M Z Z' E j hM same
  ipra_enter [hi] with [one,two] using [subst_sameThrough,subst_evalJet]
  exact (same_through_at one hi).eqTrans (same_through_at two hi)

#print axioms jet_power_length
#print axioms taylor_at_length
#print axioms eval_jet_length
#print axioms eval_jet_restrict

end LeanProofs.IPRA.Algebra.FiniteSeries
