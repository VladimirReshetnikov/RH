import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Foundations.NaturalHistogram
import IPRADerivations.Core.SumTactics

/-! # Expand a histogram to a coded list

For each i below N emit exactly the prescribed number of copies
of i. A sum over the output equals the dot product of the input
counts with the summand. This also verifies all individual counts
and the range of the emitted entries, including empty lists. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.Foundations.HistogramExpansion

open_ipra
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open SequenceComposition (length subst_length empty empty_length subst_empty append subst_append
  append_length append_left append_right)
open SequenceEvaluation (applyEntry apply_entry_at)
open NaturalGram (dot subst_dot terms_at)
open NaturalHistogram (delta_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def overList (g : PTm 2) (V x : PTm n) :=
  ap2 (sumF (applyEntry g)) (length V) (pairT V x)
ipra_subst overList [subst_length]

theorem over_append (g : PTm 2) (V W x : PTm n) :
    Γ ⊢[PRAAx] overList g (append V W) x ≐ overList g V x + overList g W x := by
  unfold overList
  ipra_rw [append_length]
  refine (sum_split _ _ _ _).eqTrans (congrAdd ?_ ?_)
  · apply sum_congr_bounded
    ipra_enter [hi] using [subst_length,subst_append]
    ipra_rw [apply_entry_at,apply_entry_at,append_left hi] using [subst_inst2]
  · apply sum_congr_bounded
    ipra_enter [hi] using [subst_length,subst_append]
    ipra_rw [inst2_offB_pair,apply_entry_at,apply_entry_at,append_right hi] using [subst_inst2]

def copies (v r : PTm n) := sequence (var 1) r v
ipra_subst copies [subst_sequence]

theorem copies_at (v r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (copies v r) i ≐ v := by
  refine (sequence_decode (var 1) hi).eqTrans ?_
  exact .eqRefl _

theorem over_copies (g : PTm 2) (v r x : PTm n) :
    Γ ⊢[PRAAx] overList g (copies v r) x ≐ r*inst2 g v x := by
  have size : Γ ⊢[PRAAx] length (copies v r) ≐ r := sequence_length _ _ _
  unfold overList
  ipra_rw [size]
  apply SumTactics.sum_const_of
  ipra_enter [hi] using [subst_copies,subst_inst2]
  exact (apply_entry_at _ _ _ _).eqTrans (congrInst2 g (copies_at _ _ _ hi) (.eqRefl _))

private def step : PTm 3 := append (var 1) (copies (var 0) (entry (var 2) (var 0)))

def expand (K N : PTm n) := ap2 (rec2 empty step) N K
ipra_subst expand

theorem expand_zero (K : PTm n) : Γ ⊢[PRAAx] expand K zero ≐ empty := by
  simpa only [expand,subst_empty] using rec2_zero (Γ := Γ) empty step K

theorem expand_succ (K N : PTm n) :
    Γ ⊢[PRAAx] expand K (succ N) ≐ append (expand K N) (copies N (entry K N)) := by
  refine (rec2_succ empty step N K).eqTrans ?_
  ipra_eval [step,subst_append,subst_copies,subst_entry]

def values : PTm 2 := entry (var 1) (var 0)

theorem values_at (K i : PTm n) : Γ ⊢[PRAAx] inst2 values i K ≐ entry K i := by
  ipra_eval [values,subst_entry]

theorem expand_sum (g : PTm 2) (K N x : PTm n) :
    Γ ⊢[PRAAx] overList g (expand K N) x ≐ dot values g N K x := by
  ipra_induct N using [subst_expand,subst_overList,subst_dot]
  · ipra_rw [expand_zero] using [subst_overList]
    unfold overList dot
    ipra_rw [empty_length,sum_zero,sum_zero]
  · ipra_step [ih] using [subst_expand,subst_overList,subst_dot]
    ipra_rw [expand_succ,over_append,over_copies,ih] using [subst_overList]
    unfold dot
    ipra_rw [sum_succ',terms_at,values_at]

def test : PTm 2 := eqb (var 1) (var 0)
theorem test_at (i h : PTm n) : Γ ⊢[PRAAx] inst2 test i h ≐ eqb h i := by
  ipra_eval [test,subst_eqb]

theorem expand_count (K N h : PTm n) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] overList test (expand K N) h ≐ entry K h := by
  refine (expand_sum _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((sum_delta values (x := K) hh).eqTrans (values_at _ _)))
  apply sum_congr_bounded
  ipra_enter [_hi]
  ipra_rw [terms_at,test_at,delta_at,mul_comm]

private def bad : PTm 2 := monus (succ (var 0)) (var 1)

private theorem bad_at (i N : PTm n) :
    Γ ⊢[PRAAx] inst2 bad i N ≐ monus (succ i) N := by
  ipra_eval [bad]

theorem expand_lt (K N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (expand K N))) :
    Γ ⊢[PRAAx] lt (entry (expand K N) i) N := by
  have total : Γ ⊢[PRAAx] overList bad (expand K N) N ≐ zero := by
    refine (expand_sum _ _ _ _).eqTrans ?_
    apply sum_zero_of_bounded
    ipra_enter [hj]
    exact (terms_at _ _ _ _ _).eqTrans (mul_eq_zero_of_right ((bad_at _ _).eqTrans hj))
  have bound := term_le_sum (applyEntry bad) (x := pairT (expand K N) N) hi
  exact le_antisymm (le_congr ((apply_entry_at _ _ _ _).eqTrans (bad_at _ _)) total bound) (zero_le _)

#print axioms over_append
#print axioms over_copies
#print axioms expand_sum
#print axioms expand_count
#print axioms expand_lt

end LeanProofs.IPRA.Foundations.HistogramExpansion
