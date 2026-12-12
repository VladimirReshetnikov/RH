import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTupleInjective

/-! At most c^s allowed tuples fail to contain a
primitive member, where c counts all nonprimitive words.
The argument includes empty alphabets and empty tuples. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_digit packed_lt)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Tuples

def room (K : PTm 2) (s z : PTm n) := pw (other K z) s
def number (H K : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let z := sndT (var 1)
  rem (record H K s z (lost H K s z (var 0))) (room K s z)

ipra_subst room

theorem number_at (H K : PTm 2) (s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (number H K) i (pairT s z) ≐
      rem (record H K s z (lost H K s z i)) (room K s z) := by
  ipra_eval [number,subst_record,subst_lost,subst_room]

theorem bounded (H K : PTm 2) (s z : PTm n) (pos : Γ ⊢[PRAAx] le one (room K s z)) :
    Γ ⊢[PRAAx] Permutation.rangeAll (number H K) (room K s z) (pairT s z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [pos] using [subst_room]
  exact lt_congr (number_at _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le pos)).andE₂

theorem genuine (H K : PTm 2) (s z i : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z)) (hi : Γ ⊢[PRAAx] lt i (bad H K s z)) :
    Γ ⊢[PRAAx] inst2 (number H K) i (pairT s z) ≐ record H K s z (lost H K s z i) := by
  have h := packed_lt _ _ _ _ (fits _ _ _ _ _ pos (lost_at H K s z i hi).andE₁)
  exact (number_at _ _ _ _ _).eqTrans (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt h) h).andE₂

theorem count_bad (H K : PTm 2) (s z : PTm n) (pos : Γ ⊢[PRAAx] le one (base H z)) :
    Γ ⊢[PRAAx] le (bad H K s z) (room K s z) := by
  ipra_cases (lt_or_le (room K s z) (bad H K s z)) as [big,ok] with [pos]
  · have w := lost_at H K s z zero (lt_of_le_of_lt (zero_le _) big)
    have small := packed_lt _ _ _ _ (fits _ _ _ _ _ pos w.andE₁)
    ipra_obtain ⟨hi,hj,e⟩ := Pigeonhole.pigeonhole (bounded H K s z (lt_of_le_of_lt (zero_le _) small))
    have j := lt_of_le_of_lt hj big
    have i := lt_of_lt_of_le hi (le_of_lt j)
    have a := lost_at H K s z _ i
    have b := lost_at H K s z _ j
    have eq := (genuine _ _ _ _ _ pos i).eqSymm.eqTrans (e.eqTrans (genuine _ _ _ _ _ pos j))
    have h := injective _ _ _ _ _ _ pos a.andE₁ b.andE₁ eq
    have ij := a.andE₂.eqSymm.eqTrans ((congrAp2 (sumF (sgB (opposite (occurs H K)))) h
      (.eqRefl _)).eqTrans b.andE₂)
    exact lt_irrefl _ _ (lt_congr ij (.eqRefl _) hi)
  · exact ok

theorem cover (H K : PTm 2) (s z : PTm n) :
    Γ ⊢[PRAAx] le (pw (base H z) s) (good H K s z+pw (other K z) s) := by
  ipra_cases (lt_or_le zero (base H z)) as [pos,h]
  · exact le_congr ((add_comm _ _).eqTrans (partition (occurs H K) _ (pairT s z)))
      (.eqRefl _) (add_le_add_left _ (count_bad H K s z pos))
  · ipra_cases (zero_or_succ s) as [empty,nonempty] with [h]
    · ipra_rw [empty,pw_zero,pw_zero] using [subst_good]
      exact le_add_left _ _
    · have e := le_antisymm h (zero_le _)
      refine le_trans (b := zero) ?_ (zero_le _)
      ipra_rw [nonempty,pw_succ,e,mul_zero]
      exact le_refl _

#print axioms count_bad
#print axioms cover

end Tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
