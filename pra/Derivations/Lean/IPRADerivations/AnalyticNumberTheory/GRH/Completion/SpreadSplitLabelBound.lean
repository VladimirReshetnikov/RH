import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelImage

/-! Bound the number of distinct words in a list by
its length and count the words outside it. -/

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

def name (F : PTm 2) : PTm 2 :=
  let z := var 1
  let L := fstT (sndT z)
  rem (code F (fstT z) L (sndT (sndT z)) (var 0)) L

theorem name_at (F : PTm 2) (B L x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (name F) i (pairT B (pairT L x)) ≐ rem (code F B L x i) L := by
  ipra_eval [name,subst_code]

theorem bounded (F : PTm 2) (B L x : PTm n) (pos : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] Permutation.rangeAll (name F) L (pairT B (pairT L x)) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [pos]
  exact lt_congr (name_at _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le pos)).andE₂

theorem recover (F : PTm 2) (B L x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (size (listed F) B (pairT L x))) :
    let j := inst2 (name F) i (pairT B (pairT L x))
    Γ ⊢[PRAAx] size (listed F) (inst2 F j x) (pairT L x) ≐ i := by
  have r := read _ _ _ _ _ hi
  have e := (name_at (Γ := Γ) F B L x i).eqTrans
    (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt r.andE₁) r.andE₁).andE₂
  ipra_rw [e] using [subst_size,subst_inst2]
  exact r.andE₂

theorem image_le (F : PTm 2) (B L x : PTm n) :
    Γ ⊢[PRAAx] le (size (listed F) B (pairT L x)) L := by
  ipra_cases (lt_or_le L (size (listed F) B (pairT L x))) as [big,small]
  · have pos := (read F B L x zero (lt_of_le_of_lt (zero_le _) big)).andE₁
    ipra_obtain ⟨hi,hj,e⟩ := Pigeonhole.pigeonhole (bounded F B L x (lt_of_le_of_lt (zero_le _) pos))
    have j := lt_of_le_of_lt hj big
    have u := recover F B L x _ (lt_of_lt_of_le hi (le_of_lt j))
    have v := recover F B L x _ j
    ipra_rw [e] at u using [subst_size,subst_inst2]
    exact lt_irrefl _ _ (lt_congr (u.eqSymm.eqTrans v) (.eqRefl _) hi)
  · exact small

theorem remaining (F : PTm 2) (B L x : PTm n) :
    let A := size (opposite (listed F)) B (pairT L x)
    Γ ⊢[PRAAx] le A B ⋏ le B (A+L) := by
  have e := partition (Γ := Γ) (listed F) B (pairT L x)
  exact .andI (le_congr (.eqRefl _) e (le_add_right _ _))
    (le_congr e (.eqRefl _) (add_le_add_left _ (image_le F B L x)))

#print axioms recover
#print axioms image_le
#print axioms remaining

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
