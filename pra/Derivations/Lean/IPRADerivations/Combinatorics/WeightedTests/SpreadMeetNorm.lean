import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentWitness
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentMeet

/-! # Lower bounds for the product of moduli at intersecting frames

Count the two directions independently. A full assignment gives one
intersection per place, on the side selected by its digit. The meet
test can use a larger coordinate box than the assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B : PTm 2} {q d M L f s j z x : PTm n}

def meetBody (A B : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  let v := sndT u
  let w := sndT v
  let read := fun F => meet F (fstT (var 1)) (fstT u) (fstT v) (fstT w) (var 0) (sndT w)
  read A + read B

def meetCount (A B : PTm 2) (q d L f s z : PTm n) :=
  ap2 (sumF (meetBody A B)) f (state q d L (pairT s z))

def meetNorm (A B C D : PTm 2) (q r d L R f s z w : PTm n) :=
  pw q (meetCount A B q d L f s z) * pw r (meetCount C D r d R f s w)

ipra_subst meetCount
ipra_subst meetNorm

theorem meetBody_at (A B : PTm 2) (q d L s j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (meetBody A B) j (state q d L (pairT s z)) ≐
      meet A q d L s j z + meet B q d L s j z := by
  ipra_eval [meetBody,state,subst_meet]

theorem meet_of_fixed_in {v : PTm n} (h : Γ ⊢[PRAAx] fixedValue A q d M s j z v)
    (cover : Γ ⊢[PRAAx] le M L) : Γ ⊢[PRAAx] le one (meet A q d L s j z) := by
  exact meet_of_fixed (v := v)
    (.andI h.andE₁ (.andI (lt_of_lt_of_le h.andE₂.andE₁ cover) h.andE₂.andE₂))

theorem count_of_full (hM : Γ ⊢[PRAAx] le one M) (cover : Γ ⊢[PRAAx] le M L)
    (full : Γ ⊢[PRAAx] size (radix M) f x ≐ f)
    (fix : Γ ⊢[PRAAx] inst2 (fixer (table A B)) s (pairT x (params (radix M) f (state q d M z))) ≐ one) :
    Γ ⊢[PRAAx] le f (meetCount A B q d L f s z) := by
  unfold meetCount
  apply le_sum_of_one_le
  ipra_enter [hj] with [hM,cover,full,fix] using
    [subst_state,subst_params,subst_radix,subst_size,subst_inst2]
  ipra_rw [meetBody_at]
  ipra_rcases witness_of_full hM full fix hj as left | right with [cover]
  · exact le_trans (meet_of_fixed_in left cover) (le_add_right _ _)
  · exact le_trans (meet_of_fixed_in right cover) (le_add_left _ _)

theorem norm_of_full (C D : PTm 2) (R w : PTm n) {r : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hM : Γ ⊢[PRAAx] le one M) (cover : Γ ⊢[PRAAx] le M L)
    (full : Γ ⊢[PRAAx] size (radix M) f x ≐ f)
    (fix : Γ ⊢[PRAAx] inst2 (fixer (table A B)) s (pairT x (params (radix M) f (state q d M z))) ≐ one) :
    Γ ⊢[PRAAx] le (pw q f) (meetNorm A B C D q r d L R f s z w) := by
  have h := pw_le_pw_exp hq (count_of_full hM cover full fix)
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul h (pw_one_le hr _))

#print axioms count_of_full
#print axioms norm_of_full

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
