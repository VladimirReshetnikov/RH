import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSlotProduct

/-! # Right multiplication at a marked tensor coordinate

Only the marked coordinate changes. At every other digit the
right operand is the identity rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds_at)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f j r i u h w : PTm n}

private theorem move_slot_digit_right (k r v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i (total q d one)) (hh : Γ ⊢[PRAAx] lt h (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) k))
    (prod : Γ ⊢[PRAAx] move false q d one i h ≐ w) :
    let M := total q d one
    let read (a b c : PTm n) := digit M (slotWord M k a b c) v
    Γ ⊢[PRAAx] move false q d one (read r i u) (read zero h zero) ≐ read r w u := by
  dsimp only
  have hm := total_pos d one hq
  have hz := pw_one_le hm k
  have hw := lt_congr prod (.eqRefl _) (move_lt false hq hi hh)
  ipra_cases lt_or_le v k as [low,rest] with [hq,hm,hz,hi,hh,hu,hw,prod]
  · ipra_rw [slotWord_low r i hm hu low,slotWord_low zero h hm hz low,
      slotWord_low r w hm hu low,digit_zero] using [subst_move]
    exact (move_units hq (rank_digit_lt d u v hq)).andE₂
  ipra_cases lt_or_eq_of_le rest as [high,mark] with [hq,hm,hz,hi,hh,hu,hw,prod]
  · let z := monus v (succ k)
    ipra_rw [eq_add_of_le high,slotWord_high r z hm hi hu,slotWord_high zero z hm hh hz,
      slotWord_high r z hm hw hu,digit_zero] using [subst_move,subst_digit]
    exact (move_units hq (rank_digit_lt d r z hq)).andE₂
  ipra_rw [mark.eqSymm,slotWord_mark r hm hi hu,slotWord_mark zero hm hh hz,
    slotWord_mark r hm hw hu] using [subst_move,subst_digit]
  exact prod

theorem slotRank_mul_right (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (total q d one) j)) (hi : Γ ⊢[PRAAx] lt i (total q d one))
    (hh : Γ ⊢[PRAAx] lt h (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) (monus f (succ j)))) :
    Γ ⊢[PRAAx] move false q d f (slotRank q d f j r i u) (slotRank q d f j zero h zero) ≐
      slotRank q d f j r (move false q d one i h) u := by
  have hm := total_pos d one hq
  have a := embeds_at (embeds_tuples d f hq) (slotWord_lt hj hr hi hu)
  have b := embeds_at (embeds_tuples d f hq)
    (slotWord_lt hj (pw_one_le hm j) hh (pw_one_le hm (monus f (succ j))))
  have c := slotWord_lt hj hr (move_lt false hq hi hh) hu
  have m := move_lt false hq a.andE₁ b.andE₁
  unfold slotRank
  refine (embeds_at (embeds_power d f hq) m).andE₂.eqSymm.eqTrans (congrInst2 _ ?_ (.eqRefl _))
  refine digit_ext hm (toPower_lt hq m) c ?_
  ipra_enter [hv] with [hq,hi,hh,hu,a,b] using [subst_digit,subst_total,subst_inst2,subst_args,
    subst_move,subst_slotWord,PTm.subst_monus,pw]
  refine (toPower_move false hq a.andE₁ b.andE₁ hv).eqTrans ?_
  ipra_rw [a.andE₂,b.andE₂] using [subst_move,subst_digit]
  exact move_slot_digit_right _ _ _ hq hi hh hu (.eqRefl _)

#print axioms slotRank_mul_right

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
