import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePowerAction
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport
import IPRADerivations.Foundations.BlockDigit
import IPRADerivations.Foundations.RadixInsert
import IPRADerivations.Core.Tactic
import IPRADerivations.Core.Chain

/-! # Factoring a tuple at one tensor coordinate

The prefix has length j. In the radix word, the distinguished rank i
therefore occupies position f − (j + 1) from the low end. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_prefix digit_quotient)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds_at)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q d f j k r i u v h w : PTm n}

def slotWord (M k r i u : PTm n) := (r*M+i)*pw M k+u

ipra_subst slotWord [pw]

theorem slotWord_lt (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw M j)) (hi : Γ ⊢[PRAAx] lt i M)
    (hu : Γ ⊢[PRAAx] lt u (pw M (monus f (succ j)))) :
    Γ ⊢[PRAAx] lt (slotWord M (monus f (succ j)) r i u) (pw M f) := by
  refine lt_congr (.eqRefl _) (Prf.eqSymm ?_) (Order.mul_add_lt_mul (Order.mul_add_lt_mul hr hi) hu)
  exact ipra_chain [congrAp2 powF (eq_add_of_le hj) (.eqRefl M),pw_add M (succ j) _,
    congrMul (pw_succ M j) (.eqRefl _)]

theorem slotWord_low (r i : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hu : Γ ⊢[PRAAx] lt u (pw M k)) (hv : Γ ⊢[PRAAx] lt v k) :
    Γ ⊢[PRAAx] digit M (slotWord M k r i u) v ≐ digit M u v := by
  refine (digit_prefix _ hm hv).eqSymm.eqTrans ?_
  have e := (BlockSum.qr_block (i := r*M+i) (Common.pos_of_one_le (pw_one_le hm k)) hu).andE₂
  unfold slotWord
  ipra_rw [e] using [subst_digit]

theorem slotWord_mark (r : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i M) (hu : Γ ⊢[PRAAx] lt u (pw M k)) :
    Γ ⊢[PRAAx] digit M (slotWord M k r i u) k ≐ i :=
  (congrAp2 remF (BlockSum.qr_block (i := r*M+i) (Common.pos_of_one_le (pw_one_le hm k)) hu).andE₁
    (.eqRefl M)).eqTrans (BlockSum.qr_block (i := r) (Common.pos_of_one_le hm) hi).andE₂

theorem slotWord_high (r v : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i M) (hu : Γ ⊢[PRAAx] lt u (pw M k)) :
    Γ ⊢[PRAAx] digit M (slotWord M k r i u) (succ k + v) ≐ digit M r v := by
  have bound := lt_congr (.eqRefl _) ((mul_comm M (pw M k)).eqTrans (pw_succ M k).eqSymm)
    (Order.mul_add_lt_mul hi hu)
  have e : Γ ⊢[PRAAx] slotWord M k r i u ≐ r * pw M (succ k) + (i * pw M k + u) := by
    unfold slotWord
    ipra_rw [pw_succ]
    ipra_ring
  refine (digit_quotient _ _ _ hm).eqSymm.eqTrans ?_
  ipra_rw [e,(BlockSum.qr_block (i := r) (Common.pos_of_one_le (pw_one_le hm (succ k))) bound).andE₁]
    using [subst_digit]

private theorem move_slot_digit (k r v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i (total q d one)) (hh : Γ ⊢[PRAAx] lt h (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) k))
    (prod : Γ ⊢[PRAAx] move false q d one i h ≐ w) :
    let M := total q d one
    let read (a b c : PTm n) := digit M (slotWord M k a b c) v
    Γ ⊢[PRAAx] move false q d one (read zero i zero) (read r h u) ≐ read r w u := by
  dsimp only
  have hm := total_pos d one hq
  have hz := pw_one_le hm k
  have hw := lt_congr prod (.eqRefl _) (move_lt false hq hi hh)
  ipra_cases lt_or_le v k as [low,rest] with [hq,hm,hz,hi,hh,hu,hw,prod]
  · ipra_rw [slotWord_low zero i hm hz low,slotWord_low r h hm hu low,
      slotWord_low r w hm hu low,digit_zero] using [subst_move]
    exact (move_units hq (rank_digit_lt d u v hq)).andE₁
  ipra_cases lt_or_eq_of_le rest as [high,mark] with [hq,hm,hz,hi,hh,hu,hw,prod]
  · let z := monus v (succ k)
    ipra_rw [eq_add_of_le high,slotWord_high zero z hm hi hz,slotWord_high r z hm hh hu,
      slotWord_high r z hm hw hu,digit_zero] using [subst_move,subst_digit]
    exact (move_units hq (rank_digit_lt d r z hq)).andE₁
  ipra_rw [mark.eqSymm,slotWord_mark zero hm hi hz,slotWord_mark r hm hh hu,
    slotWord_mark r hm hw hu] using [subst_move,subst_digit]
  exact prod

def slotRank (q d f j r i u : PTm n) :=
  inst2 ofPower (slotWord (total q d one) (monus f (succ j)) r i u) (args q d f)

ipra_subst slotRank [subst_inst2,subst_slotWord,subst_total,PTm.subst_monus,subst_args]

theorem slotRank_lt (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (total q d one) j)) (hi : Γ ⊢[PRAAx] lt i (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) (monus f (succ j)))) :
    Γ ⊢[PRAAx] lt (slotRank q d f j r i u) (total q d f) :=
  (embeds_at (embeds_tuples d f hq) (slotWord_lt hj hr hi hu)).andE₁

theorem slotRank_mul (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (total q d one) j)) (hi : Γ ⊢[PRAAx] lt i (total q d one))
    (hh : Γ ⊢[PRAAx] lt h (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) (monus f (succ j)))) :
    Γ ⊢[PRAAx] move false q d f (slotRank q d f j zero i zero) (slotRank q d f j r h u) ≐
      slotRank q d f j r (move false q d one i h) u := by
  have hm := total_pos d one hq
  have a := embeds_at (embeds_tuples d f hq)
    (slotWord_lt hj (pw_one_le hm j) hi (pw_one_le hm (monus f (succ j))))
  have b := embeds_at (embeds_tuples d f hq) (slotWord_lt hj hr hh hu)
  have c := slotWord_lt hj hr (move_lt false hq hi hh) hu
  have m := move_lt false hq a.andE₁ b.andE₁
  unfold slotRank
  refine (embeds_at (embeds_power d f hq) m).andE₂.eqSymm.eqTrans (congrInst2 _ ?_ (.eqRefl _))
  refine digit_ext hm (toPower_lt hq m) c ?_
  ipra_enter [hv] with [hq,hi,hh,hu,a,b] using [subst_digit,subst_total,subst_inst2,subst_args,
    subst_move,subst_slotWord,PTm.subst_monus,pw]
  refine (toPower_move false hq a.andE₁ b.andE₁ hv).eqTrans ?_
  ipra_rw [a.andE₂,b.andE₂] using [subst_move,subst_digit]
  exact move_slot_digit _ _ _ hq hi hh hu (.eqRefl _)

theorem slotRank_product (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (total q d one) j)) (hi : Γ ⊢[PRAAx] lt i (total q d one))
    (hu : Γ ⊢[PRAAx] lt u (pw (total q d one) (monus f (succ j)))) :
    Γ ⊢[PRAAx] move false q d f (slotRank q d f j zero i zero) (slotRank q d f j r zero u) ≐
      slotRank q d f j r i u := by
  have e := slotRank_mul hq hj hr hi (total_pos d one hq) hu
  ipra_rw [(move_units hq hi).andE₂] at e using [subst_slotRank]
  exact e

#print axioms slotWord_low
#print axioms slotWord_mark
#print axioms slotWord_high
#print axioms slotRank_lt
#print axioms slotRank_mul
#print axioms slotRank_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
