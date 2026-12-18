import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidateAction

/-! # Reading a candidate after a new coefficient has been appended

The old columns are unchanged and the last column reads the entire
new coefficient as one digit in radix p^d. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_prefix)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_lt rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d j i a k r : PTm n}

theorem extended_lt (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lt (extended p m d j a i) (candidates p m d (succ j)) := by
  have e : Γ ⊢[PRAAx] candidates p m d (succ j) ≐ pw p d * candidates p m d j :=
    (congrMul (.eqRefl _) (pw_succ _ _)).eqTrans
      ((IPRA.mul_assoc _ _ _).eqSymm.eqTrans (IPRA.mul_comm _ _))
  exact lt_congr (.eqRefl _) e.eqSymm (pair_lt ha hi)

theorem extended_low (a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) (hk : Γ ⊢[PRAAx] lt k (m+j)) :
    Γ ⊢[PRAAx] digit (pw p d) (extended p m d j a i) k ≐ digit (pw p d) i k := by
  have e := candidates_eq (Γ := Γ) p m d j
  have h := pw_one_le hp d
  have r := (congrAp2 remF (congrAdd (congrMul (.eqRefl a) e) (.eqRefl i)) (.eqRefl _)).eqTrans
    (pair_snd (Common.pos_of_one_le (pw_one_le h (m+j))) (candidate_lt hi))
  exact (digit_prefix _ h hk).eqSymm.eqTrans (by ipra_rw [r] using [subst_digit])

theorem extended_last (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] digit (pw p d) (extended p m d j a i) (m+j) ≐ a := by
  have e := candidates_eq (Γ := Γ) p m d j
  have h := pw_one_le hp d
  have r := (congrAp2 quoF (congrAdd (congrMul (.eqRefl a) e) (.eqRefl i)) (.eqRefl _)).eqTrans
    (pair_fst (Common.pos_of_one_le (pw_one_le h (m+j))) (candidate_lt hi))
  exact (congrAp2 remF r (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le h) ha)

theorem entry_extended (a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) (hr : Γ ⊢[PRAAx] lt r d)
    (hk : Γ ⊢[PRAAx] lt k (m+j)) :
    Γ ⊢[PRAAx] entry p d (extended p m d j a i) r k ≐ entry p d i r k := by
  refine (entry_digit _ _ hp hr).eqTrans (Prf.eqTrans ?_ (entry_digit _ _ hp hr).eqSymm)
  ipra_rw [extended_low a hp hi hk] using [subst_digit]

#print axioms extended_lt
#print axioms extended_low
#print axioms extended_last
#print axioms entry_extended

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
