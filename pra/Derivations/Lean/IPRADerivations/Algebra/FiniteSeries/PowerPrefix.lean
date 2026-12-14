import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Foundations.SequencePrefix

/-! # How many input coefficients determine a power?

Agreement through j persists under every power. For arguments of
positive order and exponents at least two, the two outermost pairs
in degree j+1 vanish, so the powers agree there as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def equalBelow (A B N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
omit [Coefficients] in
ipra_subst equalBelow [subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem through_of_equal_below {A B j : PTm n}
    (h : Γ ⊢[PRAAx] equalBelow A B (succ j)) :
    Γ ⊢[PRAAx] sameThrough A B j := by
  unfold sameThrough
  ipra_enter [hi]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hi)

omit [Coefficients] in
private theorem through_jet_entry {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] sameThrough A B j) (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ i)) ⟶
      inst2 jetEntry (var 0) (Syn.shift A) ≐ inst2 jetEntry (var 0) (Syn.shift B)) := by
  ipra_enter [hl] with [h,hi] using [subst_sameThrough]
  exact (jet_entry _ _).eqTrans
    ((same_through_at h (le_trans (Common.le_of_lt_succ hl) hi)).eqTrans (jet_entry _ _).eqSymm)

private theorem power_below_succ (q F R S N A B j m : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (same : Γ ⊢[PRAAx] sameThrough A B j)
    (ih : Γ ⊢[PRAAx] equalBelow (jetPower q F R S N A m) (jetPower q F R S N B m) (succ j)) :
    Γ ⊢[PRAAx] equalBelow (jetPower q F R S N A (succ m)) (jetPower q F R S N B (succ m)) (succ j) := by
  unfold equalBelow
  ipra_enter [hi] with [hj,same,ih] using [subst_equalBelow,subst_jetPower,subst_sameThrough]
  have bound := Common.le_of_lt_succ hi
  have live := lt_of_le_of_lt bound hj
  refine (jet_power_succ_at _ _ _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_
    (jet_power_succ_at _ _ _ _ _ _ _ _ live).eqSymm)
  exact cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (through_jet_entry (through_of_equal_below ih) bound) (through_jet_entry same bound)

theorem jet_power_same_through (q F R S N A B j m : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetPower q F R S N A m) (jetPower q F R S N B m) j := by
  apply through_of_equal_below
  ipra_binduct m using [subst_equalBelow,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_equalBelow]
    unfold equalBelow
    ipra_enter [_hi]
    exact .eqRefl _
  · ipra_step [ih] with [hj,same] using [subst_equalBelow,subst_jetPower,subst_sameThrough]
    exact power_below_succ _ _ _ _ _ _ _ _ _ hj same ih

private theorem next_pair (q F R S N A B C D j i : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one) (hB : Γ ⊢[PRAAx] jetVanish q F N B one)
    (hj : Γ ⊢[PRAAx] lt (succ j) N) (hi : Γ ⊢[PRAAx] le i (succ j))
    (left : Γ ⊢[PRAAx] sameThrough A C j) (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] convolutionPair q F R S A B (succ j) i ≐
      convolutionPair q F R S C D (succ j) i := by
  have live := lt_of_le_of_lt (zero_le _) hj
  unfold convolutionPair
  ipra_cases (lt_or_eq_of_le hi) as [early,last] with [hA,hB,left,right,live]
  · ipra_cases (zero_or_succ i) as [z,pos] with [hA,left,right,early,live]
    · have a := jet_vanish_at _ _ _ _ _ _ hA live (le_refl _)
      have c := (same_through_at left (zero_le _)).eqSymm.eqTrans a
      ipra_rw [z,a,c,empty_left_product,empty_left_product] using [subst_entry,subst_coeffMul]
    · have bound := le_congr ((congrMonus (.eqRefl (succ j)) pos).eqTrans
        (succ_monus_succ _ _)).eqSymm (.eqRefl _) (Common.monus_le_self j (pred i))
      exact mul_pair_congr _ _ _ _ (same_through_at left (Common.le_of_lt_succ early))
        (same_through_at right bound)
  · have b := jet_vanish_at _ _ _ _ _ _ hB live (le_refl _)
    have d := (same_through_at right (zero_le _)).eqSymm.eqTrans b
    ipra_rw [last,monus_self,b,d,empty_product,empty_product] using [subst_entry,subst_coeffMul]

theorem jet_mul_next (q F R S N A B C D j : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one) (hB : Γ ⊢[PRAAx] jetVanish q F N B one)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (left : Γ ⊢[PRAAx] sameThrough A C j) (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) (succ j) ≐ entry (jetMul q F R S N C D) (succ j) := by
  refine (jet_mul_at _ _ _ _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hj).eqSymm)
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hA,hB,hj,left,right] using [subst_jetVanish,subst_sameThrough,subst_crossData]
  refine (convolution_pair_at _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm)
  exact next_pair _ _ _ _ _ _ _ _ _ _ _ hA hB hj (Common.le_of_lt_succ hi) left right

theorem jet_power_next (q F R S N A B j m : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one)
    (hj : Γ ⊢[PRAAx] lt (succ j) N) (hm : Γ ⊢[PRAAx] le two m)
    (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N A m) (succ j) ≐
      entry (jetPower q F R S N B m) (succ j) := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hm)
  have high : Γ ⊢[PRAAx] le one (pred m) :=
    Common.le_of_lt_succ (a := one) (le_congr (.eqRefl _) pos hm)
  have low := jet_vanish_power q F R S N A one (pred m) hA
  ipra_rw [one_mul] at low using [subst_jetVanish]
  have initial : Γ ⊢[PRAAx] jetVanish q F N (jetPower q F R S N A (pred m)) one := by
    unfold jetVanish
    ipra_enter [hi,small] with [low,high] using [subst_jetPower,subst_jetVanish]
    exact jet_vanish_at _ _ _ _ _ _ low hi (lt_of_lt_of_le small high)
  ipra_rw [pos,jet_power_succ,jet_power_succ] using [subst_entry,subst_jetPower]
  exact jet_mul_next _ _ _ _ _ _ _ _ _ _ initial hA hj
    (jet_power_same_through _ _ _ _ _ _ _ _ _ (le_of_lt hj) same) same

#print axioms jet_power_same_through
#print axioms jet_mul_next
#print axioms jet_power_next

end LeanProofs.IPRA.Algebra.FiniteSeries
