import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueDot
import IPRADerivations.Foundations.PowerDigit
import IPRADerivations.Foundations.RadixUniqueness

/-! # The coordinate pairing separates packed vectors

Testing on the single power q^j reads the j-th coordinate exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (power_digit digitBody digit_body_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_lt {q j k : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (pw q j) (pw q k) := by
  have pos := le_trans Common.one_le_two hq
  have step := Order.mul_lt_mul_left (pw_one_le pos j) hq
  exact lt_of_lt_of_le (lt_congr (Common.mul_one_right _) (pw_succ q j).eqSymm step)
    (pw_le_pw_exp pos hj)

theorem dot_basis (v : PTm n) {q j k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] dot q k (pw q j) v ≐ digit q v j := by
  refine Prf.eqTrans ?_ ((sum_delta digitBody hj).eqTrans (digit_body_at q v j))
  unfold dot LeanProofs.IPRA.Foundations.RuntimePermutationWords.data
  apply sum_congr_bounded
  ipra_enter [_hi] with [hq]
  rw [inst2_dB]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_inst2]
  refine (product_at _ _ _ _).eqTrans (congrMul ?_ (digit_body_at _ _ _).eqSymm)
  exact (power_digit _ _ _ hq).eqTrans (congrMonus (.eqRefl _) (add_comm _ _))

private def annihilates (q k v : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    rem (dot (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift v)) (Syn.shift q) ≐ zero)

ipra_subst annihilates [Syn.shift_subst,Syn.subst_shift]

private theorem annihilates_at {q k v i : PTm n}
    (h : Γ ⊢[PRAAx] annihilates q k v) (hi : Γ ⊢[PRAAx] lt i (pw q k)) :
    Γ ⊢[PRAAx] rem (dot q k i v) q ≐ zero := by
  ipra_elim h at i with [hi] using [annihilates,subst_dot,pw]

theorem dot_separates {q k v : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hv : Γ ⊢[PRAAx] lt v (pw q k))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
      rem (dot (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift v)) (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] v ≐ zero := by
  have pos := le_trans Common.one_le_two hq
  change Γ ⊢[PRAAx] annihilates q k v at h
  have d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      digit (Syn.shift q) (Syn.shift v) (var 0) ≐ zero) := by
    ipra_enter [hj] with [hq,h] using [subst_digit,subst_annihilates]
    have e := dot_basis (Syn.shift v) hq hj
    refine (Division.rem_idempotent (Common.pos_of_two_le hq)).eqSymm.eqTrans ?_
    refine (congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans ?_
    exact annihilates_at h (basis_lt hq hj)
  refine eq_of_digits q k v zero pos hv (pw_one_le pos k) ?_
  refine (d.allOpen.wk.impE Prf.hyp0).eqTrans ?_
  unfold LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit
  simp only [Syn.shift,PTm.subst_zero]
  ipra_rw [quo_zero,rem_zero]

#print axioms dot_basis
#print axioms dot_separates

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
