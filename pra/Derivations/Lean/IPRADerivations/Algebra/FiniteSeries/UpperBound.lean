import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Upper degree bounds for truncated series

A bound b excludes every stored coefficient of degree at least b.
The product estimate only reads indices up to the output degree, so
no hypothesis on entries beyond the truncation length is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetBound (q F N A b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift b) (var 0) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst jetBound [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffZero]

theorem jet_bound_at (q F N A b i : PTm n) (hA : Γ ⊢[PRAAx] jetBound q F N A b)
    (hi : Γ ⊢[PRAAx] lt i N) (hb : Γ ⊢[PRAAx] le b i) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hA at i with [hi,hb] using [jetBound,subst_entry,subst_coeffZero]

theorem jet_bound_mono (q F N A b c : PTm n) (hA : Γ ⊢[PRAAx] jetBound q F N A b)
    (h : Γ ⊢[PRAAx] le b c) : Γ ⊢[PRAAx] jetBound q F N A c := by
  unfold jetBound
  ipra_enter [hi,hc] with [hA,h] using [subst_jetBound]
  exact jet_bound_at _ _ _ _ _ _ hA hi (le_trans h hc)

private theorem bounded_pair (q F R S N A B a b m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetBound q F N A a) (hB : Γ ⊢[PRAAx] jetBound q F N B b)
    (hm : Γ ⊢[PRAAx] lt m N) (hd : Γ ⊢[PRAAx] le (a+b) m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry A i) (entry B (monus m i)) ≐ coeffZero q F := by
  ipra_cases (lt_or_le i a) as [early,late] with [hA,hB,hm,hd,hi]
  · have high := le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _)
      (le_trans (add_le_add_right b (le_of_lt early)) (le_trans hd (Common.le_add_monus m i))))
    have right := jet_bound_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self m i) hm) high
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (empty_product _ _ _ _ _)
  · have left := jet_bound_at _ _ _ _ _ _ hA (lt_of_le_of_lt hi hm) late
    exact (mul_pair_congr _ _ _ _ left (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem jet_bound_mul (q F R S N A B a b : PTm n)
    (hA : Γ ⊢[PRAAx] jetBound q F N A a) (hB : Γ ⊢[PRAAx] jetBound q F N B b) :
    Γ ⊢[PRAAx] jetBound q F N (jetMul q F R S N A B) (a+b) := by
  unfold jetBound
  ipra_enter [hm,hd] with [hA,hB] using [subst_jetBound,subst_jetMul]
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hA,hB,hm,hd] using [subst_jetBound,subst_crossData]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  exact bounded_pair _ _ _ _ _ _ _ _ _ _ _ hA hB hm hd (Common.le_of_lt_succ hi)

theorem jet_bound_act (q F R S N X A b : PTm n) (hA : Γ ⊢[PRAAx] jetBound q F N A b) :
    Γ ⊢[PRAAx] jetBound q F N (jetAct q F R S N X A) b := by
  unfold jetBound
  ipra_enter [hi,hb] with [hA] using [subst_jetBound,subst_jetAct]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_bound_at _ _ _ _ _ _ hA hi hb)).eqTrans
    (empty_product _ _ _ _ _)

/-- The first power acts by the unit, so its upper bound holds even
when its code differs from the original input. -/
theorem jet_bound_square (q F R S N A a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (top : Γ ⊢[PRAAx] jetBound q F N A b) (small : Γ ⊢[PRAAx] le (b+b) (a+a+a)) :
    Γ ⊢[PRAAx] jetBound q F N (jetPower q F R S N A two) (a+a+a) := by
  refine jet_bound_mono _ _ _ _ _ _ ?_ small
  ipra_rw [jet_power_succ] using [subst_jetBound]
  refine jet_bound_mul _ _ _ _ _ _ _ _ _ ?_ top
  ipra_rw [jet_power_succ,jet_power_zero] using [subst_jetBound,subst_jetMul]
  unfold jetUnit
  ipra_rw [jet_const_mul q F R S N _ A hq] using [subst_jetBound]
  exact jet_bound_act _ _ _ _ _ _ _ _ top

#print axioms subst_jetBound
#print axioms jet_bound_at
#print axioms jet_bound_mono
#print axioms jet_bound_mul
#print axioms jet_bound_act
#print axioms jet_bound_square

end LeanProofs.IPRA.Algebra.FiniteSeries
