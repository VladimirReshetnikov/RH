import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Orders of vanishing in a truncated product -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetVanish (q F N A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift d) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst jetVanish [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffZero]

theorem jet_vanish_at (q F N A d i : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A d)
    (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hA at i with [hi,hd] using [jetVanish,subst_entry,subst_coeffZero]

private theorem vanishing_pair (q F R S N A B a b m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b)
    (hm : Γ ⊢[PRAAx] lt m N) (hd : Γ ⊢[PRAAx] lt m (a+b)) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry A i) (entry B (monus m i)) ≐ coeffZero q F := by
  ipra_cases (lt_or_le i a) as [early,late] with [hA,hB,hm,hd,hi]
  · have left := jet_vanish_at _ _ _ _ _ _ hA (lt_of_le_of_lt hi hm) early
    exact (mul_pair_congr _ _ _ _ left (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  ipra_cases (lt_or_le (monus m i) b) as [low,bad] with [hi,late,hd,hB,hm]
  · have right := jet_vanish_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self m i) hm) low
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (empty_product _ _ _ _ _)
  exact le_lt_absurd _ (le_congr (.eqRefl _) (eq_add_of_le hi).eqSymm (add_le_add₂ late bad)) hd

theorem jet_vanish_mul (q F R S N A B a b : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b) :
    Γ ⊢[PRAAx] jetVanish q F N (jetMul q F R S N A B) (a+b) := by
  unfold jetVanish
  ipra_enter [hm,hd] with [hA,hB] using [subst_jetVanish,subst_jetMul]
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hA,hB,hm,hd] using [subst_jetVanish,subst_crossData]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  exact vanishing_pair _ _ _ _ _ _ _ _ _ _ _ hA hB hm hd (Common.le_of_lt_succ hi)

#print axioms jet_vanish_at
#print axioms jet_vanish_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
