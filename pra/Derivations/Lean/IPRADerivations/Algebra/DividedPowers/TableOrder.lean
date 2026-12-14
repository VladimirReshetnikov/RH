import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Orders of vanishing of divided-power products

Below the sum of the orders, every splitting of the derivative
index gives a vanishing factor. The binomial weights preserve zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_vanish_mul (q F R S N A B a b : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b) :
    Γ ⊢[PRAAx] jetVanish q F N (tableMul q F R S N A B) (a+b) := by
  unfold jetVanish
  ipra_enter [hm,hd] with [hA,hB] using [subst_jetVanish,subst_tableMul]
  ipra_scope m sh Δ shifting [a,b]
  refine (table_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hA,hB,hm,hd] using [subst_jetVanish,subst_crossData]
  ipra_scope i sh' Δ' shifting [m,a',b']
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _)
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  have le := Common.le_of_lt_succ hi
  ipra_cases (lt_or_le i a'') as [early,late] with [hA,hB,hm,hd,le]
  · have left := jet_vanish_at _ _ _ _ _ _ hA (lt_of_le_of_lt le hm) early
    exact (mul_pair_congr _ _ _ _ left (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  ipra_cases (lt_or_le (monus m' i) b'') as [low,bad] with [le,late,hd,hB,hm]
  · have right := jet_vanish_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self m' i) hm) low
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (empty_product _ _ _ _ _)
  exact le_lt_absurd _ (le_congr (.eqRefl _) (eq_add_of_le le).eqSymm (add_le_add₂ late bad)) hd

theorem table_vanish_full (q F R S N A B : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one)
    (hB : Γ ⊢[PRAAx] jetVanish q F N B (pred N)) :
    Γ ⊢[PRAAx] tableMul q F R S N A B ≐ jetZero q F N := by
  have vanish := table_vanish_mul q F R S N A B _ _ hA hB
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [vanish] using [subst_tableMul,subst_jetVanish,subst_jetZero]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have bound := pos.eqTrans ((succ_eq_add_one _).eqTrans (add_comm _ _))
  exact (jet_vanish_at _ _ _ _ _ _ vanish hi (le_congr (.eqRefl _) bound hi)).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

#print axioms table_vanish_mul
#print axioms table_vanish_full

end LeanProofs.IPRA.Algebra.DividedPowers
