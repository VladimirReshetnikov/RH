import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Leading terms of products and powers at finite precision

For factors vanishing below a and b, only the pair (a,b) can
contribute to degree a+b. Iterating this observation retains the
coefficient in degree a*m whenever that index is in range. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_leading (q F R S N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (hB : Γ ⊢[PRAAx] jetVanish q F N B b) (hi : Γ ⊢[PRAAx] lt (a+b) N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) (a+b) ≐
      coeffMul q F R S (entry A a) (entry B b) := by
  refine (jet_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ a hq (Common.lt_succ_of_le (le_add_right _ _)) ?_).eqTrans ?_
  · ipra_enter [hj,miss] with [hA,hB,hi] using [subst_crossData,subst_jetVanish]
    ipra_scope j sh Δ shifting [a,b]
    have bound := Common.le_of_lt_succ hj
    refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
    ipra_cases (lt_or_le j a') as [early,late] with [hA,hB,hi,bound,miss]
    · have z := jet_vanish_at _ _ _ _ _ _ hA (lt_of_le_of_lt bound hi) early
      exact (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    ipra_cases (lt_or_le (monus (a'+b') j) b') as [low,bad] with [hB,hi,bound,miss,late]
    · have z := jet_vanish_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self _ _) hi) low
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
    have upper := le_of_add_le_add_right (le_congr (.eqRefl _) (eq_add_of_le bound).eqSymm
      (Common.add_le_add (le_refl j) bad))
    exact .botE _ (miss.impE (le_antisymm late upper))
  · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
    refine sum_congr _ _ (.eqRefl _) ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    exact mul_pair_congr _ _ _ _ (jet_entry _ _)
      ((jet_entry _ _).eqTrans (entry_congr (.eqRefl _) (add_monus' _ _)))

theorem jet_power_leading (q F R S N Z a m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N Z a)
    (hi : Γ ⊢[PRAAx] lt (a*m) N) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N Z m) (a*m) ≐ coeffPower q F R S (entry Z a) m := by
  ipra_induct_upto m using [subst_entry,subst_jetPower,subst_coeffPower]
  · have hn := lt_of_le_of_lt (zero_le _) hi
    refine (entry_congr (jet_power_zero _ _ _ _ _ _) (mul_zero _)).eqTrans ?_
    exact (jet_unit_at_zero _ _ _ _ _ hn).eqTrans (coeff_power_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,less] with [hq,low,hi] using [subst_entry,subst_jetPower,subst_coeffPower,subst_jetVanish]
    ipra_scope i sh Δ shifting [q,F,R,S,N,Z,a]
    have bound := lt_of_le_of_lt (mul_le_mul_left a' less) hi
    have pow := jet_vanish_power q' F' R' S' N' Z' a' i low
    refine (entry_congr (jet_power_succ _ _ _ _ _ _ _) (mul_succ _ _)).eqTrans ?_
    refine (jet_mul_leading _ _ _ _ _ _ _ _ _ hq pow low (lt_congr (mul_succ _ _) (.eqRefl _) bound)).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm

theorem jet_power_linear_lead (q F R S N Z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (tan : Γ ⊢[PRAAx] entry Z one ≐ coeffUnit q F R S) (hi : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N Z m) m ≐ coeffUnit q F R S := by
  have live := lt_congr (one_mul m).eqSymm (.eqRefl _) hi
  refine (entry_congr (.eqRefl _) (one_mul m).eqSymm).eqTrans ?_
  refine (jet_power_leading _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) low live).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ tan (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)

#print axioms jet_mul_leading
#print axioms jet_power_leading
#print axioms jet_power_linear_lead

end LeanProofs.IPRA.Algebra.FiniteSeries
