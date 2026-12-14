import IPRADerivations.Algebra.FiniteSeries.ModulusTail
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.UnitOrder
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # An exponent for jets with constant coefficient one

Raising to the modulus doubles the order of the tail. After t steps
one gets exactly the unit whenever the precision is at most 2^t.
The proof uses bounded induction and allows nonstandard precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_below_initial (q F R S N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] unitBelow q F R S N A one := by
  have norm := (jet_add_congr _ _ _ (.eqRefl _) fixed.eqSymm).eqTrans
    ((jet_zero_add_mul _ _ _ _ _ _ _ hq).eqTrans fixed)
  exact (jet_unit_tail _ _ _ _ _ _ init norm).andE₂

theorem jet_first_power (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A) :
    Γ ⊢[PRAAx] jetPower q F R S N A one ≐ A := by
  refine (jet_power_succ _ _ _ _ _ _ zero).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans fixed

variable [ModularCoefficients]

theorem unit_below_double (q F R S N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] le one a) (hA : Γ ⊢[PRAAx] unitBelow q F R S N A a) :
    Γ ⊢[PRAAx] unitBelow q F R S N (jetPower q F R S N A q) (a*two) := by
  have pos := le_trans Common.one_le_two hq
  refine unit_below_of_tail _ _ _ _ _ _ (modulusTail q F R S N (cutBelow q F N A a)) _
    pos ?_ ?_ (modulus_tail_vanish _ _ _ _ _ _ _ pos (cut_below_vanish _ _ _ _ _))
  · exact le_trans ha (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left a Common.one_le_two))
  · exact (jet_power_congr _ _ _ _ _ hA (.eqRefl _)).eqTrans
      (jet_modulus_expansion _ _ _ _ _ _ hq hF hR)

theorem jet_order_from_tail (q F R S N A a t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (ha : Γ ⊢[PRAAx] le one a) (init : Γ ⊢[PRAAx] unitBelow q F R S N A a) :
    Γ ⊢[PRAAx] unitBelow q F R S N (jetPower q F R S N A (pw q t)) (a * pw two t) := by
  ipra_binduct t using [subst_unitBelow,subst_jetPower,pw]
  · have pos := le_trans Common.one_le_two hq
    ipra_rw [pw_zero,pw_zero,Common.mul_one_right,jet_first_power _ _ _ _ _ _ pos hF fixed]
      using [subst_unitBelow,subst_jetPower]
    exact init
  · ipra_step [ih] with [hq,hF,hR,ha] using [subst_unitBelow,subst_jetPower,pw]
    ipra_rw [pw_succ,pw_succ,(mul_assoc _ _ _).eqSymm,(jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqSymm]
      using [subst_unitBelow,subst_jetPower]
    exact unit_below_double _ _ _ _ _ _ _ hq hF hR
      (Common.one_le_mul _ _ ha (pw_one_le Common.one_le_two _)) ih

theorem jet_order_at_modulus_power (q F R S N A t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] unitBelow q F R S N (jetPower q F R S N A (pw q t)) (pw two t) := by
  have base := unit_below_initial _ _ _ _ _ _ (le_trans Common.one_le_two hq) fixed init
  have h := jet_order_from_tail _ _ _ _ _ _ one t hq hF hR fixed (le_refl one) base
  ipra_rw [one_mul] at h using [subst_unitBelow]
  exact h

theorem jet_modulus_period (q F R S N A t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (endAt : Γ ⊢[PRAAx] le N (pw two t)) :
    Γ ⊢[PRAAx] jetPower q F R S N A (pw q t) ≐ jetUnit q F R S N :=
  unit_below_full _ _ _ _ _ _ _ hq hF hR
    (jet_order_at_modulus_power _ _ _ _ _ _ _ hq hF hR fixed init) endAt

#print axioms unit_below_initial
#print axioms jet_first_power
#print axioms unit_below_double
#print axioms jet_order_from_tail
#print axioms jet_order_at_modulus_power
#print axioms jet_modulus_period

end LeanProofs.IPRA.Algebra.FiniteSeries
