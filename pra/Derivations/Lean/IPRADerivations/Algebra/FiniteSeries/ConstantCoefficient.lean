import IPRADerivations.Algebra.FiniteSeries.PrefixProduct
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # Constant coefficients of truncated products and powers -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_at_zero (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) zero ≐
      coeffMul q F R S (entry A zero) (entry B zero) :=
  (jet_mul_at _ _ _ _ _ _ _ zero hN).eqTrans ((cauchy_zero _ _ _ _ _ _ _ _ hq).eqTrans
    (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)))

theorem jet_mul_unit_at_zero (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) zero ≐ coeffUnit q F R S :=
  (jet_mul_at_zero _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hN).eqTrans
    ((mul_pair_congr _ _ _ _ ha hb).eqTrans (unit_square _ _ _ _ hq hF hR))

theorem jet_power_at_zero (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N A m) zero ≐
      coeffPower q F R S (entry A zero) m := by
  ipra_induct m using [subst_jetPower,subst_entry,subst_coeffPower]
  · refine (entry_congr (jet_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (jet_unit_at_zero _ _ _ _ _ hN).eqTrans (coeff_power_zero _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hN] using [subst_jetPower,subst_entry,subst_coeffPower]
    refine (entry_congr (jet_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (jet_mul_at_zero _ _ _ _ _ _ _ hq hN).eqTrans
      ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm)

#print axioms jet_mul_at_zero
#print axioms jet_mul_unit_at_zero
#print axioms jet_power_at_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
