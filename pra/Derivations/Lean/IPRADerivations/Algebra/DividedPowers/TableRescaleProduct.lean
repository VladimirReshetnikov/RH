import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct

/-! # Rescaling a product of divided-power tables

In row m the coefficient power z^m splits between rows i and m−i.
The binomial multiplicity is unchanged by this splitting. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem table_rescale_pair (q F R S N z A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] le i m) :
    let D := jetRescale q F R S N z
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (coeffPower q F R S z m) (mul (inst2 jetEntry i A) (inst2 jetEntry (monus m i) B)) ≐
      mul (inst2 jetEntry i (D A)) (inst2 jetEntry (monus m i) (D B)) := by
  have l := lt_of_le_of_lt hi hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  dsimp only
  ipra_rw [jet_entry,jet_entry,jet_entry,jet_entry] using [subst_coeffMul]
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (jet_rescale_at _ _ _ _ _ _ _ _ l)
    (jet_rescale_at _ _ _ _ _ _ _ _ r)).eqSymm
  refine Prf.eqTrans ?_ (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR)
  refine mul_pair_congr _ _ _ _ ?_ (.eqRefl _)
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le hi)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)

theorem table_rescale_mul (q F R S N z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (tableMul q F R S N A B) ≐
      tableMul q F R S N (jetRescale q F R S N z A) (jetRescale q F R S N z B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hR] using [subst_jetRescale,subst_tableMul,pw]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hm).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (table_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ (table_mul_at _ _ _ _ _ _ _ _ hm).eqSymm
  refine fold_product _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR,hm] using [subst_jetRescale,subst_crossData,subst_coeffPower,pw]
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (binomial_cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm
  refine (coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact scalar_right_congr _ _ _ (table_rescale_pair _ _ _ _ _ _ _ _ _ _ hq hF hR hm (Common.le_of_lt_succ hi))

#print axioms table_rescale_mul

end LeanProofs.IPRA.Algebra.DividedPowers
