import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Foundations.NumeralPrimes

/-! # Finite differences of powers at a fixed list of steps

The value at i is X^i times the product of 1 − X^t over the steps t.
Expanding by shifts lets us work with the same formula for rational
and residue coordinates without dividing by any of the step sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def powerDifferences (q F R S X : PTm n) : List ℕ → PTm n → PTm n
  | [], i => coeffPower q F R S X i
  | t :: ts, i => coeffAdd q F (powerDifferences q F R S X ts i)
      (coeffScale q F (pred q) (powerDifferences q F R S X ts (i + num t)))

theorem subst_powerDifferences {l : ℕ} (σ : Fin n → PTm l) (q F R S X : PTm n) (ts : List ℕ) (i : PTm n) :
    Syn.subst σ (powerDifferences q F R S X ts i) =
      powerDifferences (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ X) ts (Syn.subst σ i) := by
  induction ts generalizing i with
  | nil => exact subst_coeffPower _ _ _ _ _ _ _
  | cons t ts ih =>
    simp only [powerDifferences,subst_coeffAdd,subst_coeffScale,PTm.subst_pred,PTm.subst_add,subst_num,ih]

theorem map_power_differences (f : PTm 2) (q F R S J r s x X Y : PTm n) (ts : List ℕ) (i : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (negate : Γ ⊢[PRAAx] homScale f q F q J x (pred q) (pred q))
    (gen : Γ ⊢[PRAAx] inst2 f X x ≐ Y) :
    Γ ⊢[PRAAx] inst2 f (powerDifferences q F R S X ts i) x ≐ powerDifferences q J r s Y ts i := by
  induction ts generalizing i with
  | nil =>
    exact (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (coeff_power_congr _ _ _ _ gen (.eqRefl _))
  | cons t ts ih =>
    refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact sum_congr _ _ (ih i) ((coeff_map_scale _ _ _ _ _ _ _ _ _ negate).eqTrans
      (scalar_right_congr _ _ _ (ih (i + num t))))

theorem power_differences_fixed (q F R S X : PTm n) (ts : List ℕ) (i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := powerDifferences q F R S X ts i
    Γ ⊢[PRAAx] coeffScale q F one A ≐ A := by
  induction ts generalizing i with
  | nil => exact one_fixes_power _ _ _ _ _ _ hq hF hR
  | cons t ts ih =>
    have pos := le_trans Common.one_le_two hq
    refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (ih i) ?_)
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]

theorem power_differences_periodic (q F R S X : PTm n) (ts : List ℕ) (i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X a ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] powerDifferences q F R S X ts (i+a) ≐ powerDifferences q F R S X ts i := by
  induction ts generalizing i with
  | nil =>
    refine (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) root).eqTrans ?_
    exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
      (coeff_power_unit _ _ _ _ _ _ hq hF hR)
  | cons t ts ih =>
    refine sum_congr _ _ (ih i) (scalar_right_congr _ _ _ ?_)
    have swap : Γ ⊢[PRAAx] i + a + num t ≐ i + num t + a := by ipra_ring
    ipra_rw [swap] using [subst_powerDifferences]
    exact ih _

theorem power_differences_zero [ModularCoefficients] (q F R S X : PTm n) (ts : List ℕ) (i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    {a : ℕ} (mem : a ∈ ts) (root : Γ ⊢[PRAAx] coeffPower q F R S X (num a) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] powerDifferences q F R S X ts i ≐ coeffZero q F := by
  induction ts generalizing i with
  | nil => simp at mem
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · have per := power_differences_periodic q F R S X ts i _ hq hF hR root
      refine (sum_congr _ _ (.eqRefl _) (scalar_right_congr _ _ _ per)).eqTrans ?_
      exact coeff_add_inverse _ _ _ (le_trans Common.one_le_two hq)
        (power_differences_fixed _ _ _ _ _ _ _ hq hF hR)
    · refine (sum_congr _ _ (ih i h) (scalar_right_congr _ _ _ (ih (i + num t) h))).eqTrans ?_
      exact (sum_congr _ _ (.eqRefl _) (scalar_zero_vec _ _ _)).eqTrans (empty_add_empty _ _)

#print axioms subst_powerDifferences
#print axioms map_power_differences
#print axioms power_differences_fixed
#print axioms power_differences_periodic
#print axioms power_differences_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
