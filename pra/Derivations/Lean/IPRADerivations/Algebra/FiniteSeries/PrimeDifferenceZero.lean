import IPRADerivations.Algebra.FiniteSeries.PrimeDifferenceAction

/-! # A factor with trivial power kills the entire product -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries
open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem difference_preserves_zero (q F R S X m i : PTm n)
    (h : Γ ⊢[PRAAx] primeDifferences q F R S X m i ≐ coeffZero q F) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m (succ i) ≐ coeffZero q F := by
  refine (prime_differences_succ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rcases (prime_divisor_cases m (succ i)) as no | yes with [h]
  · exact (difference_skip _ _ _ _ _ _ _ _ no).eqTrans h
  · refine (difference_take _ _ _ _ _ _ _ _ yes.andE₁ yes.andE₂).eqTrans ?_
    refine (sum_congr _ _ h (Prf.eqTrans (scalar_right_congr _ _ _ ?_)
      (scalar_zero_vec _ _ _))).eqTrans (empty_add_empty _ _)
    exact (mul_pair_congr _ _ _ _ h (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem difference_zero_after (q F R S X m p i : PTm n)
    (h : Γ ⊢[PRAAx] primeDifferences q F R S X m p ≐ coeffZero q F) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m (p+i) ≐ coeffZero q F := by
  ipra_induct i using [subst_primeDifferences,subst_coeffZero]
  · ipra_rw [add_zero] using [subst_primeDifferences]
    exact h
  · ipra_step [ih] using [subst_primeDifferences,subst_coeffZero]
    ipra_rw [add_succ] using [subst_primeDifferences]
    exact difference_preserves_zero _ _ _ _ _ _ _ ih

variable [ModularCoefficients] [UnitReduction]

theorem difference_killed (q F R S X m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] prime (succ i)) (div : Γ ⊢[PRAAx] dvd (succ i) m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X (quo m (succ i)) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m (succ i) ≐ coeffZero q F := by
  refine (prime_differences_succ _ _ _ _ _ _ _).eqTrans
    ((difference_take _ _ _ _ _ _ _ _ hp div).eqTrans ?_)
  have fixed := prime_differences_fixed q F R S X m i hq hF hR
  have pos := le_trans Common.one_le_two hq
  refine (sum_congr _ _ (.eqRefl _) (scalar_right_congr _ _ _ ?_)).eqTrans
    (coeff_add_inverse _ _ _ pos fixed)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) root).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
    ((UnitReduction.unit_action _ _ _ _ _ hq hF hR).eqTrans fixed)

theorem prime_differences_vanish (q F R S X m p : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p m) (leM : Γ ⊢[PRAAx] le p m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X (quo m p) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m m ≐ coeffZero q F := by
  have ps := prime_eq_succ_pred hp
  have e := eq_add_of_le leM
  have killed : Γ ⊢[PRAAx] primeDifferences q F R S X m p ≐ coeffZero q F := by
    ipra_rw [ps] at hp using [subst_prime]
    ipra_rw [ps] at root using [subst_coeffPower,quo]
    ipra_rw [ps] at div using [dvd,rem]
    ipra_rw [ps] using [subst_primeDifferences]
    exact difference_killed _ _ _ _ _ _ _ hq hF hR hp div root
  have done := difference_zero_after q F R S X m p (monus m p) killed
  ipra_rw [e.eqSymm] at done using [subst_primeDifferences]
  exact done

#print axioms difference_preserves_zero
#print axioms difference_zero_after
#print axioms difference_killed
#print axioms prime_differences_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
