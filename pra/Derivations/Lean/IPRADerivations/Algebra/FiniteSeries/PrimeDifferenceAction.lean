import IPRADerivations.Algebra.FiniteSeries.PrimeDifferences
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # The action of a variable product of prime differences on powers -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries
open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_differences_fixed (q F R S X m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := primeDifferences q F R S X m i
    Γ ⊢[PRAAx] coeffScale q F one A ≐ A := by
  dsimp only
  ipra_induct i using [subst_primeDifferences,subst_coeffScale]
  · ipra_rw [prime_differences_zero] using [subst_coeffScale]
    have sq := unit_square q F R S hq hF hR
    exact (scalar_right_congr _ _ _ sq.eqSymm).eqTrans
      ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans sq)
  · ipra_step [ih] with [hq] using [subst_primeDifferences,subst_coeffScale]
    ipra_scope j sh Δ shifting [q,F,R,S,X,m]
    let A := primeDifferences q' F' R' S' X' m' j
    ipra_rw [prime_differences_succ] using [subst_coeffScale]
    ipra_rcases (prime_divisor_cases m' (succ j)) as no | yes with [ih,hq]
    · have e := difference_skip q' F' R' S' X' m' (succ j) A no
      exact (scalar_right_congr _ _ _ e).eqTrans (ih.eqTrans e.eqSymm)
    · have e := difference_take q' F' R' S' X' m' (succ j) A yes.andE₁ yes.andE₂
      refine (scalar_right_congr _ _ _ e).eqTrans (Prf.eqTrans ?_ e.eqSymm)
      have pos := le_trans Common.one_le_two hq
      refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ih ?_)
      refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
      ipra_rw [one_mul] using [subst_coeffScale]

theorem difference_shift (q F R S X m p A x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p m) :
    let val := fun i => coeffMul q F R S A (coeffPower q F R S X i)
    Γ ⊢[PRAAx] coeffMul q F R S (differenceFactor q F R S X m p A) (coeffPower q F R S X x) ≐
      coeffAdd q F (val x) (coeffScale q F (pred q) (val (x + quo m p))) := by
  have pos := le_trans Common.one_le_two hq
  refine (mul_pair_congr _ _ _ _ (difference_take _ _ _ _ _ _ _ _ hp div) (.eqRefl _)).eqTrans ?_
  refine (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) ?_)
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm

theorem prime_differences_at_zero [UnitReduction] (q F R S X m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := primeDifferences q F R S X m i
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffPower q F R S X zero) ≐ A := by
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_power_zero _ _ _ _ _)).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact (UnitReduction.unit_action _ _ _ _ _ hq hF hR).eqTrans
    (prime_differences_fixed _ _ _ _ _ _ _ hq hF hR)

#print axioms prime_differences_fixed
#print axioms difference_shift
#print axioms prime_differences_at_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
