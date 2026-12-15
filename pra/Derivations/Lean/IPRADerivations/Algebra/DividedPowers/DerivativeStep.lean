import IPRADerivations.Algebra.DividedPowers.DerivativeProducts

/-! # Clear the right hand sides of the four derivative equations

This direction starts with binomial convolutions. It does not use an
ordinary Taylor solution over the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.ExponentialScalar
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients] [ModularCoefficients]

omit [ModularCoefficients] in
theorem derivative_next_X (p k F R S a H N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (nextX q F R S a H i) ≐
      nextX q F R S a (derivativeRows p k F N H) i := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have row := derivative_row_at p k F N H i hi
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
  · exact (DividedPowers.scale_swap _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ (readY_row row).eqSymm)
  · exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (readX_row row).eqSymm)

theorem derivative_next_Y (p k F R S a H N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (nextY q F R S a H i) ≐
      taylorY q F R S a (derivativeRows p k F N H) i := by
  have pos := le_trans Common.one_le_two hq
  have y := readY_row (derivative_row_at p k F N H i hi)
  have c := derivative_constant p k F i _ hp (coeff_unit_one _ _ R S hq hF hR)
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ c ?_)
    exact (DividedPowers.scale_swap _ _ _ _ _ pos).eqTrans
      (scalar_right_congr _ _ _ (derivative_XX _ _ _ _ _ _ _ _ hp hF hi))
  · refine (DividedPowers.scale_swap _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) y.eqSymm)

theorem derivative_next_V (p k F b H N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (nextV q F b H i) ≐
      nextV q F b (derivativeRows p k F N H) i := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (derivative_constant _ _ _ _ _ hp hb)
    (readX_row (derivative_row_at _ _ _ _ _ _ hi)).eqSymm)

theorem derivative_next_T (p k F R S H N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (nextT q F R S H i) ≐
      taylorT q F R S (derivativeRows p k F N H) i := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (DividedPowers.scale_swap _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  exact derivative_TV _ _ _ _ _ _ _ _ hp hF hi

#print axioms derivative_next_X
#print axioms derivative_next_Y
#print axioms derivative_next_V
#print axioms derivative_next_T

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
