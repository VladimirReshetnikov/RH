import IPRADerivations.Algebra.FiniteSeries.PrimeDifferenceAction

/-! # Commuting prime differences with a coefficient homomorphism -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries
open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_difference_factor (f : PTm 2) (q F R S J r s x X Y m p A B : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (negate : Γ ⊢[PRAAx] homScale f q F q J x (pred q) (pred q))
    (gen : Γ ⊢[PRAAx] inst2 f X x ≐ Y) (eq : Γ ⊢[PRAAx] inst2 f A x ≐ B) :
    Γ ⊢[PRAAx] inst2 f (differenceFactor q F R S X m p A) x ≐
      differenceFactor q J r s Y m p B := by
  ipra_rcases (prime_divisor_cases m p) as no | yes with [hom,negate,gen,eq]
  · exact (congrInst2 f (difference_skip _ _ _ _ _ _ _ _ no) (.eqRefl _)).eqTrans
      (eq.eqTrans (difference_skip _ _ _ _ _ _ _ _ no).eqSymm)
  · refine (congrInst2 f (difference_take _ _ _ _ _ _ _ _ yes.andE₁ yes.andE₂) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (difference_take _ _ _ _ _ _ _ _ yes.andE₁ yes.andE₂).eqSymm)
    refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (sum_congr _ _ eq ?_)
    refine (coeff_map_scale _ _ _ _ _ _ _ _ _ negate).eqTrans (scalar_right_congr _ _ _ ?_)
    refine (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (mul_pair_congr _ _ _ _ eq ?_)
    exact (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (coeff_power_congr _ _ _ _ gen (.eqRefl _))

theorem map_prime_differences (f : PTm 2) (q F R S J r s x X Y m i : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (negate : Γ ⊢[PRAAx] homScale f q F q J x (pred q) (pred q))
    (gen : Γ ⊢[PRAAx] inst2 f X x ≐ Y) :
    Γ ⊢[PRAAx] inst2 f (primeDifferences q F R S X m i) x ≐
      primeDifferences q J r s Y m i := by
  ipra_induct i using [subst_inst2,subst_primeDifferences]
  · ipra_rw [prime_differences_zero,prime_differences_zero] using [subst_inst2]
    exact hom.andE₂.andE₁
  · ipra_step [ih] with [hom,negate,gen] using [subst_coeffHom,subst_homScale,subst_inst2,
      subst_primeDifferences]
    ipra_rw [prime_differences_succ,prime_differences_succ] using [subst_inst2]
    exact map_difference_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom negate gen ih

#print axioms map_difference_factor
#print axioms map_prime_differences

end LeanProofs.IPRA.Algebra.FiniteSeries
