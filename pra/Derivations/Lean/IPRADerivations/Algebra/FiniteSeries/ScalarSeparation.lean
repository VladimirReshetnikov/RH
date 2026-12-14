import IPRADerivations.Algebra.FiniteSeries.SeedProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OneMinusInverse

/-! # Separation by scalar lifts

A scalar whose residue is different from one has an exact separator.
This applies to every nontrivial power below the order of a generator
of the prime field, after lifting it to any prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open ModularArithmetic (teichmullerPower teichmuller_residue primePowerInverse one_minus_inverse)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_separation_error (p k F R S a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] neg (rem a p ≐ one)) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffScalar (pw p k) F R S a) := by
  let q := pw p k
  let D := primePowerInverse p k (one + pred q * a)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have h : Γ ⊢[PRAAx] separationEquation p k F R S (coeffScalar q F R S a)
      (coeffScalar q F R S D) (coeffZero q F) := by
    refine (coeff_scalar_congr q F R S _ _ pos (one_minus_inverse _ _ _ hp hk ha)).eqTrans ?_
    refine (scalar_add_vec _ _ _ _ _ pos).eqTrans
      (sum_congr _ _ ?_ (coeff_scalar_mul _ _ _ _ _ _ hq hF hR).eqSymm)
    refine (zero_scalar _ _ _ _ pos).eqSymm.eqTrans ?_
    refine (sum_congr _ _ (scalar_zero_vec _ _ p).eqSymm (coeff_unit_one _ _ _ _ hq hF hR)).eqTrans ?_
    exact add_comm_vec _ _ _ _
  unfold separationError
  refine .exI (coeffScalar q F R S D) (.exI (coeffZero q F) ?_)
  simp [Syn.subst_subst,Syn.subst_shift,Syn.up_succ,Syn.inst_zero,subst_separationEquation]
  exact h

theorem prime_lift_separation (p k F R S a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] neg (rem (pw a i) p ≐ one)) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S (primeLift p k F R S a) i) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have red := Order.pw_rem_congr (Euler.N_pos hp.andE₁) (teichmuller_residue p k a hp) i
  unfold primeLift
  ipra_rw [coeff_scalar_power _ _ _ _ _ _ hq hF hR] using [subst_separationError]
  exact scalar_separation_error _ _ _ _ _ _ hp hk hF hR
    (.impI (hi.wk.impE (red.eqSymm.wk.eqTrans .hyp0)))

theorem prime_lift_primitive_residue (p k F R S a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (gen : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ zero) ⟶
      neg (rem (pw (Syn.shift a) (var 0)) (Syn.shift p) ≐ one))) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S (primeLift p k F R S a) m := by
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hp,hk,hF,hR] using [subst_prime,pw,subst_primeLift]
  exact prime_lift_separation _ _ _ _ _ _ _ hp hk hF hR ((gen.allOpen.wk2.impE hi).impE ne)

#print axioms scalar_separation_error
#print axioms prime_lift_separation
#print axioms prime_lift_primitive_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
