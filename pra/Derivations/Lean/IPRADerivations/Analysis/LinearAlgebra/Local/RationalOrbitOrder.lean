import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicValuation
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! # Changing the generator of a prime orbit

A vanishing p-term orbit sum is preserved on replacing the
generator W by W^u for p ∤ u. The proof uses the inverse of u
modulo p and makes no integrality assumption on the action.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (cop_comm' rem_small)
open RationalBlockTriangular (zeroMat matAdd_zero_left matAdd_zero_right matAdd_congr_matEq
  matMul_zero_right)
open RationalCyclicAction (power subst_power power_add power_mul orbitSum geometric
  period_multiple primitive prefix_identity orbit_zero_of_period)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalInversion (subst_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalPrimeValuation (nonzero congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V W m p u k : PTm n}

theorem period_of_sum (sum : Γ ⊢[PRAAx] matEq (orbitSum W m p) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (power W m p) (identityMat m) m m := by
  refine matEq_trans (matEq_symm (matAdd_zero_left _ _ _)) (matEq_trans ?_ (geometric W m p))
  exact matAdd_congr_matEq (matEq_symm (matEq_trans (matMul_congr_right _ _ _ _ sum)
    (matMul_zero_right _ _ _ _))) (matEq_refl _ _ _)

theorem free_of_sum (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum W m p) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant (δ W m) m) := by
  have st : Γ ⊢[PRAAx] primeMultiple p (δ W m) (primitive W m p) m := by
    unfold primeMultiple
    ipra_rw [pPow_one] using [subst_matEq,subst_scaleMat]
    exact matEq_trans (matEq_symm (matAdd_zero_right _ _ _)) (matEq_trans
      (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm sum)) (prefix_identity _ _ _))
  exact (prime_multiple_values hp st).andE₁

theorem free_of_power (hp : Γ ⊢[PRAAx] prime p)
    (free : Γ ⊢[PRAAx] nonzero (determinant (δ W m) m))
    (eq : Γ ⊢[PRAAx] matEq (power V m k) W m m) :
    Γ ⊢[PRAAx] nonzero (determinant (δ V m) m) := by
  have e := matEq_trans (geometric_difference V m k)
    (matSub_congr_matEq (matEq_refl (identityMat m) m m) eq)
  have a := congr_value _ _ _ hp free (rationalEq_trans
    (rationalEq_symm (determinant_matMul _ _ _)) (determinant_congr_matEq _ _ _ e))
  exact ((nonzero_multiply_iff _ _).andE₁.impE a.andE₁).andE₁

theorem power_one_mod (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power W m p) (identityMat m) m m)
    (hk : Γ ⊢[PRAAx] rem k p ≐ one) :
    Γ ⊢[PRAAx] matEq (power W m k) W m m := by
  have e := (div_mod_at (x := k) (Common.pos_of_two_le hp.andE₁)).andE₁.eqTrans
    (congrAdd (mul_comm _ _) hk)
  ipra_rw [e] using [subst_matEq,subst_power]
  exact matEq_trans (power_add _ _ _ _) (matEq_trans
    (matMul_congr_left _ _ _ _ (period_multiple _ per))
    (matEq_trans (matMul_id_left _ _ _) (power_one _ _)))

private theorem unit_orbit_aux (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum W m p) (zeroMat m m) m m)
    (hu : Γ ⊢[PRAAx] neg (dvd p u))
    (change : ∀ k, Γ ⊢[PRAAx] matEq (power V m k) (power W m (k*u)) m m) :
    Γ ⊢[PRAAx] matEq (orbitSum V m p) (zeroMat m m) m m := by
  have per := period_of_sum sum
  have v := change p
  ipra_rw [mul_comm p u] at v using [subst_matEq,subst_power]
  refine orbit_zero_of_period (matEq_trans v (period_multiple u per)) ?_
  have a := (PowerResidue.inv_spec hp.andE₁ (cop_comm' hp.andE₁ (gcd_prime hp hu))).eqTrans
    (rem_small hp.andE₁ hp.andE₁)
  have b := (congrAp2 remF (mul_comm _ u) (.eqRefl _)).eqTrans a
  exact free_of_power hp (free_of_sum hp sum)
    (matEq_trans (change _) (power_one_mod hp per b))

theorem unit_orbit (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum W m p) (zeroMat m m) m m)
    (hu : Γ ⊢[PRAAx] neg (dvd p u)) :
    Γ ⊢[PRAAx] matEq (orbitSum (power W m u) m p) (zeroMat m m) m m :=
  unit_orbit_aux hp sum hu (power_mul W m u)

theorem orbit_stride_unit {s j d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m s) m p) (zeroMat m m) m m)
    (hu : Γ ⊢[PRAAx] neg (dvd p u)) (e : Γ ⊢[PRAAx] d*j ≐ u*s) :
    Γ ⊢[PRAAx] matEq (orbitSum (power (power U m j) m d) m p) (zeroMat m m) m m := by
  apply unit_orbit_aux hp sum hu
  intro k
  refine matEq_trans (power_mul _ _ _ _) (matEq_trans (power_mul _ _ _ _)
    (matEq_trans ?_ (matEq_symm (power_mul _ _ _ _))))
  ipra_rw [mul_assoc k d j,e,← mul_assoc k u s] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

#print axioms period_of_sum
#print axioms free_of_sum
#print axioms free_of_power
#print axioms power_one_mod
#print axioms unit_orbit
#print axioms orbit_stride_unit

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
