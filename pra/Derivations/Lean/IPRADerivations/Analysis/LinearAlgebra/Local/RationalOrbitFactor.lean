import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPrimitive

/-! # An explicit factorization of the prime from a vanishing orbit sum -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matAdd_zero_right matAdd_assoc matAdd_neg_cancel matAdd_congr_matEq)
open RationalCyclicAction (power subst_power orbitSum subst_orbitSum orbit_zero orbit_succ
  primitive subst_primitive primitive_zero primitive_succ geometric prefix_identity
  power_integral orbit_integral primitive_integral)
open RationalLocalModuleLength (pPow)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg
  inRegAlg_zero inRegAlg_add inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a U h s : PTm n}

theorem regular_orbit (i : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (u : Γ ⊢[PRAAx] inRegAlg E a h U) :
    Γ ⊢[PRAAx] inRegAlg E a h (orbitSum U h i) := by
  ipra_binduct i using [subst_inRegAlg,subst_orbitSum]
  · ipra_rw [orbit_zero] using [subst_inRegAlg]
    exact inRegAlg_zero _ _ _
  · ipra_step [ih] with [alg,u] using [subst_isRatAlg,subst_inRegAlg,subst_orbitSum]
    ipra_rw [orbit_succ] using [subst_inRegAlg]
    exact inRegAlg_add ih (regular_power _ alg u)

theorem regular_primitive (i : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (u : Γ ⊢[PRAAx] inRegAlg E a h U) :
    Γ ⊢[PRAAx] inRegAlg E a h (primitive U h i) := by
  ipra_binduct i using [subst_inRegAlg,subst_primitive]
  · ipra_rw [primitive_zero] using [subst_inRegAlg]
    exact inRegAlg_zero _ _ _
  · ipra_step [ih] with [alg,u] using [subst_isRatAlg,subst_inRegAlg,subst_primitive]
    ipra_rw [primitive_succ] using [subst_inRegAlg]
    exact inRegAlg_add ih (regular_orbit _ alg u)

/-- The sum of the geometric sums of lengths 0, s, ..., (p−1)s. -/
def orbitFactor (U h s p : PTm n) :=
  matMul (orbitSum U h s) (primitive (power U h s) h p) h h h

ipra_subst orbitFactor [subst_matMul,subst_orbitSum,subst_primitive,subst_power]

theorem regular_complement (s p : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (u : Γ ⊢[PRAAx] inRegAlg E a h U) :
    Γ ⊢[PRAAx] inRegAlg E a h (orbitFactor U h s p) :=
  inRegAlg_mul alg (regular_orbit _ alg u) (regular_primitive _ alg (regular_power _ alg u))

theorem integral_complement (s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U h h) :
    Γ ⊢[PRAAx] integralRect p (orbitFactor U h s p) h h :=
  integralRect_matMul _ _ _ _ _ _ hp (orbit_integral _ _ _ _ hp u)
    (primitive_integral _ _ _ _ hp (power_integral _ _ _ _ hp u))

theorem geometric_difference (U h s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (RationalCyclicAction.difference U h) (orbitSum U h s) h h h)
      (RationalCyclicAction.difference (power U h s) h) h h :=
  matEq_symm (sub_of_sum (geometric U h s))

theorem pPow_one (p : PTm n) : Γ ⊢[PRAAx] pPow p one ≐ natCode p := by
  unfold pPow RationalPrimeValuation.ratio natCode
  ipra_rw [Common.pw_one p,pw_zero p] using [RationalIntegerNormalization.subst_normalize,
    ZT.subst_ofNat]

theorem prime_complement
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U h s) h p) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] primeMultiple p (RationalCyclicAction.difference U h) (orbitFactor U h s p) h := by
  unfold primeMultiple
  ipra_rw [pPow_one p] using [subst_matEq,RationalLocalInversion.subst_scaleMat]
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ (geometric_difference _ _ _)) ?_)
  exact matEq_trans (matEq_symm (matAdd_zero_right _ _ _)) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm sum)) (prefix_identity _ _ _))

#print axioms regular_complement
#print axioms integral_complement
#print axioms geometric_difference
#print axioms prime_complement

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
