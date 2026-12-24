import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitFactor

/-! # An integral geometric factor for the complement of a power

Apply the orbit sum of the regular matrix to the identity column.
Multiplication by e − U gives e − U^k, including at k = 0. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (orbitSum subst_orbitSum orbit_integral)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular integer_mul
  integer_of_rectTests rectTests integral_of_integer)
open RationalMatrixAlgebra (matEq matEq_trans matEq_refl matMul_congr_left matMul_replace_left
  matMul_id_left subst_integralRect)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left)
open RationalMatrixValuation (geometric_difference)
open RationalStarAlgebraTraceForm (algMul algCoords subst_algCoords regRep subst_regRep
  regRep_sub isRatAlg isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d U : PTm n}

def geometricFactor (E e d U k : PTm n) := algCoords (orbitSum (regRep E d U) d k) e d

ipra_subst geometricFactor [subst_algCoords,subst_orbitSum,subst_regRep]

theorem integer_orbitSum (k : PTm n) {T : PTm n} (it : Γ ⊢[PRAAx] integerRect T d d) :
    Γ ⊢[PRAAx] integerRect (orbitSum T d k) d d := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [it] using
    [rectTests,subst_orbitSum,subst_prime,subst_integralRect,subst_integerRect]
  exact orbit_integral _ _ _ _ hp (integral_of_integer hp it)

theorem integer_geometricFactor (k : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] integerRect (geometricFactor E e d U k) d one :=
  integer_mul (integer_orbitSum k (integer_regular base iu)) ie

theorem geometric_complement (U k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d) :
    Γ ⊢[PRAAx] matEq (algMul E d (matSub e U d one) (geometricFactor E e d U k))
      (matSub e (powerValue E e d U k) d one) d one := by
  have h := matEq_trans (regRep_sub E d e U)
    (matSub_congr_matEq (isRatAlg_leftUnit alg) (matEq_refl (regRep E d U) d d))
  exact ipra_chain matEq_trans [
    matMul_congr_left (geometricFactor E e d U k) d d one h,
    matMul_replace_left e one (geometric_difference (regRep E d U) d k),
    matMul_sub_left _ _ e d d one,
    matSub_congr_matEq (matMul_id_left e d one) (matEq_refl (powerValue E e d U k) d one)]

#print axioms subst_geometricFactor
#print axioms integer_orbitSum
#print axioms integer_geometricFactor
#print axioms geometric_complement

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
