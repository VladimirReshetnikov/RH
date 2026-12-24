import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldKernel

/-! # Exact scalar identities in a represented field

To test A = aI, calculate the precision from A − aI first. The
test vector may then depend on this precision. Only one primitive
column is needed, regardless of the rank of the representation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matEq_of_matSub_zero matMul_sub_left)
open RationalMatrixValuation
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_sub inRegAlg_scale inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E e A U m r a : PTm n}

def scalarPrecision (p A m a : PTm n) :=
  kernelPrecision p (matSub A (scaleMat (natCode a) (identityMat m) m m) m m) m

ipra_subst scalarPrecision [subst_kernelPrecision,subst_matSub,subst_scaleMat,subst_identityMat,
  subst_natCode]

theorem scalarPrecision_pos (p A m a : PTm n) :
    Γ ⊢[PRAAx] le one (scalarPrecision p A m a) :=
  le_of_eq_add (add_comm _ _)

theorem scalar_of_acts (field : Γ ⊢[PRAAx] isRatField E e m)
    (act : Γ ⊢[PRAAx] inRegAlg E e m A)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] neg (peDivRect p one U m r))
    (hit : Γ ⊢[PRAAx] acts p (scalarPrecision p A m a) A U m r a) :
    Γ ⊢[PRAAx] matEq A (scaleMat (natCode a) (identityMat m) m m) m m := by
  have id := inRegAlg_id E e m field.andE₁.andE₁
  refine matEq_of_matSub_zero (zero_of_kernel field (inRegAlg_sub act
    (inRegAlg_scale (natCode a) id)) hp live ?_)
  refine divide_integral hp (of_equal hp (matMul_sub_left _ _ _ _ _ _) ?_)
  exact transAt hp hit (symmAt hp (acts_scale a hp (acts_id _ _ _ _ hp) |>
    acts_congr hp (matEq_refl _ _ _) (Common.mul_one_right a)))

#print axioms subst_scalarPrecision
#print axioms scalarPrecision_pos
#print axioms scalar_of_acts

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
