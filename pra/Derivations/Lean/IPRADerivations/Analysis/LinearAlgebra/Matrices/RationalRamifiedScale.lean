import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedBudget

/-! # Removing a nonzero factor from the ramified input

A factor used to clear the projection can be divided out of the source
matrix before taking cyclic differences. The same cancellation applies
to the normalized weighted sum representing the projection. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalDivision (reciprocal)
open RationalLocalClearing (integralWeights weightedSum subst_integralWeights subst_weightedSum)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c m s : PTm n}

namespace RationalCyclicAction

variable {U : PTm 2} {p P v N y Z V : PTm n}

ipra_subst ramifiedScale [subst_product,subst_matEq,subst_matMul,subst_scaleMat]
ipra_subst weightedProjection [subst_integralWeights,subst_matEq,subst_scaleMat,subst_weightedSum]

theorem ramifiedScale_of_matEq (T f : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Z (scaleMat c V m s) m s) :
    Γ ⊢[PRAAx] ramifiedScale Z T c V m s f :=
  matEq_trans (matMul_congr_left (product T s f) m s s eq) (scaleMat_mul_right _ _ _ _ _ _)

theorem ramifiedScale_reciprocal (Z T m s f : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] ramifiedScale Z T c (scaleMat (reciprocal c) Z m s) m s f :=
  ramifiedScale_of_matEq T f
    (matEq_symm (RationalLocalInversion.scaleMat_reciprocal hc (matEq_refl _ _ _)))

theorem weightedProjection_reciprocal (hc : Γ ⊢[PRAAx] nonzero c)
    (weights : Γ ⊢[PRAAx] integralWeights p v N)
    (eq : Γ ⊢[PRAAx] matEq P (scaleMat (reciprocal c) (weightedSum U v m N y) m m) m m) :
    Γ ⊢[PRAAx] weightedProjection U p P v c m N y :=
  .andI weights (RationalLocalInversion.scaleMat_reciprocal hc eq)

#print axioms ramifiedScale_reciprocal
#print axioms weightedProjection_reciprocal

end RationalCyclicAction

end LeanProofs.IPRA.Analysis
