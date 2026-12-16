import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # Scaled inverse for an integer lattice

Using the absolute determinant as a positive scaling factor makes the
resulting identities independent of orientation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (magnitude subst_magnitude)
open RationalDivision (rationalEq_refl)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A p : PTm n}

def weight (A p : PTm n) := magnitude (determinant A p)
def adj (A p : PTm n) := scaleMat (natCode (weight A p)) (ratInv A p) p p

ipra_subst weight [subst_magnitude,subst_determinant]
ipra_subst adj [subst_scaleMat,subst_natCode,subst_weight,subst_ratInv]

theorem right (_ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] matEq (matMul A (adj A p) p p p)
      (scaleMat (natCode (weight A p)) (identityMat p) p p) p p :=
  matEq_trans (scaleMat_mul_left _ _ _ p p p)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right A p nz))

theorem left (_ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] matEq (matMul (adj A p) A p p p)
      (scaleMat (natCode (weight A p)) (identityMat p) p p) p p :=
  matEq_trans (scaleMat_mul_right _ _ _ p p p)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_left A p nz))

#print axioms right
#print axioms left

end LeanProofs.IPRA.Analysis.RationalIntegralAdjugate
