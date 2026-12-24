import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetWidth

/-! # A second label for residue words in the same coset

Label the coordinate columns modulo the kernel of A at the
original modulus c. Equal labels force the image of the
difference under A to be a multiple of c. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d U V : PTm n}

def slot (A d U : PTm n) := label A d d (weight A d) U

ipra_subst slot [subst_label,subst_weight]

def multiple (A d U V : PTm n) :=
  matMul (RationalLevelBasis.quotient A d d (weight A d))
    (delta A d d (weight A d) U V) d d one

theorem slot_lt (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] lt (slot A d U) (width A d) :=
  lt_of_lt_of_le (label_lt (M := weight A d) ia nz iu) (kernel_width ia nz hd)

theorem slot_difference (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d))
    (iu : Γ ⊢[PRAAx] integerRect U d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (e : Γ ⊢[PRAAx] slot A d U ≐ slot A d V) :
    Γ ⊢[PRAAx] integerRect (multiple A d U V) d one ⋏
      matEq (matMul A (matSub U V d one) d d one)
        (scaleMat (natCode (weight A d)) (multiple A d U V) d one) d one := by
  have diff := difference (M := weight A d) ia nz iu iv e
  have spec := RationalLevelBasis.spec (M := weight A d) ia nz (le_refl d)
  have gen := RationalKernelProduct.generate spec.andE₁ spec.andE₂ diff.andE₁
  exact .andI gen.andE₂.andE₁
    (matEq_trans (matMul_congr_right A d d one diff.andE₂) gen.andE₂.andE₂)

#print axioms slot_lt
#print axioms slot_difference

end LeanProofs.IPRA.Analysis.RationalCosetCode
