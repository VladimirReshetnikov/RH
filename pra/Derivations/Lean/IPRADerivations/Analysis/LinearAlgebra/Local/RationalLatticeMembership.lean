import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer

/-! # Membership and index for a lattice inside another

A matrix factorization AR = G over the integers places the image
of G inside the lattice of A. The absolute determinants give the
corresponding index factorization, even for singular R. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegerDivisor (magnitude_product)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left
  determinant_congr_matEq determinant_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d A G R V X Y : PTm n}

def latticeMem (A d X : PTm n) := code A d X ≐ code A d (zeroMat d one)

ipra_subst latticeMem [subst_code,subst_zeroMat]

theorem latticeMem_congr (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X Y d one) (h : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem A d Y := by
  have p := product_of_code_zero ia nz ix h
  exact code_zero_of_product ia nz hd iy p.andE₁ (matEq_trans (matEq_symm eq) p.andE₂)

theorem latticeMem_image (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ir : Γ ⊢[PRAAx] integerRect R d d) (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) G d d)
    (iv : Γ ⊢[PRAAx] integerRect V d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (matMul G V d d one) Y d one) :
    Γ ⊢[PRAAx] latticeMem A d Y := by
  refine code_zero_of_product ia nz hd iy (integer_mul ir iv) ?_
  exact ipra_chain matEq_trans [matEq_symm eq, matMul_congr_left V d d one (matEq_symm factor),
    matMul_assoc A R V d d d one]

theorem weight_factor (ia : Γ ⊢[PRAAx] integerRect A d d)
    (ir : Γ ⊢[PRAAx] integerRect R d d) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) G d d) :
    Γ ⊢[PRAAx] weight A d * weight R d ≐ weight G d :=
  magnitude_product ia ir (rationalEq_trans (rationalEq_symm (determinant_matMul A R d))
    (determinant_congr_matEq _ _ d factor)) (absolute_weight ig)

#print axioms subst_latticeMem
#print axioms latticeMem_congr
#print axioms latticeMem_image
#print axioms weight_factor

end LeanProofs.IPRA.Analysis.RationalCosetCode
