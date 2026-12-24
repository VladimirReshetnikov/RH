import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Linear closure of an integral ideal

Left multiplication uses stability of the ideal and commutativity.
Addition and natural scaling work in any full integral lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCosetCode (latticeMem latticeMem_image product_of_code_zero code_zero_of_product)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_add)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T X Y : PTm n}

theorem ideal_left (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem A d (algMul E d T X) := by
  have f := fullIdeal_factor ord a ix mx
  exact latticeMem_image a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    f.andE₁ f.andE₂ it (integer_product ord.andE₂.andE₁ it ix) (algMul_comm ord.andE₁.andE₁ X T)

theorem ideal_add (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem A d Y) :
    Γ ⊢[PRAAx] latticeMem A d (matAdd X Y d one) := by
  have x := product_of_code_zero ia pa ix mx
  have y := product_of_code_zero ia pa iy my
  refine code_zero_of_product ia pa hd (integer_add ix iy) (integer_add x.andE₁ y.andE₁) ?_
  exact matEq_trans (matAdd_congr_matEq x.andE₂ y.andE₂)
    (matEq_symm (matMul_add_right A _ _ d d one))

theorem ideal_scale (m : PTm n) (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode m) X d one) := by
  have x := product_of_code_zero ia pa ix mx
  refine code_zero_of_product ia pa hd (integer_scale m ix) (integer_scale m x.andE₁) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) x.andE₂)
    (matEq_symm (scaleMat_mul_left (natCode m) A _ d d one))

#print axioms ideal_left
#print axioms ideal_add
#print axioms ideal_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
