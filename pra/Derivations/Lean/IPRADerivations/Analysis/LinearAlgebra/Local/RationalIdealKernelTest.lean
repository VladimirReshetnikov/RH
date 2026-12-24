import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernel

/-! # Solving the ideal membership congruence in both directions

A member X of the kernel comes with a computable Y in the original
ideal with TX = mY. Any such equation inside the original ideal is
also sufficient for membership. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeCoords subst_latticeCoords
  product_of_code_zero code_zero_of_product chain_member member_of_chain
  level_full levelWitness subst_levelWitness level_witness level_member)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m X Y : PTm n}

def kernelValue (E A d T m X : PTm n) :=
  matMul A (levelWitness (idealAction E A d T) d m (latticeCoords A d X)) d d one

ipra_subst kernelValue {k} [subst_matMul,subst_levelWitness,subst_idealAction,subst_latticeCoords]

theorem kernel_image (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X) :
    let Y := kernelValue E A d T m X
    Γ ⊢[PRAAx] latticeMem A d X ⋏ integerRect Y d one ⋏ latticeMem A d Y ⋏
      matEq (algMul E d T X) (scaleMat (natCode m) Y d one) d one := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have w := (action_data ord a it).andE₁
  have k := level_full w hm
  have h := chain_member a.andE₁ a.andE₂.andE₁ k.andE₁ k.andE₂ hd ix mx
  have p := product_of_code_zero a.andE₁ a.andE₂.andE₁ ix h.andE₁
  have u := level_witness w hm p.andE₁ h.andE₂
  have iy := integer_mul a.andE₁ u.andE₁
  have my := code_zero_of_product a.andE₁ a.andE₂.andE₁ hd iy u.andE₁ (matEq_refl _ _ _)
  refine .andI h.andE₁ (.andI iy (.andI my ?_))
  exact ipra_chain matEq_trans [action_coords ord a it p.andE₂,
    matMul_congr_right A d d one u.andE₂, scaleMat_mul_left (natCode m) A _ d d one]

theorem kernel_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem A d Y)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T X) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have w := (action_data ord a it).andE₁
  have k := level_full w hm
  have p := product_of_code_zero a.andE₁ a.andE₂.andE₁ ix mx
  have q := product_of_code_zero a.andE₁ a.andE₂.andE₁ iy my
  refine member_of_chain a.andE₁ a.andE₂.andE₁ k.andE₁ k.andE₂ hd ix p.andE₁
    (level_member w hm hd p.andE₁ q.andE₁ ?_) p.andE₂
  apply cancel_left a.andE₂.andE₁
  exact ipra_chain matEq_trans [matEq_symm (action_coords ord a it p.andE₂), eq,
    scaleMat_congr_matEq (rationalEq_refl _) q.andE₂,
    matEq_symm (scaleMat_mul_left (natCode m) A _ d d one)]

#print axioms subst_kernelValue
#print axioms kernel_image
#print axioms kernel_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
