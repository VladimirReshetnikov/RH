import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelStability

/-! # The multiplication kernel is a full ideal

For basis vector i and generator j, test the product of i with
the image of the j-th standard column. This product agrees with
column j of the matrix of the basis action on the generators. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem subst_latticeMem latticeMem_congr code_zero_of_product)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matMul subst_matMul matMul_assoc matEq_symm matEq_refl matEq_trans)
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat subst_colOfMat algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m i j : PTm n}

theorem action_column_of_product (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] latticeMem A d (algMul E d (stdCol d i) (matMul A (stdCol d j) d d one))) :
    Γ ⊢[PRAAx] latticeMem A d (colOfMat (matMul (basisAction E d i) A d d d) j d) := by
  have ib := integer_regular ord.andE₂.andE₁ (integer_standard hi)
  refine latticeMem_congr ia pa ord.andE₂.andE₂.andE₂.andE₂
    (integer_mul ib (integer_mul ia (integer_standard hj)))
    (integer_column (integer_mul ib ia) hj) ?_ h
  exact matEq_trans (matEq_symm (matMul_assoc (basisAction E d i) A (stdCol d j) d d d one))
    (matMul_stdCol _ _ _ _ hj)

theorem kernel_full (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] fullIdeal E (idealKernel E A d T m) d := by
  ipra_rcases kernel_data ord a it hm as ⟨ik,pk,_⟩
  refine .andI ik (.andI pk ?_)
  unfold stableLattice columnsIn
  ipra_enter [hi,hj] with [ord,a,it,hm,ik,pk] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,subst_weight,subst_idealKernel,subst_latticeMem,subst_colOfMat,
    subst_matMul,subst_basisAction]
  have iz := integer_standard hj
  have ix := integer_mul ik iz
  have mx := code_zero_of_product ik pk ord.andE₂.andE₂.andE₂.andE₂ ix iz (matEq_refl _ _ _)
  exact action_column_of_product ord ik pk hi hj (kernel_left ord a it hm (integer_standard hi) ix mx)

#print axioms action_column_of_product
#print axioms kernel_full

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
