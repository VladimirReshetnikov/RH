import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelDegree

/-! # A numerical test for the stabilizer at denominator m

The kernel is already a subideal of A. The opposite inclusion
is equivalent to index one. For each member of A the test also
gives an integral quotient in A by a fixed arithmetic program. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem mutual_columns_weight subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X j : PTm n}

theorem stabilizer_degree (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] Fm.iff (stabilizes E A d T m) (kernelDegree E A d T m ≐ one) := by
  refine (stabilizer_columns ord a it hm).iffTrans (.iffI ?_ ?_)
  · ipra_enter [back] with [ord,a,it,hm]
    ipra_rcases kernel_data ord a it hm as ⟨ik,pk,inc⟩
    have same := mutual_columns_weight ik pk a.andE₁ a.andE₂.andE₁ back inc
    apply Common.mul_cancel_eq (Common.pos_of_one_le a.andE₂.andE₁)
    exact ipra_chain [kernel_volume ord a it hm,same,← Common.mul_one_right _]
  · ipra_enter [eq] with [ord,a,it,hm]
    unfold columnsIn
    ipra_enter [hj] with [ord,a,it,hm,eq] using [subst_orderData,subst_fullIdeal,
      subst_integerRect,subst_idealKernel,subst_kernelDegree,subst_latticeMem,subst_colOfMat]
    exact kernel_member_of_degree_one ord a it hm eq (integer_column a.andE₁ hj) (ideal_column ord a hj)

theorem stabilizer_image (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] stabilizes E A d T m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    let Y := kernelValue E A d T m X
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem A d Y ⋏
      matEq (algMul E d T X) (scaleMat (natCode m) Y d one) d one := by
  have eq := (stabilizer_degree ord a it hm).iffMp h
  have mem := kernel_member_of_degree_one ord a it hm eq ix mx
  exact (kernel_image ord a it hm ix mem).andE₂

#print axioms stabilizer_degree
#print axioms stabilizer_image

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
