import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalFactorTransfer

/-! # Splitting ideal members by a decomposition of the identity

When U + V = e, each X is the sum of UX and VX. The relation
TU = mR puts the first summand in the corresponding kernel for
every X in the ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul_congr_left matMul_id_left)
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg isRatAlg_leftUnit regRep regRep_add
  regRep_congr_matEq algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T U V R X m : PTm n}

theorem split_product (X : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (split : Γ ⊢[PRAAx] matEq (matAdd U V d one) e d one) :
    Γ ⊢[PRAAx] matEq (matAdd (algMul E d U X) (algMul E d V X) d one) X d one := by
  have sum := ipra_chain matEq_trans [matEq_symm (regRep_add E d U V),
    regRep_congr_matEq (E := E) split, isRatAlg_leftUnit alg]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_add_left (regRep E d U) (regRep E d V) X d d one),
    matMul_congr_left X d d one sum, matMul_id_left X d one]

theorem kernel_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one)
    (div : Γ ⊢[PRAAx] matEq (algMul E d T U) (scaleMat (natCode m) R d one) d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d (algMul E d U X) := by
  have base := ord.andE₂.andE₁
  exact kernel_member ord a it hm (integer_product base iu ix) (ideal_left ord a iu ix mx)
    (integer_product base ir ix) (ideal_left ord a ir ix mx)
    (right_factor_image X ord.andE₁.andE₁.andE₁ div)

#print axioms split_product
#print axioms kernel_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
