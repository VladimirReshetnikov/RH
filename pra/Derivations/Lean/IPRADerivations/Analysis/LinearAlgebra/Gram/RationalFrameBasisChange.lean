import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelCancel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerDivisor

/-! # Computing the determinant in two split integral bases

If the same independent columns are expressed in two integral bases
with integral left inverses, the transition matrices are unimodular.
Only the first coordinate matrix needs a nonvanishing hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralBlocks (integerRect integer_mul inversePair)
open RationalIntegralPlane (pair_magnitude)
open RationalKernelProduct (cancel_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L R S A B T a d : PTm n}

theorem integer_product (ia : Γ ⊢[PRAAx] integerMatrix A a)
    (ib : Γ ⊢[PRAAx] integerMatrix B a) (it : Γ ⊢[PRAAx] integerMatrix T a)
    (eq : Γ ⊢[PRAAx] matEq (matMul A B a a a) T a a) :
    Γ ⊢[PRAAx] magnitude (determinant A a)*magnitude (determinant B a) ≐
      magnitude (determinant T a) :=
  magnitude_product ia ib (rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _))
    (determinant_congr_matEq _ _ _ eq)) (abs_integer _ (determinant_denominator_one _ _ it))

theorem read_coordinates
    (left : Γ ⊢[PRAAx] matEq (matMul R K a d a) (identityMat a) a a)
    (same : Γ ⊢[PRAAx] matEq (matMul K A d a a) (matMul L B d a a) d a) :
    Γ ⊢[PRAAx] matEq (matMul (matMul R L a d a) B a a a) A a a :=
  matEq_trans (matMul_assoc R L B a d a a)
    (matEq_trans (matMul_congr_right R a d a (matEq_symm same))
      (matEq_trans (matEq_symm (matMul_assoc R K A a d a a))
        (matEq_trans (matMul_congr_left A a a a left) (matMul_id_left A a a))))

theorem basis_change (ik : Γ ⊢[PRAAx] integerRect K d a) (ir : Γ ⊢[PRAAx] integerRect R a d)
    (il : Γ ⊢[PRAAx] integerRect L d a) (is' : Γ ⊢[PRAAx] integerRect S a d)
    (left : Γ ⊢[PRAAx] matEq (matMul R K a d a) (identityMat a) a a)
    (right : Γ ⊢[PRAAx] matEq (matMul S L a d a) (identityMat a) a a)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A a))
    (same : Γ ⊢[PRAAx] matEq (matMul K A d a a) (matMul L B d a a) d a) :
    Γ ⊢[PRAAx] inversePair (matMul R L a d a) (matMul S K a d a) a := by
  have f := read_coordinates left same
  have g := read_coordinates right (matEq_symm same)
  refine .andI (integer_mul ir il) (.andI (integer_mul is' ik) (cancel_right nz ?_))
  exact matEq_trans (matMul_assoc _ _ A a a a a)
    (matEq_trans (matMul_congr_right _ _ _ _ g) (matEq_trans f (matEq_symm (matMul_id_left A a a))))

theorem coordinate_magnitude (ik : Γ ⊢[PRAAx] integerRect K d a) (ir : Γ ⊢[PRAAx] integerRect R a d)
    (il : Γ ⊢[PRAAx] integerRect L d a) (is' : Γ ⊢[PRAAx] integerRect S a d)
    (left : Γ ⊢[PRAAx] matEq (matMul R K a d a) (identityMat a) a a)
    (right : Γ ⊢[PRAAx] matEq (matMul S L a d a) (identityMat a) a a)
    (ia : Γ ⊢[PRAAx] integerMatrix A a) (ib : Γ ⊢[PRAAx] integerMatrix B a)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A a))
    (same : Γ ⊢[PRAAx] matEq (matMul K A d a a) (matMul L B d a a) d a) :
    Γ ⊢[PRAAx] magnitude (determinant A a) ≐ magnitude (determinant B a) := by
  have unit := basis_change ik ir il is' left right nz same
  have eq := integer_product unit.andE₁ ib ia (read_coordinates left same)
  exact eq.eqSymm.eqTrans ((congrMul (pair_magnitude unit) (.eqRefl _)).eqTrans (one_mul _))

#print axioms integer_product
#print axioms basis_change
#print axioms coordinate_magnitude

end LeanProofs.IPRA.Analysis.RationalFrameIndex
