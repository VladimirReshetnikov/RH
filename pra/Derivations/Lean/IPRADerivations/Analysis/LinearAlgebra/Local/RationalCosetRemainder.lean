import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarDigit


/-! # Extract one digit from a cyclic quotient

If X = V A + S B with scalar A, reduce A modulo the absolute
determinant of S. A scaled right inverse of S moves the excess
multiple of V into the integral tail. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalSingleBlock (single subst_single)
open RationalScalarDigit (digit subst_digit quotient subst_quotient)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}

def rest (D V A B p d : PTm n) :=
  matAdd (matMul D (matMul V (quotient A d) p one one) p p one) B p one

def term (V r p : PTm n) := matMul V (single (natCode r)) p one one

ipra_subst rest [subst_matAdd,subst_matMul,subst_quotient]
ipra_subst term [subst_matMul,subst_single,subst_natCode]

theorem transfer {d : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul S D p p p) (scaleMat (natCode d) (identityMat p) p p) p p) :
    Γ ⊢[PRAAx] matEq (matMul S (matMul D X p p q) p p q) (scaleMat (natCode d) X p q) p q :=
  matEq_trans (matEq_symm (matMul_assoc S D X p p p q))
    (matEq_trans (matMul_congr_left X p p q h)
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ p q))))

theorem extract {d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (id' : Γ ⊢[PRAAx] integerMatrix D p)
    (h : Γ ⊢[PRAAx] matEq (matMul S D p p p) (scaleMat (natCode d) (identityMat p) p p) p p)
    (iv : Γ ⊢[PRAAx] integerRect V p one) (ia : Γ ⊢[PRAAx] integerRect A one one)
    (ib : Γ ⊢[PRAAx] integerRect B p one)
    (eq : Γ ⊢[PRAAx] matEq X
      (matAdd (matMul V A p one one) (matMul S B p p one) p one) p one) :
    Γ ⊢[PRAAx] lt (digit A d) d ⋏ integerRect (rest D V A B p d) p one ⋏
      matEq X (matAdd (term V (digit A d) p) (matMul S (rest D V A B p d) p p one) p one) p one := by
  have split := RationalScalarDigit.split ia hd
  refine .andI split.andE₁ (.andI (integer_add (integer_mul id' (integer_mul iv split.andE₂.andE₁)) ib) ?_)
  have main := matEq_trans (matMul_congr_right V p one one split.andE₂.andE₂)
    (matMul_add_right _ _ _ _ _ _)
  have shift := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode d) V (quotient A d) p one one)
    (matEq_symm (transfer h))
  have row := matEq_trans main (matAdd_congr_matEq (matEq_refl _ p one) shift)
  refine matEq_trans eq (matEq_trans (matAdd_congr_matEq row (matEq_refl _ p one)) ?_)
  exact matEq_trans (matAdd_assoc _ _ _ p one)
    (matAdd_congr_matEq (matEq_refl _ p one) (matEq_symm (matMul_add_right _ _ _ _ _ _)))

#print axioms transfer
#print axioms extract

end LeanProofs.IPRA.Analysis.RationalCosetCode
