import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # An index bound for congruence kernels

Write W S = C R. If [S; −R] has an integral left inverse U,
the stacked square matrix with rows U and [W C] has integral
determinant. Its absolute value times |det S| is |det C|.
For q congruences modulo M this gives the bound M^q. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat vcatMat subst_vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegerDivisor (determinant_bound)
open RationalIntegralBlocks (integerRect subst_integerRect integer_hcat integer_stack integer_border)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U W C S R p q N M r : PTm n}

theorem kernel_index
    (iu : Γ ⊢[PRAAx] integerRect U p (p+q)) (iw : Γ ⊢[PRAAx] integerRect W q p)
    (ic : Γ ⊢[PRAAx] integerMatrix C q) (is : Γ ⊢[PRAAx] integerMatrix S p)
    (inv : Γ ⊢[PRAAx] matEq (matMul U (vcatMat S (matNeg R q p) p q p) p (p+q) p)
      (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul W S q p p) (matMul C R q q p) q p)
    (det : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode N))
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (magnitude (determinant S p)) N ⋏ nonzero (determinant S p) := by
  have int := integer_stack U (hcatMat W C q p q) p q iu (integer_hcat iw ic)
  have prod := kernel_product U (hcatMat W C q p q) S _ C p q inv
    (annihilate W C S R p q eq) (recover_last W C p q)
  exact determinant_bound int is prod det hn

theorem level_cost
    (hm : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le q r)
    (iu : Γ ⊢[PRAAx] integerRect U p (p+q)) (iw : Γ ⊢[PRAAx] integerRect W q p)
    (is : Γ ⊢[PRAAx] integerMatrix S p)
    (inv : Γ ⊢[PRAAx] matEq (matMul U (vcatMat S (matNeg R q p) p q p) p (p+q) p)
      (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul W S q p p) (scaleMat (natCode M) R q p) q p) :
    Γ ⊢[PRAAx] le (magnitude (determinant S p)) (pw M r) := by
  have rows := matEq_trans eq (matEq_symm (scalar_rows M R p q))
  have index := kernel_index iu iw (integer_border M q) is inv rows (border_abs M q) (pw_one_le hm q)
  exact le_trans index.andE₁ (pw_le_pw_exp hm hq)

#print axioms kernel_index
#print axioms level_cost

/-- For the index estimate only the retraction, the coefficients
and the change of basis must be integral. The quotient R can
be rational throughout this argument. -/
def levelRestriction (M S p r W R U q : PTm n) :=
  le q r ⋏ integerMatrix S p ⋏ integerRect W q p ⋏ integerRect U p (p+q) ⋏
  matEq (matMul W S q p p) (scaleMat (natCode M) R q p) q p ⋏
  matEq (matMul U (vcatMat S (matNeg R q p) p q p) p (p+q) p) (identityMat p) p p

ipra_subst levelRestriction [subst_integerMatrix,subst_integerRect,subst_matEq,subst_matMul,
  subst_scaleMat,subst_natCode,subst_vcatMat,subst_matNeg,subst_identityMat]

theorem restriction_bound (hm : Γ ⊢[PRAAx] le one M)
    (data : Γ ⊢[PRAAx] levelRestriction M S p r W R U q) :
    Γ ⊢[PRAAx] integerMatrix S p ⋏ le (magnitude (determinant S p)) (pw M r) := by
  unfold levelRestriction at data
  ipra_rcases data as ⟨hq,is,iw,iu,eq,inv⟩
  exact .andI is (level_cost hm hq iu iw is inv eq)

#print axioms restriction_bound

end LeanProofs.IPRA.Analysis.RationalKernelProduct
