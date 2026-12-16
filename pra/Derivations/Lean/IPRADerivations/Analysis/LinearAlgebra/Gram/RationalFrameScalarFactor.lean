import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarCancel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFixedSpan

/-! # Extend a fixed frame through a change of scalar coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

variable {U V K J T h Z t : PTm n}

theorem right_respects (nu : Γ ⊢[PRAAx] nonzero (determinant U q))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X q))
    (u : Γ ⊢[PRAAx] respects K K U q h) (v : Γ ⊢[PRAAx] respects K K V q h)
    (x : Γ ⊢[PRAAx] respects K J X q h) (y : Γ ⊢[PRAAx] respects K T Y q h) :
    Γ ⊢[PRAAx] respects J T (rightFactor U V X Y q) q h :=
  respects_transition (product_nonsingular nu nx) (respects_mul u x) (respects_mul v y)

theorem fixed_common_extension {P C D r s E : PTm n}
    (lin : Γ ⊢[PRAAx] respects J T B q h)
    (z : Γ ⊢[PRAAx] matEq (matMul B Z q q t) Z q t)
    (p : Γ ⊢[PRAAx] matEq (matMul B P q q r) P q r)
    (left : Γ ⊢[PRAAx] matEq (matAdd (matMul (extend J Z q q t h) C q (t*h) s)
      (matMul P D q r s) q s) E q s)
    (right : Γ ⊢[PRAAx] matEq (matAdd (matMul (extend T Z q q t h) C q (t*h) s)
      (matMul P D q r s) q s) E q s) :
    Γ ⊢[PRAAx] matEq (matMul B E q q s) E q s :=
  fixed_span (fixed_extension lin z) p left right

#print axioms right_respects
#print axioms fixed_common_extension

end LeanProofs.IPRA.Analysis.RationalSplitColumn
