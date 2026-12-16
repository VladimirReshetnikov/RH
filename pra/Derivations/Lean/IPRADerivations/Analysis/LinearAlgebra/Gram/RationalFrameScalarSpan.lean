import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFixedPadding
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorAllowed

/-! # Recover the full first coordinate block from a padded frame -/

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

open RationalSymmetricFactorization (symmetric positivePivots)

namespace OrbitMap

variable {U V : OrbitMap n} {R T s Z t J K r : PTm n}

variable {S E F P O C h d : PTm n}

/-- The extended source frame and the padding columns generate the first
summand. The representative sends the padding into the first summand. -/
def padded (S E X Z P O C D p b t d h : PTm n) :=
  let q := p+(b+p)
  respects S E X q h ⋏
    matEq (matMul X P q q d) (stack O (zeroMat b d) (zeroMat p d) p b d) q d ⋏
    matEq (matAdd (matMul (extend E Z q q t h) C q (t*h) p)
      (matMul P D q d p) q p) (headIn p b) q p

ipra_subst padded [subst_respects,subst_matEq,subst_matMul,subst_stack,subst_zeroMat,
  subst_matAdd,subst_extend,subst_headIn]

theorem fixed_head_of_padded
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X (p+(b+p))))
    (z : Γ ⊢[PRAAx] matEq (matMul (rightFactor U.matrix V.matrix X Y (p+(b+p)))
      Z (p+(b+p)) (p+(b+p)) t) Z (p+(b+p)) t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (rightFactor U.matrix V.matrix X Y q) (headIn p b) q q p)
      (headIn p b) q p := by
  have lin := right_respects (special_nonzero u.andE₁) nz lu lv x.andE₁ y.andE₁
  have pad := fixed_padding u v nz x.andE₂.andE₁ y.andE₂.andE₁
  exact fixed_common_extension lin z pad x.andE₂.andE₂ y.andE₂.andE₂

#print axioms fixed_head_of_padded

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
