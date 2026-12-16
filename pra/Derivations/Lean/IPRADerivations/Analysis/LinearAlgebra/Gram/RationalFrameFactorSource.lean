import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRigid

/-! # Transport of source forms at a fixed level -/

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

def atLevel (G H B A M q : PTm n) :=
  integerMatrix A q ⋏
    matEq B (matAdd (identityMat q) (scaleMat (natCode M) A q q) q q) q q ⋏
    matEq (metricGram G B q q) H q q

ipra_subst atLevel [subst_integerMatrix,subst_matEq,subst_matAdd,subst_identityMat,
  subst_scaleMat,subst_natCode,subst_metricGram]

theorem factor_atLevel (l : Γ ⊢[PRAAx] special W L D M q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (x : Γ ⊢[PRAAx] integerMatrix X q) (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X q) q)
    (a : Γ ⊢[PRAAx] integerMatrix A q)
    (e : Γ ⊢[PRAAx] matEq (matSub Y X q q) (scaleMat (natCode M) A q q) q q)
    (gx : Γ ⊢[PRAAx] matEq (metricGram W X q q) G q q)
    (gy : Γ ⊢[PRAAx] matEq (metricGram W Y q q) H q q)
    (f : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) B q q q) Y q q) :
    Γ ⊢[PRAAx] atLevel G H B (factorStep L D X A q) M q :=
  .andI (factorStep_integral l x inv a) (.andI (factor_level l nz e f)
    (factor_metric l.andE₂.andE₂.andE₂ gx gy f))

theorem middle_atLevel
    (h : Γ ⊢[PRAAx] atLevel (metric G p b) (metric H p b) B A M (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul B (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p) :
    Γ ⊢[PRAAx] atLevel G H (midBlock B p b) (midBlock A p b) M b :=
  .andI (midBlock_integral (p := p) (b := b) h.andE₁)
    (.andI (midBlock_level h.andE₂.andE₁) (midBlock_gram h.andE₂.andE₂ fix))

#print axioms factor_atLevel
#print axioms middle_atLevel

end LeanProofs.IPRA.Analysis.RationalSplitColumn
