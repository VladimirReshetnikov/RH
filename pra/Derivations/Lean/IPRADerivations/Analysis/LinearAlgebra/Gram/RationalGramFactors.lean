import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear

/-! # Successive Gram determinant factors from the original columns

Each residual is computed against the unmodified earlier columns.
The first two leading Gram matrices must have positive pivots.
The last residual may have dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.RationalGramFactors

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matEq_hcatMat)
open RationalColumnShear (determinant_add)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra (matEq_refl matEq_symm determinant_congr_matEq)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalSplit (determinant_split_symm)
open RationalResidualBlock (coefficients residual reconstruction residual_orthogonal)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (positivePivots symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def disc (H X b p : PTm n) := determinant (metricGram H X b p) p
ipra_subst disc [subst_determinant,subst_metricGram]

theorem two_blocks (H X Y b p q : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b)
    (px : Γ ⊢[PRAAx] positivePivots (metricGram H X b p) p) :
    Γ ⊢[PRAAx] rationalEq (disc H (hcatMat X Y b p q) b (p+q))
      (multiply (disc H X b p) (disc H (residual H X Y b p q) b q)) := by
  have recov := matEq_hcatMat (matEq_refl X b p) (reconstruction (Γ := Γ) H X Y b p q)
  have gram := metricGram_congr_matEq (matEq_refl H b b) (matEq_symm recov)
  refine rationalEq_trans (determinant_congr_matEq _ _ _ gram) ?_
  refine rationalEq_trans (determinant_add H X _ (coefficients H X Y b p q) b p q) ?_
  exact determinant_split_symm H X _ b p q sh (residual_orthogonal H X Y b p q sh px)

theorem three_blocks (H X Y Z b p q r : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b)
    (px : Γ ⊢[PRAAx] positivePivots (metricGram H X b p) p)
    (pxy : Γ ⊢[PRAAx] positivePivots (metricGram H (hcatMat X Y b p q) b (p+q)) (p+q)) :
    let W := hcatMat X Y b p q
    Γ ⊢[PRAAx] rationalEq (disc H (hcatMat W Z b (p+q) r) b (p+q+r))
      (multiply (multiply (disc H X b p) (disc H (residual H X Y b p q) b q))
        (disc H (residual H W Z b (p+q) r) b r)) :=
  rationalEq_trans (two_blocks H _ Z b (p+q) r sh pxy)
    (rationalEq_multiply_congr (two_blocks H X Y b p q sh px) (rationalEq_refl _))

#print axioms three_blocks

end LeanProofs.IPRA.Analysis.RationalGramFactors
