import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicShortBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedCyclicCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Projecting cyclic differences through a scaled isometry

The source and target may have different metrics. Only the source
action needs to preserve its metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open RationalIndependentColumns (columnCap cap_congr orthogonal_cap scaled_cap)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H P Z T W m s f a c : PTm n}

theorem scaled_candidates_cap (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G Z m s) (scaleMat c H s s) s s)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero c)
    (e : Γ ⊢[PRAAx] commuting T s f)
    (inv : Γ ⊢[PRAAx] invariantFamily H (identityMat s) T s s f)
    (cap : Γ ⊢[PRAAx] columnCap H W s s a) :
    Γ ⊢[PRAAx] columnCap G (matMul (candidates P Z T m s f) W m s s) m s
      (multiply c (bound a f)) := by
  have eq := matEq_trans (Γ := Γ) (matMul_assoc P (matMul Z (product T s f) m s s) W m m s s)
    (matMul_congr_right P m m s (matMul_assoc Z (product T s f) W m s s s))
  exact cap_congr (matEq_symm eq) (orthogonal_cap gs gp pr
    (scaled_cap _ _ _ _ _ _ _ _ _ sim pos (differences_cap hs hp e inv cap)))

theorem scaled_euclidean (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G Z m s)
      (scaleMat (multiply c c) (identityMat s) s s) s s)
    (e : Γ ⊢[PRAAx] commuting T s f)
    (inv : Γ ⊢[PRAAx] invariantFamily (identityMat s) (identityMat s) T s s f)
    (cap : Γ ⊢[PRAAx] columnCap (identityMat s) W s s a) :
    Γ ⊢[PRAAx] columnCap G (matMul (candidates P Z T m s f) W m s s) m s
      (multiply (multiply c c) (bound a f)) :=
  scaled_candidates_cap gs gp (RationalIdentityMetric.sym _) (RationalIdentityMetric.pivots _)
    pr sim (RationalOrthogonalBasis.square_nonneg c) e inv cap

#print axioms scaled_candidates_cap
#print axioms scaled_euclidean

end LeanProofs.IPRA.Analysis.RationalCyclicAction
