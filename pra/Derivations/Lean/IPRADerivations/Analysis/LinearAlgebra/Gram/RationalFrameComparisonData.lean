import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameBallot

/-! # Separate the geometric frame conditions from the minimum comparisons -/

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

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

variable {D : Data n} {X Y : Lift n} {U V : OrbitMap n}
variable {W M R T p b s t h m k : PTm n}

def inputs (D : Data n) (X Y : Lift n) (W M p b t h : PTm n) :=
  lt two M ⋏ definite D X b ⋏ reference D p b t ⋏
    admissible D X W M p b t h ⋏ admissible D Y W M p b t h

theorem tests_of_ranked
    (data : Γ ⊢[PRAAx] inputs D X Y W M p b t h)
    (u : Γ ⊢[PRAAx] respects D.action D.action U.matrix (p+(b+p)) h)
    (v : Γ ⊢[PRAAx] respects D.action D.action V.matrix (p+(b+p)) h)
    (rank : Γ ⊢[PRAAx] (ballot D X Y U V W M R T p b s h).ranked X.index Y.index m k) :
    Γ ⊢[PRAAx] tests D X Y U V W M R T p b s t h m k := by
  unfold inputs at data
  ipra_rcases data as ⟨level,pos,ref,left,right⟩
  exact .andI level (.andI pos (.andI ref (.andI left (.andI right
    (.andI u (.andI v (order_of_ranked rank)))))))

#print axioms tests_of_ranked

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
