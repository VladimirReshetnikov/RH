import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftChecks

/-! # Derive the trace volume bound and index positivity from the frame model -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc subst_disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates columnIndex liftImage)
open RationalMetricGraph.Coordinates (model)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open TracePair (frameMinor)

namespace FrameModel

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B J C p b d u N f : PTm n}

/-- Identify the selected term's data with the image, index and minor of the same chart. -/
def realizesAt (z : FrameModel n) (l : TraceLift n) (x : CutData n) (B J C p b d u N f cap : PTm n) :=
  let h := two*f
  z.checksAt B J C p h d u N cap ⋏
    l.F ≐ z.image p h d ⋏ l.L ≐ ratInv l.F b ⋏
    x.index ≐ z.index B d u h ⋏ x.minor ≐ z.minor p h d N ⋏
    le (rank (vcatMat l.A l.C l.a b l.m) (l.a+b) l.m) (two*x.rank*f)

def realizes (z : FrameModel n) (l : TraceLift n) (x : CutData n) (B J C p b d u N f : PTm n) :=
  z.realizesAt l x B J C p b d u N f (pw l.scale two)

theorem realizes_of_cap {z : FrameModel n} {l : TraceLift n} {x : CutData n} {cap : PTm n}
    (eq : Γ ⊢[PRAAx] pw l.scale two ≐ cap)
    (ok : Γ ⊢[PRAAx] z.realizesAt l x B J C p b d u N f cap) :
    Γ ⊢[PRAAx] z.realizes l x B J C p b d u N f :=
  .andI (checks_of_cap eq ok.andE₁) ok.andE₂

theorem volume {z : FrameModel n} {l : TraceLift n} {x : CutData n}
    (hn : Γ ⊢[PRAAx] le one N) (ib : Γ ⊢[PRAAx] integerRect B d u)
    (size : Γ ⊢[PRAAx] b ≐ p+two*f)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p (two*f)) (p+two*f)))
    (ok : Γ ⊢[PRAAx] z.realizes l x B J C p b d u N f) :
    Γ ⊢[PRAAx] l.volume x (blockDiagMat J C p (two*f)) b (frameIndex B d u) f ⋏ le one x.index := by
  dsimp only [realizes,realizesAt] at ok
  ipra_rcases ok as ⟨modelData,im,inv,idx,minor,rk⟩
  have est := estimate hn ib nz modelData
  dsimp only [TraceLift.volume]
  refine .andI (.andI ?_ (.andI rk ?_)) ?_
  · ipra_rw [inv,im,size] using [subst_matEq,subst_matMul,RationalPositiveDefiniteInverse.subst_ratInv,
      subst_identityMat]
    exact est.andE₁
  · ipra_rw [idx,im,size,minor] using [subst_magnitude,subst_denominatorOf,subst_disc]
    exact est.andE₂.andE₂
  · exact le_congr (.eqRefl _) idx.eqSymm est.andE₂.andE₁

#print axioms realizes_of_cap
#print axioms volume

end FrameModel

end LeanProofs.IPRA.Analysis.PairedDiscriminants
