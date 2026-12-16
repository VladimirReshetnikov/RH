import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSecondCondition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameObstruction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameTransport

/-! # Comparing a common lattice with the pair using frame transport

The second frame is obtained by a map T congruent to the identity.
On a lift Y killed by the first frame, the divided difference R Y
lies in the span of B. Its coordinates in the saturation are integral,
and the index of B there controls the second image condition. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10400

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalBlockTriangular (matAdd)
open RationalFrameTransport (columns family in_frame)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank selected)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V G H P Q J a b m k p M D I : PTm n}
variable {X N S Z U E R F F' T B C L W K d u : PTm n}

def frameIndex (B d u : PTm n) :=
  magnitude (determinant (RationalFrameIndex.change B d u) (rank B d u))

def transition (V G H P Q E U R F F' T B C L W K a b d m k p u M I : PTm n) :=
  let A := family E V U d a m p
  let s := m+p
  integerRect E d a ⋏ integerRect U d m ⋏ integerRect R d d ⋏
  matEq (matMul F E b d a) G b a ⋏ matEq (matMul F U b d m) P b m ⋏
  matEq (matMul F' E b d a) H b a ⋏ matEq (matMul F' T b d d) F b d ⋏
  matEq (identityMat d) (matAdd T (scaleMat (natCode M) R d d) d d) d d ⋏
  integerRect B d u ⋏ integerRect C k u ⋏
  matEq (matMul F' B b d u) (matMul Q C b k u) b u ⋏
  matEq U (matMul B L d u m) d m ⋏
  matEq (matMul R A d d s)
    (matAdd (matMul B W d u s) (matMul K (matMul F A b d s) d b s) d s) d s ⋏
  le (frameIndex B d u) I

theorem JointLower.frame_cost (low : JointLower Γ V G H P Q J a b b m k p M D)
    (ix : Γ ⊢[PRAAx] integerRect X a p)
    (inv : Γ ⊢[PRAAx] matEq (matMul N X p a p) (identityMat p) p p)
    (span : Γ ⊢[PRAAx] matEq (matMul V S a p p) X a p)
    (iz : Γ ⊢[PRAAx] integerRect Z m p)
    (first : Γ ⊢[PRAAx] matEq (matMul G X b a p) (scaleMat (natCode M) (matMul P Z b m p) b p) b p)
    (tr : Γ ⊢[PRAAx] transition V G H P Q E U R F F' T B C L W K a b d m k p u M I) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc J X a p)) (pw I two*magnitude (disc J X a p)) := by
  unfold transition at tr
  dsimp only at tr
  ipra_rcases tr as ⟨ie,iu,ir,fe,fu,fe',ft,cong,ib,ic,fb,ul,relation,cap⟩
  have h := RationalFrameIndex.spec ib
  dsimp only at h
  ipra_rcases h as ⟨ia,na,id,ka,fixed⟩
  have ij := (selected (Γ := Γ) B d u).andE₂.andE₁
  have img := RationalFrameTransport.image ie iu ix iz fe fu fe' ft cong first
  have ry := in_frame (columns E U Z d m M span) img.andE₂.andE₁ relation
  have w := RationalFrameObstruction.witnesses id ij ic iu iz ir img.andE₁ ka fixed fb ul ry
    img.andE₂.andE₂
  dsimp only at w
  ipra_rcases w as ⟨it,is,eq,back⟩
  exact low.cost ix inv span iz first ia na cap it is eq back

#print axioms JointLower.frame_cost

end LeanProofs.IPRA.Analysis.RationalCommonIndex
