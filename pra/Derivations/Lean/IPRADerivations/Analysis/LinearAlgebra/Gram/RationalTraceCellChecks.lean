import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionReady

/-! # Verify a cell at the fixed clearing power

Build the section from the two shared tails. Its action and lift
use the original index and the cleared leading minor. The stored matrix
may be selected by a program. Transfer the bound by its code equality
before computing the action, graph and projection checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (tailBlock minorBlock)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMetricGraph (unitTop)
open RationalPrimeValuation (nonzero)
open RationalDeterminantOrder (diagLe)
open RationalPositiveDefiniteInverse (ratInv)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n}
variable {x : CutData n} {N f u X P A m k R D R' D' L₁ L₂ V₀ : PTm n}

theorem cell_checks {V : PTm n} (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (pow : Γ ⊢[PRAAx] unitTop p.E (two*f))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*(two*f))))
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*(two*f))) (u*(two*f)))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one (two*f) P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) z.motion)
    (values : l.R = z.testValues p.g u (two*f) N)
    (kept : let h := two*f
            l.W = retain (monus p.g one*h) h (z.blocks*h+z.blocks*h))
    (image : let h := two*f
             l.G = positiveImage (jointProjection z.chart (z.blocks*h) h (u*h)) X N p.g z.blocks h (u*h) (p.g*h) (z.blocks*h+h))
    (gens : let h := two*f
            l.Y = frameImage (jointProjection z.chart (z.blocks*h) h (u*h)) X p.g z.blocks h (u*h) (z.blocks*h+h) l.m)
    (blocks : p.blocks = p.g)
    (rowWidth : p.width = z.blocks*(two*f)+two*f)
    (form : p.form = retainedForm N (monus p.g one*(two*f)) (two*f))
    (width : Γ ⊢[PRAAx] m+k ≐ z.blocks*(two*f))
    (cols : Γ ⊢[PRAAx] m ≐ x.rank*(two*f))
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (term : Γ ⊢[PRAAx] x.term ≐ zero)
    (count : l.m = TraceLift.firstWidth (z.imageRank p.g u (two*f) X) (u*(two*f)) (two*x.rank*f)) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let d := u*h
    let j := p.g*h
    let w := m+k
    let F := inclusions j h w
    let B := sourceColumns z.motion j h w d
    let c₀ := rows (middleChange P N (monus p.g one*h) h) j h w
    let W := (c₀.compose z.motion j h d w).products F N h w d
    let Z := c₀.products B N h w d
    let M := magnitude (determinant (minorBlock Z m k h) m)
    let τ := sourceIndex X p.g z.blocks u h
    let O := retractPositive P (monus p.g one*h) h
    (Γ ⊢[PRAAx] V ≐ cellSection G F B R' R d m k) →
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G z.motion (u*h) (u*h)) G (u*h) (u*h)) →
    (Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h) →
    (Γ ⊢[PRAAx] x.index ≐ pw N h) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*M) →
    (Γ ⊢[PRAAx] le one l.scale ⋏ pw l.scale two ≐ pw (magnitude (determinant T h)) (p.g+one)) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock R' m k) (zeroMat h k) w h k) d (w+h) k)
      (matMul F (vcatMat D' (zeroMat h k) w h k) d (w+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock R m k) (zeroMat h k) w h k) (u*h) (w+h) k)
      (matMul B (vcatMat D (zeroMat h k) w h k) (u*h) (w+h) k) (u*h) k) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat L₁ (identityMat h) w h h) (u*h) (w+h) h)
      (matMul F (vcatMat L₂ V₀ w h h) (u*h) (w+h) h) (u*h) h) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock W m k h) m)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Z m k h) m)) →
    p.sectionReady Γ l x z V O u N f X τ := by
  intro h T G d j w F B c₀ W Z M τ O code norm iso cap idx minor scale tail rev last left right
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have calculated := cell_section P field pow hh size pos hn width cols lin motion nx inv
    norm iso tail rev last left right
  have bound : Γ ⊢[PRAAx] planeBound P N T p.g z.blocks u h z.motion V (τ*one) M :=
    liftBound_congr code calculated
  have data := plane_of_source hf hn field chart motion pos size ix sim lin values kept
    image gens blocks form width right cols clear term count norm iso cap
    (idx.eqTrans (Common.mul_one_right _).eqSymm) minor scale bound rev last
  have sectionProof := plane_has_section chart field hn pos size sim lin norm iso bound
  dsimp only [sectionReady]
  rw [FrameModel.sectionAction_plane u V chart,TraceDiagram.onSection_plane (p := p) l X u V chart]
  refine ⟨sectionProof, data.andE₁, ?_⟩
  rw [blocks,rowWidth]
  exact ⟨_, data.andE₂⟩

#print axioms cell_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
