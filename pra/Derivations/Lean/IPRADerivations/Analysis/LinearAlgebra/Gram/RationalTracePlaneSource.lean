import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellCount
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelProjection

/-! # Check a shared-column plane lift on the original source

The retained metric and projection, the integral test rows, the
generator map and all corrections are computed on the given chart.
The reverse tail proves that the stored generator count is exact.
The same complementary section is used for the action and volume. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (tailBlock)
open RationalIntegralBlocks (integer_basis_trace)
open RationalMetricPairing (isometry_nonzero)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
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
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n}
variable {x : CutData n} {N f u X P A V M τ i m k R D L₁ L₂ V₀ : PTm n}

theorem plane_of_source (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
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
    (form : p.form = retainedForm N (monus p.g one*(two*f)) (two*f))
    (width : Γ ⊢[PRAAx] m+k ≐ z.blocks*(two*f))
    (hm : Γ ⊢[PRAAx] le one M)
    (cols : Γ ⊢[PRAAx] m ≐ x.rank*(two*f))
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (term : Γ ⊢[PRAAx] x.term ≐ zero)
    (count : l.m = TraceLift.firstWidth (z.imageRank p.g u (two*f) X) (u*(two*f)) (two*x.rank*f)) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let U := planeAction P N p.g z.blocks u h z.motion V
    let L := generatorMap z X p.g u h l.m
    let y := p.planeGraph l P N z.blocks u h z.motion V L
    let O := retractPositive P (monus p.g one*h) h
    let j := p.g*h
    let t := z.blocks*h+h
    let a := p.moving U N h
    let c := y.recoverCorrections a (p.metric N h) (p.joint h) O j t f
    let w := m+k
    let F := inclusions j h w
    let B := sourceColumns z.motion j h w (u*h)
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G z.motion (u*h) (u*h)) G (u*h) (u*h)) →
    (Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h) →
    (Γ ⊢[PRAAx] x.index ≐ pw N h*i) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*M) →
    (Γ ⊢[PRAAx] le one l.scale ⋏ pw l.scale two ≐ pw (magnitude (determinant T h)) (p.g+one)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g z.blocks u h z.motion V (τ*i) M) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock R m k) (zeroMat h k) w h k) (u*h) (w+h) k)
      (matMul B (vcatMat D (zeroMat h k) w h k) (u*h) (w+h) k) (u*h) k) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat L₁ (identityMat h) w h h) (u*h) (w+h) h)
      (matMul F (vcatMat L₂ V₀ w h h) (u*h) (w+h) h) (u*h) h) →
    (Γ ⊢[PRAAx] le (z.imageRank p.g u h X) (two*x.rank*f) ⋏
      p.action N h U ⋏ y.checks x a c (p.metric N h) (p.joint h) O j t τ p.clearing N f) := by
  intro h T G U L y O j t a c w F B norm iso cap idx minor scale sectionBound rev last
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have sizes := plane_sizes x.minor hh field hn pos size width sim lin cap norm iso sectionBound last
  have metric := FrameModel.compute_projection chart pos size field.andE₁.andE₁ hn
    (basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁) field.andE₂.andE₂.andE₂.andE₂ sim norm
  ipra_rcases metric as ⟨_,_,_,symm,_,shared⟩
  have common : Γ ⊢[PRAAx] z.sharedProjection l.W (p.metric N h) (p.joint h) O p.g u h j := by
    unfold joint
    rw [kept,blocks,form]
    exact shared
  have trace := integer_basis_trace field.andE₂.andE₁ field.andE₂.andE₂.andE₂.andE₁ field.andE₂.andE₂.andE₁
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁)
    field.andE₂.andE₂.andE₂.andE₂
  ipra_rcases lattice_data N field.andE₁.andE₁.andE₁ pos size as ⟨_,ig,unit⟩
  have nz := isometry_nonzero (trace_nonsingular trace ig nt unit) iso
  have small := plane_rank (P := P) A pos size width motion nz rev
  rw [← chart] at small
  have room : Γ ⊢[PRAAx] le (z.imageRank p.g u h X) (two*x.rank*f) :=
    le_congr (.eqRefl _) (cols.eqTrans (show Γ ⊢[PRAAx] x.rank*(two*f) ≐ two*x.rank*f by
      ipra_ring)) small
  have exactCount := FrameModel.cell_count (l := l) (z := z) count room
  have bound := le_congr (.eqRefl _) exactCount.andE₁.eqSymm (le_refl _)
  have rows := plane_motion hn field chart motion pos size ix sim lin values kept image gens common
    bound norm iso sectionBound
  refine .andI room (.andI sizes.andE₁ (plane_checks hn hm field exactCount.andE₂ rows.andE₁ clear term idx minor scale
    sectionBound sizes.andE₂ ?_ rows.andE₂))
  unfold joint
  rw [blocks,form]
  exact symm

#print axioms plane_of_source

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
