import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan

/-! # Read frame coordinates before either kernel splitting -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open RationalBlockMatrices (hcatMat)
open RationalCommonIndex (frameIndex)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)

/-- The initial image coordinates apply to the inclusion alone.
The second block is read on the common columns after both splittings. -/
structure FrameInput (n : ℕ) extends FrameSpan n where
  ambient : PTm n
  difference : PTm n
  test : PTm n

namespace FrameInput

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : Side n}
variable {P H U V J O b j t e τ T M N f E F G Q d I : PTm n}

def assemble (s : FrameInput n) (x : Side n) (b : PTm n) : FrameSpan n :=
  let W := matMul s.ambient x.cut.common s.width b x.cut.p
  {s.toFrameSpan with image := hcatMat s.image W s.width x.generators x.cut.p}

def index (s : FrameInput n) (d : PTm n) := frameIndex s.columns d s.width

def checks (s : FrameInput n) (x y : Side n) (E F G Q O H U V b j t e d : PTm n) :=
  let m := x.generators
  let k := y.generators
  let w := s.width
  let D := matSub Q (matMul s.correction F d t d) d d
  integerRect s.inclusion d m ⋏ matEq (matMul F s.inclusion t d m) x.target t m ⋏
    integerRect s.columns d w ⋏ integerRect s.values k w ⋏
    matEq (matMul G s.columns t d w) (matMul y.target s.values t k w) t w ⋏
    matEq s.inclusion (matMul s.columns s.coords d w m) d m ⋏
    matEq (matMul D s.inclusion d d m) (matMul s.columns s.image d w m) d m ⋏
    FrameSpan.modulo D E O s.columns s.ambient s.difference s.test
      (matSub U V b b) (forms H x.tests b e) d j b w e

theorem span {s : FrameInput n}
    (side : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (h : Γ ⊢[PRAAx] s.checks x y E F G Q O H U V b j t e d) :
    Γ ⊢[PRAAx] (s.assemble x b).checks x y E F G Q j t d (s.index d) := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨iu,fu,ib,ic,gb,ul,first,src⟩
  have prep := side.andE₁.andE₂.andE₂.andE₂
  have second := FrameSpan.restrict src side.andE₂.andE₂.andE₂.andE₁
    (x.cut.common_zero prep.andE₁) prep.andE₂.andE₁
  have eq := FrameSpan.restore (FrameSpan.combine first second)
  exact .andI iu (.andI fu (.andI ib (.andI ic (.andI gb (.andI ul (.andI eq (le_refl _)))))))

#print axioms span

end FrameInput

end LeanProofs.IPRA.Analysis.PairedDiscriminants
