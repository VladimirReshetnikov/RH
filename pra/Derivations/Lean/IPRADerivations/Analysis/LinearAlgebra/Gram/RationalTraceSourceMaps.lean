import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameInput

/-! # Construct the span and projection data on a source pair

Select the initial generators in the standard isotropic block. Extend
their coordinates by zero on the other block. The same zero extension
works for the projected values because the second block maps to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matMul_hcat_vcat matMul_zero_right matAdd_zero_right
  matAdd_congr_matEq zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_hcat integer_zero integer_mul)
open RationalIntegralPlane (sourcePair standardColumns source_integral source_image)
open RationalIntegralProjection (paddedMap paddedSection targetColumns realizesTarget target_expansion)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)

structure FrameMaps (n : ℕ) where
  image : PTm n
  correction : PTm n
  ambient : PTm n
  difference : PTm n
  test : PTm n

namespace FrameMaps

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : Side n}
variable {X p h r d E F P Q O H U V b j t e : PTm n}

def input (s : FrameMaps n) (X p h r d m k F G t : PTm n) : FrameInput n :=
  let S := standardColumns p h r d
  let Z := targetColumns F S t d r m
  let W := hcatMat (paddedMap (matMul G S t d r) t r k) (zeroMat k r) k r r
  let C := vcatMat (paddedSection (matMul F S t d r) t r m) (zeroMat r m) r r m
  ⟨⟨Z,sourcePair X p h r d,r+r,W,C,s.image,s.correction⟩,s.ambient,s.difference,s.test⟩

def tests (s : FrameMaps n) (X p h r : PTm n) (x : Side n)
    (E F Q O H U V b j t e d : PTm n) :=
  let m := x.generators
  let S := standardColumns p h r d
  let B := sourcePair X p h r d
  let A := targetColumns F S t d r m
  let D := matSub Q (matMul s.correction F d t d) d d
  matEq (matMul D A d d m) (matMul B s.image d (r+r) m) d m ⋏
    FrameSpan.modulo D E O B s.ambient s.difference s.test
      (matSub U V b b) (forms H x.tests b e) d j b (r+r) e

theorem checks {s : FrameMaps n}
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (ix : Γ ⊢[PRAAx] integerMatrix (ratInv X d) d)
    (kill : Γ ⊢[PRAAx] matEq (matMul P (standardColumns p h r d) t d r) (zeroMat t r) t r)
    (left : Γ ⊢[PRAAx] realizesTarget F (standardColumns p h r d) x.target t d r x.generators)
    (right : Γ ⊢[PRAAx] realizesTarget (matMul P X t d d) (standardColumns p h r d)
      y.target t d r y.generators)
    (ok : Γ ⊢[PRAAx] s.tests X p h r x E F Q O H U V b j t e d) :
    Γ ⊢[PRAAx] (s.input X p h r d x.generators y.generators F (matMul P X t d d) t).checks x y E F
      (matMul P X t d d) Q O H U V b j t e d := by
  dsimp only [tests] at ok
  ipra_rcases ok as ⟨img,src⟩
  have ic := (target_expansion left).andE₁
  have proj := left.andE₂
  ipra_rcases (target_expansion right).andE₂ as ⟨iv,first⟩
  have cols := source_integral dim ix
  refine .andI (integer_mul cols.andE₁ ic) (.andI proj (.andI cols.andE₂
    (.andI (integer_hcat iv (integer_zero _ _)) (.andI (source_image nx kill first)
      (.andI ?_ (.andI img src))))))
  exact matEq_symm (matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ _ _)))

#print axioms checks

end FrameMaps
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
