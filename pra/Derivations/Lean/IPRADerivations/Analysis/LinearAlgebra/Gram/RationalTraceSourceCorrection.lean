import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceMaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointCorrection

/-! # Compute all five matrices for a transition from one image test

The ambient block is restricted to the simultaneous kernel of the
difference and the selected forms. Both blocks then use the same
correction. The image condition follows from any solution. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.FrameMaps

open_ipra
open RationalBlockMatrices (subMat vcatMat)
open RationalIntegralPlane (sourcePair standardColumns)
open RationalIntegralProjection (targetColumns)
open RationalInnerInverse (jointTest jointCorrection coordinates kernel necessary_blocks two_blocks solve_stack)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x : Side n}
variable {X p h r d E F Q O H U V b j t e : PTm n}

def fits (X p h r : PTm n) (x : Side n) (E F Q O H U V b j t e d : PTm n) :=
  let A := targetColumns F (standardColumns p h r d) t d r x.generators
  let R := vcatMat (matSub U V b b) (forms H x.tests b e) b e b
  jointTest Q (sourcePair X p h r d) F A (matMul E O d j b) R d d (r+r) t x.generators b (b+e)

def compute (X p h r : PTm n) (x : Side n) (E F Q O H U V b j t e d : PTm n) : FrameMaps n :=
  let A := targetColumns F (standardColumns p h r d) t d r x.generators
  let R := vcatMat (matSub U V b b) (forms H x.tests b e) b e b
  let B := sourcePair X p h r d
  let C := matMul E O d j b
  let K := jointCorrection Q F A C R d d t x.generators b (b+e)
  let D := matSub Q (matMul K F d t d) d d
  let W := matMul D C d d b
  let L := RationalInnerInverse.correction W R d (b+e) b
  ⟨coordinates B (matMul D A d d x.generators) d (r+r) x.generators, K,
    coordinates B (matMul W (kernel R (b+e) b) d b b) d (r+r) b,
    subMat L zero zero d b, subMat L zero b d e⟩

theorem fits_of_tests {s : FrameMaps n}
    (ok : Γ ⊢[PRAAx] s.tests X p h r x E F Q O H U V b j t e d) :
    Γ ⊢[PRAAx] fits X p h r x E F Q O H U V b j t e d :=
  necessary_blocks ok.andE₁ ok.andE₂

theorem computed (ok : Γ ⊢[PRAAx] fits X p h r x E F Q O H U V b j t e d) :
    let s := compute X p h r x E F Q O H U V b j t e d
    Γ ⊢[PRAAx] s.tests X p h r x E F Q O H U V b j t e d := by
  intro s
  have pair := two_blocks ok
  exact .andI pair.andE₁ (solve_stack pair.andE₂)

#print axioms fits_of_tests
#print axioms computed

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.FrameMaps
