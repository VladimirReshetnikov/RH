import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedImage

/-! # The two images associated to an integral frame

Project the embedded positive coordinates and the chosen generators
of the standard isotropic block by the same row matrix. Only the
rank of the second image has to fit the generator allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (subst_vcatMat subst_hcatMat subst_subMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)
open RationalMatrixAlgebra

namespace RationalIntegralProjection

ipra_subst paddedSection [subst_hcatMat,subst_sectionOf,subst_zeroMat,subst_rank]
ipra_subst targetColumns [subst_matMul,subst_paddedSection]

end RationalIntegralProjection

namespace RationalIntegralPlane

open RationalIntegralProjection (rank targetColumns realizesTarget subst_targetColumns)

ipra_subst inclusions [subst_vcatMat,subst_zeroMat,subst_lower,subst_upper]
ipra_subst standardColumns [subst_matNeg,subst_subMat,subst_inclusions]

variable {n : ℕ} {Γ : List (Fm PTm n)} {N g t h X C d m j w G Y : PTm n}

def positiveImage (C X N g t h d j w : PTm n) :=
  let E := insertPositive N (monus g one*h) h (t*h+t*h)
  matMul (matMul C X w d d) E w d j

def frameImage (C X g t h d w m : PTm n) :=
  let F := matMul C X w d d
  let S := standardColumns (g*h) h (t*h) d
  matMul F (targetColumns F S w d (t*h) m) w d m

ipra_subst positiveImage [subst_matMul,subst_insertPositive,one]
ipra_subst frameImage [subst_matMul,subst_targetColumns,subst_standardColumns]

theorem computed_images (pos : G = positiveImage C X N g t h d j w)
    (frame : Y = frameImage C X g t h d w m)
    (size : Γ ⊢[PRAAx] le (rank (matMul (matMul C X w d d)
      (standardColumns (g*h) h (t*h) d) w d (t*h)) w (t*h)) m) :
    let E := insertPositive N (monus g one*h) h (t*h+t*h)
    let F := matMul C X w d d
    Γ ⊢[PRAAx] matEq (matMul F E w d j) G w j ⋏
      realizesTarget F (standardColumns (g*h) h (t*h) d) Y w d (t*h) m := by
  intro E F
  rw [pos,frame]
  exact .andI (matEq_refl _ w j) (.andI size (matEq_refl _ w m))

#print axioms computed_images

end RationalIntegralPlane

end LeanProofs.IPRA.Analysis
