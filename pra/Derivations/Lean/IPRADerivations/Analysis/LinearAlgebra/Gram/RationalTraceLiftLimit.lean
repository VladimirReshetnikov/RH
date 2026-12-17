import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneLift

/-! # An integral lift with invertible projection and bounded discriminant

Keep the same columns in the joint kernel, the inverse equation and
the index estimate. The trace determinant is measured at the square
dimension of the exchanged coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalBorderMetric (cross reduced)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph.Coordinates (traceBorder)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric traceForm)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T P N g s u h X V a I M z : PTm n}

def liftBound (R L H V d q b I cap : PTm n) :=
  let Y := matMul L V b d b
  let D := disc H Y b b
  integerRect V d b ⋏ matEq (matMul R V q d b) (zeroMat q b) q b ⋏
    matEq (matMul (ratInv Y b) Y b b b) (identityMat b) b b ⋏
    le one I ⋏ nonzero D ⋏ le (pw I two*magnitude D) (cap*denominatorOf D)

private theorem reindex_kernel {d b m R q : PTm n}
    (size : Γ ⊢[PRAAx] m ≐ b)
    (iv : Γ ⊢[PRAAx] integerRect V d m)
    (ker : Γ ⊢[PRAAx] matEq (matMul R V q d m) (zeroMat q m) q m) :
    Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V q d b) (zeroMat q b) q b := by
  ipra_rw [← size] using [subst_integerRect,subst_matMul,subst_matEq,subst_zeroMat]
  exact .andI iv ker

def planeBound (P N T g s u h X V I M : PTm n) :=
  let d := u*h
  let p := g*h
  let r := s*h
  let x := coordinates P N g s h
  let y := x.compose X p h d r
  let H := blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) p h
  liftBound (x.system y r r d) (x.exchangeWith y p h d) H V d (r+r) (p+h) I
    (pw M two*pw (magnitude (determinant T h)) (g+one))

theorem plane_limit (width : Γ ⊢[PRAAx] a ≐ s*h)
    (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (sk : Γ ⊢[PRAAx] symmetric (traceBorder T N h) (h+h))
    (nk : Γ ⊢[PRAAx] nonzero (determinant (traceBorder T N h) (h+h)))
    (hm : Γ ⊢[PRAAx] le one M) (hz : Γ ⊢[PRAAx] le one z) :
    let d := u*h
    let p := g*h
    let m := (g+one)*h
    let G := traceForm T (lattice N g s h) u h
    let K := traceBorder T N h
    let Δ := magnitude (determinant T h)
    let D := determinant (reduced G K (sourceLast X p h a d) V d (h+h) m) m
    (Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d) →
    (Γ ⊢[PRAAx] integerRect V d m) →
    (Γ ⊢[PRAAx] matEq (cross G (sourcePair X p h a d) V d (a+a) m) (zeroMat (a+a) m) (a+a) m) →
    (Γ ⊢[PRAAx] pw (I*z) two*magnitude D ≐ pw M two*pw Δ (g+one)*denominatorOf D) →
    (Γ ⊢[PRAAx] planeBound P N T g s u h X V I M) := by
  intro d p m G K Δ D iso iv perp raw
  have size : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  ipra_rcases plane_lift width pos dim st nt hn norm nx sk nk iso perp as ⟨ker,gram⟩
  have both := reindex_kernel size iv ker
  have bound := RationalJacobi.gram_limit size hm nt hz (determinant_congr_matEq _ _ m gram) raw
  exact .andI both.andE₁ (.andI both.andE₂ bound)

#print axioms plane_limit

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
