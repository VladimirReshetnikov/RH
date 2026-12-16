import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarSpanPullback

/-! # Recover a lift and its two actions from a matrix and its reduction -/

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

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open OrbitMap (restrictAction subst_restrictAction)
variable {U b p q J : PTm n}

open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

namespace FrameChoice

open OrbitMap (stableMiddle bodyScalar)

/-- The lift carries no separately chosen scalar tables. -/
structure Representative (n : ℕ) where
  index : PTm n
  matrix : PTm n
  reduction : PTm n
  step : PTm n

def Representative.lift (V : Representative n) (D : Data n) (p b h : PTm n) : Lift n :=
  let E := transportedAction D.action V.matrix (p+(b+p)) h
  ⟨V.index, V.matrix, V.reduction, V.step, E, bodyScalar E p b h⟩

variable {D : Data n} {V : Representative n} {W M t : PTm n}

/-- All span and projection equations are checked in the original coordinates.
Y lists the unextended source columns. -/
def imageChecks (D : Data n) (V : Representative n) (W Y M p b t h : PTm n) :=
  let q := p+(b+p)
  let d := D.padWidth
  let O := stack D.padImage (zeroMat b d) (zeroMat p d) p b d
  matrixLift (metric W p b) (metric (inst2 D.forms V.index D.context) p b)
      V.reduction V.matrix V.step M q ⋏
    reducedAt D.decode D.context V.reduction D.columns M q t ⋏
    matEq Y (matMul V.matrix D.columns q q t) q t ⋏
    stableMiddle D.action V.matrix p b h ⋏
    matEq (matMul V.matrix D.pad q q d) O q d ⋏
    matEq (matAdd (matMul (extend D.action Y q q t h) D.frameCoeff q (t*h) p)
      (matMul O D.padCoeff q d p) q p) (matMul V.matrix (headIn p b) q q p) q p

theorem admissible_of_image (ok : Γ ⊢[PRAAx] imageChecks D V W Y M p b t h) :
    Γ ⊢[PRAAx] admissible D (V.lift D p b h) W M p b t h := by
  unfold imageChecks at ok
  ipra_rcases ok as ⟨lift,red,src,stable,pad,span⟩
  have nz := lift.andE₁
  exact .andI lift (.andI red (.andI
    (.andI (transport_respects D.action h nz) (.andI pad (pullback_scalar_span nz src pad span)))
    (OrbitMap.split_of_stable nz stable)))

#print axioms admissible_of_image

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
