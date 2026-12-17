import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePulledIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceIntegral

/-! # Read the leading minor before the positive action

Use the actual source product at the full width. The cut determines
only which rows and columns to keep. The positive transport fixes
the inclusions, and the scaled projection removes the similarity. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBorderedColumns (minorBlock minor_code)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u g s h j k X Y A : PTm n}

theorem source_minor (P : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s)) (width : Γ ⊢[PRAAx] j+k ≐ s*h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h))) :
    let w := j+k
    let d := u*h
    let p := g*h
    let B := sourceColumns Y p h w d
    let C := sourceColumns X p h w d
    let Z := planeMatrix (middleChange P N (monus g one*h) h) B N p h w d
    let M := sourceProducts X N g s h d
    Γ ⊢[PRAAx] matEq B C d (w+h) ⋏
      determinant (minorBlock Z j k h) j ≐ determinant (minorBlock M j k h) j := by
  intro w d p B C Z M
  have base := pulled_eq dim motion nx ny
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  refine .andI ?_ (minor_code ?_)
  · unfold B C w
    ipra_rw [width] using [subst_matEq,subst_sourceColumns]
    exact base
  · unfold Z B w
    ipra_rw [width] using [subst_matEq,subst_planeMatrix,subst_sourceColumns]
    exact source_products P pos total hn base

#print axioms source_minor

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
