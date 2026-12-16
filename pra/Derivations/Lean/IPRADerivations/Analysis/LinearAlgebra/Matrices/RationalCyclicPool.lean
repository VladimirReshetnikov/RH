import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicRank

/-! # Projected source and candidate pool for cyclic constraints

The reference projector is orthogonal for the given source metric.
The actual columns only use products of differences. A section
relates the two without being applied to the candidate columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalIndependentColumns (selectedRank selectedProjector selected_projector fixes_selected)
open RationalOrthogonalBasis (absorbCols_kernel_complement absorbGain_le_cols positivePivots_zero)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMetricTraceInequalities (orthProjector)
open RationalMatrixTraceAndProjectors (matTrace)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceProjection (H T s f : PTm n) := selectedProjector H (product T s f) s s

def candidates (P A T m s f : PTm n) := matMul P (matMul A (product T s f) m s s) m m s

theorem projection_rank (H T s f : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let Q := sourceProjection H T s f
    let a := retained H T s f
    Γ ⊢[PRAAx] orthProjector H Q s ⋏ (matTrace Q s ≐ natCode a) ⋏ le a s := by
  intro Q a
  let D := product T s f
  have h := selected_projector H D s s hs hp
  have data := absorbCols_kernel_complement H zero D s zero s hs hp (positivePivots_zero _)
  have size := data.andE₂.andE₂.andE₁.eqTrans (zero_add _)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (le_congr size.eqSymm (.eqRefl _)
    (absorbGain_le_cols H zero D s zero s)))

theorem projection_section (H T s i f : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s i f) :
    let Q := sourceProjection H T s f
    Γ ⊢[PRAAx] matEq (matMul (product T s f) (matMul (sections T s i f) Q s s s) s s s) Q s s := by
  intro Q
  let D := product T s f
  let S := sections T s i f
  have fix := matEq_trans (matMul_assoc D S D s s s s)
    (joint_section T s i f D s hi e (product_joint T s i f e per))
  exact matEq_trans (matEq_symm (matMul_assoc D S Q s s s s)) (fixes_selected H _ D s s hs hp fix)

theorem candidates_span (H P A T m s i f : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s i f) :
    let Q := sourceProjection H T s f
    let C := matMul (sections T s i f) Q s s s
    Γ ⊢[PRAAx] matEq (matMul (candidates P A T m s f) C m s s)
      (matMul P (matMul A Q m s s) m m s) m s := by
  intro Q C
  refine matEq_trans (matMul_assoc P _ C m m s s) (matMul_congr_right P m m s ?_)
  exact matEq_trans (matMul_assoc A _ C m s s s)
    (matMul_congr_right A m s s (projection_section H T s i f hs hp hi e per))

#print axioms candidates_span

end LeanProofs.IPRA.Analysis.RationalCyclicAction
