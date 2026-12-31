import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoveringStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNearIsometry

/-! # An invertible frame from a covering estimate

With U columns to approximate in rank m, the error budget is U times
the cost of one approximation. Choosing the scalar m U C makes that
budget smaller than the square of the scalar once U C ≥ 5. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalCovering

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArgmin (rationalLE transitive)
open RationalBorderScale (border)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (hsNormSq near_scalar)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G Y U m C : PTm n}

def frameScale (m U C : PTm n) := m*U*C

ipra_subst frameScale

theorem scale_gap (hm : Γ ⊢[PRAAx] le one m) (big : Γ ⊢[PRAAx] le (num 5) (U*C)) :
    Γ ⊢[PRAAx] lt (U*cost m C) (frameScale m U C*frameScale m U C) := by
  have pos : Γ ⊢[PRAAx] le one (U*C*(m*m)) := by
    ipra_pos with [hm,show Γ ⊢[PRAAx] le one (U*C) by ipra_le 4+sl big]
  unfold cost frameScale
  ipra_le 2*𝔞 (U*m*C)*sl hm + 𝔞 (U*C*(m*m))*sl big + sl pos

theorem frame_bound (hm : Γ ⊢[PRAAx] le one m) (size : Γ ⊢[PRAAx] le U m)
    (big : Γ ⊢[PRAAx] le (num 5) (U*C)) :
    let L := frameScale m U C
    Γ ⊢[PRAAx] le (two*(L*L*m+U*cost m C)) (num 4*U*(m*m*C*(m*m*C))) := by
  intro L
  have gap := le_of_lt (scale_gap hm big)
  unfold L frameScale
  unfold frameScale at gap
  ipra_le 2*sl gap + 2*𝔞 (m*U*C*(m*U*C))*sl hm + 4*𝔞 (U*m*m*m*C*C)*sl size

theorem even_frame_bound (U f C : PTm n) :
    let m := U*(two*f)
    let B := num 6*C*(f*U*(f*U))
    Γ ⊢[PRAAx] le (num 4*U*(m*m*C*(m*m*C))) (U*(two*(B*B))) := by
  dsimp only
  ipra_le 8*𝔞 (U*(C*(f*U*(f*U))*(C*(f*U*(f*U)))))

theorem frame_of_error (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (hm : Γ ⊢[PRAAx] le one m) (size : Γ ⊢[PRAAx] le U m) (big : Γ ⊢[PRAAx] le (num 5) (U*C))
    (err : Γ ⊢[PRAAx] rationalLE
      (hsNormSq G G (matSub Y (border (frameScale m U C) m) m m) m m) (natCode (U*cost m C))) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) ⋏
      rationalLE (hsNormSq G G Y m m) (natCode (num 4*U*(m*m*C*(m*m*C)))) := by
  have near := near_scalar sg pg err (scale_gap hm big)
  exact .andI near.andE₁ (transitive near.andE₂ (natCode_order _ _ (frame_bound hm size big)))

#print axioms frame_of_error
#print axioms scale_gap
#print axioms frame_bound
#print axioms even_frame_bound

end LeanProofs.IPRA.Analysis.RationalCovering
