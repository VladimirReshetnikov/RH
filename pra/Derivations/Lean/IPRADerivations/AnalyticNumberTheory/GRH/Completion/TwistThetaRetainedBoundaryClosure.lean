import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTargetAddress

/-! Recover the actual retained residual at a rational point from
the checked boundary estimates on its computed rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedBoundaryClosure

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open TwistThetaOrdinaryStripResidual (degree)
open TwistThetaOrdinaryUniformRight (storedDegree)
open TwistThetaRetainedStoredResidual (storedResidual stored_residual_length)
open TwistThetaStripBoundaryInputs (boundaryRadius)
open TwistThetaStripCertifiedBoundary (originalBoundaryInputs)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripInteriorCaps (computedMeshFloor)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight base_large)
open TwistThetaStripTargetAddress (recover_at_rational_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refine the rectangle mesh by the target's exact denominator
before recovering the small undamped residual. -/
theorem target_of_boundary (d Q o s g W z h p j A D : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (Q*W) g) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight (Q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := Q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    let P := storedResidual d Q o s t z Y C
    let m := storedDegree t z Y C
    let N := degree m m m
    let b := computedMeshFloor P N S g h p j*D
    (Γ ⊢[PRAAx] originalBoundaryInputs P S g h b (num 33) (num 26)) →
    (Γ ⊢[PRAAx] bounded (evaluate P (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S))) := by
  intro S Y t C P m N b boundary
  exact recover_at_rational_target P N S g h p j A D (num 33) (num 26) B hg
    (base_large Q g h W hQ hg scheduled) hD hp hj (stored_residual_length d Q o s t z Y C) hA hRight hB boundary

#print axioms target_of_boundary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedBoundaryClosure
