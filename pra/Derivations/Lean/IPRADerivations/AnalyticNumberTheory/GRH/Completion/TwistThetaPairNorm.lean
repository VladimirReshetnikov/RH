import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReflectedJacobiBound

/-! The norm of a collapsed theta pair is paid by the two coefficient
radii and the computed magnitude of the literal reflected prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bounded_product_one_right)
open GaussianRationalConjugation (point point_bound)
open TwistThetaPairExpansion (signedPoint)
open TwistThetaCharacterFold (coefficient pairWeight)
open TwistSquarePairIndex (leftIndex rightIndex)
open TwistOddPartSquare (oddPart)
open TwistReflectedJacobiBound (magnitude)

export GaussianSignedPoint (signed_point_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pair norm with the exact magnitude term used in both exponent-cleared
bounds, and independently specified bounds on the two coefficient samples. -/
theorem pair_weight_bound (f : PTm 2) (N X j x A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (first : Γ ⊢[PRAAx] bounded (inst2 f (quo j N) x) A B)
    (second : Γ ⊢[PRAAx] bounded (inst2 f (rem j N) x) C D) :
    Γ ⊢[PRAAx] bounded (pairWeight f N X j x)
      (A*C*magnitude X (oddPart (leftIndex N j*rightIndex N j))) (B*D) := by
  have weights : Γ ⊢[PRAAx] bounded (coefficient f N j x) (A*C) (B*D) :=
    bounded_product _ _ A B C D hB hD first (point_bound _ _ _ hD second)
  exact bounded_product_one_right (Common.one_le_mul B D hB hD) weights (signed_point_bound _ _)

#print axioms pair_weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNorm
