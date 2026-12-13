import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartModulus

/-! Compare the actual Euler decay observations with a common
dyadic budget, allowing unequal rational denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianEulerDecayRationalComparison (observation_comparison)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def cost (L : PTm n) := num 8*L+num 14

theorem observed (p t A B C D L : PTm n)
    (hp : Γ ⊢[PRAAx] le t p) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] le (unit t*(A*D)) (unit t*(C*B)+L*B*D))
    (right : Γ ⊢[PRAAx] le (unit t*(C*B)) (unit t*(A*D)+L*B*D)) :
    Γ ⊢[PRAAx] distanceBounded (observation A B p) (observation C D p) (cost L) (unit t) := by
  have h := observation_comparison p A B C D L (unit t) hB hD (unit_positive t) left right
  refine distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive t) (unit_positive p))
    (unit_positive t) ?_ h
  unfold cost
  ipra_le 14*𝔞(unit t)*sl (unit_monotone hp)

theorem small_square (U x m : PTm n)
    (h : Γ ⊢[PRAAx] le (U*x) m) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] le (U*(x*x)) (m*m) := by
  have sq := Common.mul_le_mul h h
  ipra_le sl sq + 𝔞 U*𝔞 x*𝔞 x*sl hU

#print axioms observed
#print axioms small_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightDecay
