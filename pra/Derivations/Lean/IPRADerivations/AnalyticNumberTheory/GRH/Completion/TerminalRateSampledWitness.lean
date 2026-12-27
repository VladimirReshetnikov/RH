import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledCost

/-! # A rational lift for the sampled cost

The signed center and the cubic allowance determine the charge.
The reciprocal bound records the rounding loss for use when
dividing an independently chosen total product by this lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open RationalLogarithmRate (under weightedWitness weighted_witness_code)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)}

def sampleCharge (E S G k H Q R : PTm 1) (c : ZT 1) :=
  ZT.ofNat (H*E)*(ZT.ofNat (G*Q)-ZT.ofNat (num 64*k*S*R)*(ZT.ofNat G+c))

def sampledWitness (U V E S G k H Q R : PTm 1) (c : ZT 1) :=
  weightedWitness E (G*(num 64*R)) (pw U (H*k)) (pw V (H*k)) (sampleCharge E S G k H Q R c)

theorem sampled_witness (U V E S G k H Q R : PTm 1) (c : ZT 1)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V) (he : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] le one R) :
    let y := sampledWitness U V E S G k H Q R c
    let A := zabs (numeratorOf y)
    let B := denominatorOf y
    Γ ⊢[PRAAx] sampledCost A B U V E S G k H Q R c ⋏
      under (pw B E*pw V (H*k)) (pw A E*pw U (H*k)) (G*(num 64*R))
        (ZT.ofNat (num 4)-sampleCharge E S G k H Q R c) := by
  intro y A B
  have hd := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hr)
  exact weighted_witness_code (sampleCharge E S G k H Q R c) he hd
    (pw_one_le hu (H*k)) (pw_one_le hv (H*k))

#print axioms sampled_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift
