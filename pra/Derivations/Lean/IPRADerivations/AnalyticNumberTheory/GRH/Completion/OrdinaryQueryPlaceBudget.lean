import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPlaceComparison

/-! # The real comparison after transposing the prime sum

The factor B from the lower harmonic weights cancels from both
sides. The surviving denominator is the factorial of the horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)

variable {Γ : List (Fm PTm 1)} (q : Request) (M B L : PTm 1)

def placeTest :=
  let w := orderPair q M
  let D := orderScale q M
  let A := liftScale q
  let net := placeNet q M B L (orderLimit q M)
  zle (ZT.ofNat (w.factors.scale q).K*(ZT.ofNat A*net+
       ZT.ofNat (D*fact L)*(liftOrder q one (samplePower q)+ZT.ofNat one)))
    (ZT.ofNat (D*(fact L*A))*(w.framePrice q-ZT.ofNat one))

theorem weighted_of_places (paid : Γ ⊢[PRAAx] endpointsPaid q M B L (orderLimit q M))
    (test : Γ ⊢[PRAAx] placeTest q M B L) :
    Γ ⊢[PRAAx] weightedTest q M B L := by
  have bound := order_total_le_places q M B L (orderLimit q M) (le_refl _) paid
  ipra_zle [weightedTest,orderBudget,placeTest]
    𝔞 (((orderPair q M).factors.scale q).K*liftScale q)*zsl bound + 𝔞 B*zsl test

#print axioms weighted_of_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
