import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearProduct

/-! One fixed rational reference table serves for the rank test,
the norm estimate, and the product comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateAccount (Radii)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii)

def fixedEstimates :=
  b.positive ⋏ w.linearRank S t D ⋏ w.fixedSide S t D b ⋏ w.fixedProduct S t D b

theorem linear_of_fixed
    (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.fixedEstimates S t D b) :
    Γ ⊢[PRAAx] w.linearEstimates S t D b (w.linearBound S t D) := by
  let U := w.linearBound S t D
  let k := w.linearOrder S t D b U
  unfold fixedEstimates at h
  ipra_rcases h as ⟨pos,rank,side,price⟩
  exact .andI pos (.andI (w.checks_of_rank S t D b k rank)
    (.andI (w.linear_sides_of_fixed S t D b k U hr side) ((w.linear_product S t D b U).symm ▸ price)))

#print axioms linear_of_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
