import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledLift

/-! # Remove the two factorial scales from the sampled volume estimate

The signed center term scales exactly. Only the nonnegative costs need
a comparison between the chosen ratio Q/R and the principal allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_scaled)

variable {Γ : List (Fm PTm 1)}

def sampledCost (A B U V E S G k H Q R : PTm 1) (c : ZT 1) :=
  under (pw A E*pw U (H*k)) (pw B E*pw V (H*k)) (G*(num 64*R))
    (ZT.ofNat (H*E)*(ZT.ofNat (G*Q)-ZT.ofNat (num 64*k*S*R)*(ZT.ofNat G+c)))

theorem sampled_of_cost (A B U V X E F S G k H γ W Q R : PTm 1) (c : ZT 1)
    (hx : Γ ⊢[PRAAx] le one X) (hf : Γ ⊢[PRAAx] le one F)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] le one R)
    (fit : Γ ⊢[PRAAx] le (X*E*F*Q) (R*(num 107*W+num 192*k*γ)))
    (cap : Γ ⊢[PRAAx] sampledCost A B U V E S G k H Q R c) :
    Γ ⊢[PRAAx] sampled A B U V X E F S G k H γ W c := by
  have pos := Common.one_le_succ (Γ := Γ) (num 63)
  have left := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ pos hr)
  have right := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_mul _ _ pos hx) hf)
  refine under_scaled left right cap ?_
  ipra_zle [sampleAllowance] 64*𝔞 (H*G*G)*sl fit

#print axioms sampled_of_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift
