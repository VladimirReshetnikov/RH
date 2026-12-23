import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSharedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees

/-! # Unit norm bounds for the two corrections

At nonnegative gamma and volume prices, including zero, both
correction norms can be tested against one. Only the crossed Gram
determinant needs its scheduled bound. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data

open_ipra
open LeanProofs.IPRA.Analysis
open RationalLogarithmRate (bounded_at_rate top bottom under_one under_weaken)
open TerminalGramProducer (Rates)
open TerminalRateAccount (rates)
open TerminalRateBudget (scale scale_positive target raw refinement)
open TerminalRateExactFees (Arch)
open TerminalRateMargin (raised)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (r : PTm 1)

def gramNormBound (z : Rates) :=
  a.normBound a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r)

theorem norms_of_unit_bounds (D : PTm 1) (b : Arch)
    (hd : Γ ⊢[PRAAx] le one D)
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gamma)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volume)
    (gram : Γ ⊢[PRAAx] a.gramNormBound r (rates b D a.columnCount))
    (gamma : Γ ⊢[PRAAx] a.normBound a.G one one)
    (volume : Γ ⊢[PRAAx] a.normBound a.Z one one) :
    Γ ⊢[PRAAx] a.norms r (rates b D a.columnCount) := by
  let v := a.columnCount
  let K := scale D v
  have hk := scale_positive D v hd
  have correction (X : PTm 1) (α : ZT 1) (ha : Γ ⊢[PRAAx] zle (ZT.ofNat zero) α)
      (h : Γ ⊢[PRAAx] a.normBound X one one) :
      Γ ⊢[PRAAx] a.normBound X (top K (target v α)) (bottom K (target v α)) := by
    have price : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (target v α) := by
      ipra_zle [target,raised,raw] 𝔞 (refinement v)*zsl ha + sl (zero_le two)
    exact bounded_at_rate a.degree hk (under_weaken hk (under_one K hk) price) h
  exact .andI gram (.andI (correction a.G _ hg gamma) (correction a.Z _ hv volume))

#print axioms norms_of_unit_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data
