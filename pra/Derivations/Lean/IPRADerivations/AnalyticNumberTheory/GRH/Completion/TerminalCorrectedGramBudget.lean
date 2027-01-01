import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAdvance
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerRadius

/-! # A corrected Gram norm at the observed rates

The observations may reserve exactly the number of auxiliary columns.
The determinant can be identified with a fixed rational value after
the observations have been made. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalLogarithmRate (logBound log_of_power_cap under_weaken)
open RationalPrimeValuation (nonzero)
open TerminalLatticeSample (bounded_at_rates)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (advance padded positive rates)

variable {Γ : List (Fm PTm 1)}

theorem log_of_budget_norms (f : Data 1) (r P D K U : PTm 1) (b : Budget) (A : ZT 1)
    (hm : Γ ⊢[PRAAx] le one f.degree) (hd : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] le (f.auxiliary r) K)
    (nz : Γ ⊢[PRAAx] nonzero U) (eq : Γ ⊢[PRAAx] f.q r ≐ U)
    (norms : Γ ⊢[PRAAx] f.norms r (rates b D K))
    (cap : Γ ⊢[PRAAx] zle ((padded b).arch (f.auxiliary r)) A) :
    Γ ⊢[PRAAx] logBound U P D (ZT.ofNat (f.degree*P)*A) := by
  have bound := bounded_at_rates f r (rates b D K) hm (positive b D K hd) norms
  exact log_of_power_cap f.degree P hd nz
    (bound_congr (embed_congr eq) (.eqRefl _) (.eqRefl _) bound)
    (under_weaken hd (advance b D K f.columnCount r hd hk) cap)

#print axioms log_of_budget_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data
