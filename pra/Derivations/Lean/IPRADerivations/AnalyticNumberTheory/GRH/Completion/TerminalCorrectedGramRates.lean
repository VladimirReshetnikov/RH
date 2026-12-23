import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower

/-! # The logarithm of the powered corrected Gram norm

The selected covolume already covers the main columns. The four rates
are priced once, with their auxiliary multiplicities, before multiplying
by the number of embeddings and the clearing power.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data

open_ipra
open LeanProofs.IPRA.Analysis
open RationalLogarithmRate (logBound log_of_cap under_weaken)
open RationalPrimeValuation (nonzero)
open TerminalLatticeSample (bounded_at_rates)
open TerminalRateAccount (initial rates)
open TerminalRateBudget (at_columns padded)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)}

theorem log_of_norms (f : Data 1) (r P D : PTm 1) (b : Arch)
    (hm : Γ ⊢[PRAAx] le one f.degree) (hd : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (f.q r))
    (norms : Γ ⊢[PRAAx] f.norms r (rates b D f.columnCount)) :
    Γ ⊢[PRAAx] logBound (f.q r) P D
      (ZT.ofNat (f.degree*P)*(padded (initial b)).arch (f.auxiliary r)) := by
  let k := f.columnCount
  have cap := bounded_at_rates f r (rates b D k) hm (TerminalRateAccount.positive b D k hd) norms
  have price := RationalLogarithmRate.power f.degree hd (at_columns (initial b) D k r hd)
  have log := log_of_cap (f.q r) P _ _ D _ hd nz cap price
  refine under_weaken hd log (IntOrder.zle_congr rfl ?_ (IntOrder.zle_refl _))
  simp only [auxiliary,k,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms log_of_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data
