import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeMultiplicity

/-! Cancel the common long order in a strict weight comparison. On the direction side the source must be selected and its partner unselected, with the prime power times the near cutoff below the far cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPlaceWeights (placeWeight weight_direction)
open TerminalOriginalPrimeGain (selected partner)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights (cuts chain)

theorem direction_cut (Q places x N b j τ ρ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hj : Γ ⊢[PRAAx] le one j)
    (h : Γ ⊢[PRAAx] lt (j*placeWeight (selected places ρ) x N b)
      (placeWeight (selected places τ) x N b)) :
    Γ ⊢[PRAAx] selected places τ ≐ one ⋏ selected places ρ ≐ zero ⋏ lt (x*j) N := by
  exact weight_direction Q x N b j (selected places τ) (selected places ρ) hQ hx hN hb div hj
    (Common.sg_zero_or_one _) (Common.sg_zero_or_one _) h

#print axioms cuts
#print axioms chain
#print axioms direction_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
