import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicLogFactorial

/-! Compatibility for the source jet estimate on the common harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At an integer jet length the literal factorial observation
satisfies the upper Stirling bound with error `log N + 2`. -/
theorem upper (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le N M)
    (hL : Γ ⊢[PRAAx] le (M*fact N) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (logNum M F (fact N)+N*F)
      (succ N*logNum M F N+two*F) :=
  HarmonicLogFactorial.upper N M L hN hM hL

#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchFactorial
