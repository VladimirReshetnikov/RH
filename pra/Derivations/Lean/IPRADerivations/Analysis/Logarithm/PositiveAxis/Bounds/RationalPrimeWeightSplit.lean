import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn

/-! # Separating the endpoint correction from a harmonic prime sum -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column log mask)
open GRH.PrimeRemainderHarmonicBound (logNum)
open HarmonicDyadic (harmonicLogNumerator)
open Products (fact)

variable {Γ : List (Fm PTm 1)} (f : PTm 2) (B L N : PTm 1)

theorem prime_upper_split :
    Γ ⊢[PRAAx] ap2 (sumF (f*primeWeight B L)) N (var 0) ≐
      B*ap2 (sumF (f*column B L)) N (var 0)+fact L*ap2 (sumF (f*mask)) N (var 0) := by
  ipra_sum_lin on N [_hi] using [fact,subst_ap1]
  simp only [inst2_vars,primeWeight,harmonicUpper,column,log,mask,at_shift,logNum,Syn.shift,fact]
  ipra_ring

theorem prime_lower_split :
    Γ ⊢[PRAAx] ap2 (sumF (f*primeLowerWeight B L)) N (var 0) ≐
      B*ap2 (sumF (f*column B L)) N (var 0) := by
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars,primeLowerWeight,harmonicLogNumerator,column,log,at_shift,logNum,Syn.shift,fact]
  ipra_ring

#print axioms prime_upper_split
#print axioms prime_lower_split

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
