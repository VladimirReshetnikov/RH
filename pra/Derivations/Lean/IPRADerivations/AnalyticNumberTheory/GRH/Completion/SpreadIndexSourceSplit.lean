import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceRate

/-! Separate the observation error from the two prime sums at the
chosen mesh. The resulting identity is exact even for zero lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (primeWeight harmonicUpper)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column mask)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

private theorem split_weight (u : PTm 2) (N M L : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF (u*primeWeight M L)) N (var 0) ≐
      M*ap2 (sumF (u*column M L)) N (var 0) + fact L*ap2 (sumF (u*mask)) N (var 0) := by
  have shifted (X : PTm 1) : scalarAt X (var 1 : PTm 2) = Syn.shift X := TerminalWeightedWitness.read X
  ipra_sum_lin on N [hi] using [fact,subst_ap2]
  simp only [inst2_vars,primeWeight,harmonicUpper,column,TerminalGainWeight.log,mask,shifted,
    PrimeRemainderHarmonicBound.logNum,Syn.shift,fact]
  ipra_ring

private theorem transpose_sum (s : SourceData) (u : PTm 2) :
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*u)) s.far (var 0) ≐
      (s.baseLogDen*s.baseLogDen)*s.lifts*primeSum s u := by
  simpa only [at_variable,primeSum] using TerminalOriginalGainTranspose.transpose
    (Γ := Γ) s u s.far (var 0)

theorem split_prime_sum (s : SourceData) (M L : PTm 1) (hf : Γ ⊢[PRAAx] le one s.baseLogDen) :
    Γ ⊢[PRAAx] s.lifts*primeSum s (primeWeight M L) ≐
      s.lifts*(M*primeSum s (column M L)+fact L*primeSum s mask) := by
  apply Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul _ _ hf hf))
  have e := split_weight (Γ := Γ) s.signed.pos s.far M L
  ipra_rw [transpose_sum s (primeWeight M L),transpose_sum s (column M L),transpose_sum s mask] at e
  ipra_lc natEq e

#print axioms split_prime_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain
