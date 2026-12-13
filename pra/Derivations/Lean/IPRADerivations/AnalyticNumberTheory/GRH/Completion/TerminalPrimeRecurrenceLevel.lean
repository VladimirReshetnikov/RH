import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceDenominator

/-! Use the full secondary loss at the level prime. Once the far cutoff is reached, any exception must exceed the resulting denominator allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)
open TerminalIndexedValuation (pays)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)
open TerminalStandardTail (valid)
open TerminalIndexEffective (request)
open TerminalLatticeSpan (gainPos gainNeg)
open TerminalIndexSplit (directPos directNeg)
open TerminalGainPrice (at_variable)
open TerminalGainRounding (floor floor_bounds subst_floor)
open GammaEulerMesh (factorial_positive)
open PolynomialBisection (zle_scale_cancel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalCorrectedGram (Data)
open TerminalLatticeSlope (worst)
open TerminalOriginalPrimeLoss (small_zero_at_cutoff level numerator)
open TerminalPrimeExponentSupport (positive_zero_after_far)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (p : PTm 1)

def bonus := eqb p s.exceptionPrime*(two*s.lifts*s.placeCount*s.base)

theorem after_cutoff (ok : Γ ⊢[PRAAx] valid s (var 0)) (late : Γ ⊢[PRAAx] le s.far p) :
    Γ ⊢[PRAAx] surplus s p (bonus s p) := by
  unfold valid at ok
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,_⟩
  have hz := positive_zero_after_far s p (var 0) hQ hx hN hb div
    (by simpa only [at_variable] using late)
  have hs := small_zero_at_cutoff s.twist p s.far late
  unfold surplus
  simp only [s.loss_at,at_variable,numerator,level,bonus,scale]
  ipra_rw [hz,hs,monus_zero]
  exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)

theorem level_value :
    Γ ⊢[PRAAx] bonus s s.exceptionPrime ≐ two*s.lifts*s.placeCount*s.base := by
  unfold bonus
  ipra_rw [eqb_of_eq (.eqRefl s.exceptionPrime)]
  ipra_ring

theorem after_check (τ h r : PTm 1) (a : Data 1) (hp : Γ ⊢[PRAAx] prime p)
    (ok : Γ ⊢[PRAAx] valid s (var 0)) (late : Γ ⊢[PRAAx] le s.far p)
    (hd : Γ ⊢[PRAAx] neg (deep s τ h r a p (bonus s p))) :
    Γ ⊢[PRAAx] check s τ h r a p :=
  of_shallow s τ h r a p _ hp ok (after_cutoff s p ok late) hd

#print axioms after_cutoff
#print axioms level_value
#print axioms after_check

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
