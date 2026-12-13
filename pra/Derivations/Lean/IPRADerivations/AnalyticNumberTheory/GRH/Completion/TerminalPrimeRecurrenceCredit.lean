import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrencePlaces

/-! A net loss of z whole units before rounding gives credit for 2rz denominator powers per degree step, in addition to the direct index allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (τ h r p z : PTm 1)

def surplus := le (scale s*z + inst2 s.signed.pos p (var 0)) (inst2 s.signed.neg p (var 0))

def credit := two*(r*z+request s one τ h p (var 0))

theorem rounded_credit (ok : Γ ⊢[PRAAx] valid s (var 0)) (hz : Γ ⊢[PRAAx] surplus s p z) :
    Γ ⊢[PRAAx] zle (s.rounded.val p (var 0)+ZT.ofNat z) (ZT.ofNat zero) := by
  simp only [valid,at_variable] at ok
  have hf := ok.andE₂.andE₂.andE₂.andE₂.andE₂
  have hd : Γ ⊢[PRAAx] le one (scale s) := Common.one_le_mul _ _
    (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _)) (Common.one_le_mul _ _ hf hf)
  have read : s.rounded.val p (var 0) = floor (s.signed.val p (var 0)) (scale s) := by
    have eq : s.rounded.val p (var 0) =
        floor (s.signed.val p (var 0)) (inst2 s.divisor p (var 0)) :=
      subst_floor ![p,var 0] ⟨s.signed.pos,s.signed.neg⟩ s.divisor
    simp only [s.divisor_at,at_variable] at eq
    exact eq
  have bound : Γ ⊢[PRAAx] zle (s.signed.val p (var 0)+ZT.ofNat (scale s*z)) (ZT.ofNat zero) := by
    change Γ ⊢[PRAAx] le (inst2 s.signed.pos p (var 0)+scale s*z+zero)
      (zero+(inst2 s.signed.neg p (var 0)+zero))
    exact le_congr (by ipra_ring) (by ipra_ring) hz
  rw [read]
  apply zle_scale_cancel hd
  ipra_zle zsl bound + zsl (floor_bounds (s.signed.val p (var 0)) _ hd).andE₁

theorem allowance (ok : Γ ⊢[PRAAx] valid s (var 0)) (hz : Γ ⊢[PRAAx] surplus s p z) :
    Γ ⊢[PRAAx] le (directNeg s r p (var 0)+credit s τ h r p z)
      (directPos s τ h r p (var 0)) := by
  have gap := rounded_credit s p z ok hz
  let a := s.rounded.val p (var 0)
  change Γ ⊢[PRAAx] le (a.pos+z+zero) (zero+(a.neg+zero)) at gap
  simp only [directNeg,directPos,gainPos,gainNeg,credit,at_variable]
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left
    (two*request s one τ h p (var 0)) (mul_le_mul_left (two*r) gap))

#print axioms rounded_credit
#print axioms allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
