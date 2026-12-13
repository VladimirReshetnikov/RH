import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceInactive

/-! When the source profile is absent, only a denominator larger in valuation than the full direct and level allowance can prevent the extremal coefficient test. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (p τ h r : PTm 1) (a : Data 1)

theorem before_check (hp : Γ ⊢[PRAAx] prime p)
    (early : Γ ⊢[PRAAx] lt p s.exceptionPrime)
    (free : Γ ⊢[PRAAx] zle (s.rounded.val p (var 0)) (ZT.ofNat zero))
    (hd : Γ ⊢[PRAAx] neg (deep s τ h r a p (bonus s p))) :
    Γ ⊢[PRAAx] check s τ h r a p := by
  let x := s.rounded.val p (var 0)
  change Γ ⊢[PRAAx] le (x.pos+zero) (zero+x.neg) at free
  have hb : Γ ⊢[PRAAx] le (directNeg s r p (var 0)+credit s τ h r p (bonus s p))
      (directPos s τ h r p (var 0)) := by
    simp only [directNeg,directPos,gainPos,gainNeg,credit,bonus,at_variable]
    ipra_rw [eqb_of_ne (Common.ne_of_lt early)]
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left
      (two*request s one τ h p (var 0)) (mul_le_mul_left (two*r) free))
  unfold check
  ipra_enter [inside] with [hp,hb,hd]
  refine covered _ _ _ _ _ _ hp hb ?_
  ipra_enter [bad] with [inside,hd]
  exact hd.impE (.andI inside bad)

theorem shallow (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] valid s (var 0))
    (level : Γ ⊢[PRAAx] le s.far s.exceptionPrime)
    (free : Γ ⊢[PRAAx] zle (s.rounded.val p (var 0)) (ZT.ofNat zero))
    (hd : Γ ⊢[PRAAx] neg (deep s τ h r a p (bonus s p))) :
    Γ ⊢[PRAAx] check s τ h r a p := by
  ipra_cases (lt_or_le p s.far) as [low,high] with [hp,ok,level,free,hd]
  · exact before_check s p τ h r a hp (lt_of_lt_of_le low level) free hd
  · exact after_check s p τ h r a hp ok high hd

#print axioms before_check
#print axioms shallow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
