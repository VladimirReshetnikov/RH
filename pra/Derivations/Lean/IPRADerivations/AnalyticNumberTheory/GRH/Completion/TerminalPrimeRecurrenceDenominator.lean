import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceCredit

/-! Bound the valuation of the single Newton denominator by excluding the first unaffordable power. This suffices regardless of the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

theorem covered (p c b d k t : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le (d+t) b)
    (hd : Γ ⊢[PRAAx] neg (dvd (pw p (succ (k*t))) (denominatorOf c))) :
    Γ ⊢[PRAAx] divides p c b d k := by
  have v : Γ ⊢[PRAAx] le (val p (denominatorOf c)) (k*t) := by
    ipra_cases (lt_or_le (k*t) (val p (denominatorOf c))) as [bad,good] with [hp,hd]
    · exact Prf.botE _ (hd.impE (dvd_of_le_val hp.andE₁ bad))
    · exact good
  have h := le_trans (add_le_add_right (k*d) v)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left k hb))
  have m : Γ ⊢[PRAAx] le (demand p c b d k) zero :=
    Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) h)
  exact dvd_of_le_val hp.andE₁ (le_trans m (zero_le _))

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1) (p z : PTm 1)

def deep :=
  let C := polynomial r a
  let i := worst p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) C a.degree
  lt i a.degree ⋏ dvd (pw p (succ (monus a.degree i*credit s τ h r p z))) (denominatorOf (entry C i))

theorem of_shallow (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] valid s (var 0))
    (hz : Γ ⊢[PRAAx] surplus s p z) (hd : Γ ⊢[PRAAx] neg (deep s τ h r a p z)) :
    Γ ⊢[PRAAx] check s τ h r a p := by
  have hb := allowance s τ h r p z ok hz
  unfold check
  ipra_enter [inside] with [hp,hb,hd]
  refine covered _ _ _ _ _ _ hp hb ?_
  ipra_enter [bad] with [inside,hd]
  exact hd.impE (.andI inside bad)

#print axioms covered
#print axioms of_shallow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
