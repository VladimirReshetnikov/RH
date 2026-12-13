import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceLevel

/-! Test the source alone with one copy and zero fees. Off the contributor support the signed rounded gain cannot be positive, even when the corrected operator has a pole. -/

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
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelPrimes (charge positive_iff support contributes)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (p : PTm 1)

theorem bare (free : Γ ⊢[PRAAx] zle (charge s one zero zero one zero zero p) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (s.rounded.val p (var 0)) (ZT.ofNat zero) := by
  have req : Γ ⊢[PRAAx] request s one zero zero p (var 0) ≐ zero := by
    simp only [request,at_variable]
    ipra_ring
  have vol : Γ ⊢[PRAAx] TerminalIndexTable.row s one zero p (var 0) ≐ zero := by
    simp only [TerminalIndexTable.row,at_variable]
    ipra_rw [mul_zero,zero_mul,quo_zero]
  have cost : Γ ⊢[PRAAx] two*request s one zero zero p (var 0) +
      zero*TerminalIndexTable.row s one one p (var 0) + TerminalIndexTable.row s one zero p (var 0) ≐ zero := by
    ipra_rw [req,vol]
    ipra_ring
  unfold charge at free
  apply zle_scale_cancel Common.one_le_two
  ipra_zle zsl free with -natEq cost

theorem inactive (gen : Generated M x) (ok : valid s (var 0) ∈ theory M x)
    (hp : prime p ∈ theory M x) (off : ¬ contributes s (theory M x) p) :
    zle (s.rounded.val p (var 0)) (ZT.ofNat zero) ∈ theory M x := by
  have free : zle (charge s one zero zero one zero zero p) (ZT.ofNat zero) ∈ theory M x := by
    by_contra bad
    exact off (support s gen ok one zero zero one zero zero p hp ((positive_iff _).mpr bad))
  exact close (maximal M x) (prepend free (by simp [Uses] : Uses (theory M x) []))
    (bare s p .hyp0)

#print axioms bare
#print axioms inactive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
