import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalReduction

/-! The cofinal determinant test uses the fixed logarithm reserve and the
actual class count. No partner sum or local factorial valuation occurs in
its numerical hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalGainCofinalPlaces (fibre_read)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (fixed_place_ratio radix_room)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalLogReserve (log_reserve)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_principal_test (s : Inputs) (x t B P : PTm 1) (R : ZB) (A h r p Q : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two s.leftModulus) (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] reducedAt (data s x t B P) R A h r (totalPlaceCount x) (num 100) p Q) :
    Γ ⊢[PRAAx] principalAt (data s x t B P) R A h r p Q (var 0) := by
  have pr := cofinal_margin s x t B P srcF srcG large hB
  exact principal_reduced (data s x t B P) R A h r (totalPlaceCount x) (num 100) p Q
    pr.andE₁ hp hq (fibre_read s.leftModulus x) (slots_le_places s x t B P srcF.andE₁)
    (Common.one_le_succ (num 99)) pr.andE₂ test

#print axioms cofinal_principal_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
