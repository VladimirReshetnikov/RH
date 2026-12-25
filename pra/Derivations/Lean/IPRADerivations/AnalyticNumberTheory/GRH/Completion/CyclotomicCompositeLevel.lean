import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeExactness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicFactorPrimeExact

/-!
# Final level at the actual cyclotomic conductor

Re-exports `CyclotomicCompositeExactness` (moved outside `GRH/`) and supplies
the GRH-specific corollary `selected_level_at_cyclotomic`.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicFactorPrimeExact (selected_level_at_exact_conductor)
open CyclotomicCompositeStage (coprimeStages)
open FinalLevelCofinalPower (piBracketConclusion piPrecision)
open FinalLevelDifferentNorm (discriminant)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of the computed `Φ_(q₁)`**, from the coprimality step. -/
theorem selected_level_at_cyclotomic (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hCop : Γ ⊢[PRAAx] coprimeStages)
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let Φ := cyclotomicRow (conductor s.leftModulus x)
    let D := discriminant Φ (differentRows Φ (fullCount s.leftModulus x)) s.twist
      (fullCount s.leftModulus x)
    Γ ⊢[PRAAx] piBracketConclusion s x t D j :=
  selected_level_at_exact_conductor s x t j srcF srcG large orig twistDivides
    (exact_at _ hCop) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel
