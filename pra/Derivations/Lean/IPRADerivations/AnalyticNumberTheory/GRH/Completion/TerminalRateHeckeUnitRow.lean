import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalGainTranspose
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.Foundations.SignedWeightedFubini

/-! # The unscaled contribution from all units

Use the far cutoff for the unit row even when the weighted sum
extends to an additional prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.SignedWeightedFubini (row row_at row_after row_total)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale total)
open TerminalGainPrice (at_variable)
open TerminalOriginalGainTranspose (allUnits gainData totalParameters total_at)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (totalBody)

variable {n : ℕ} {Δ : List (Fm PTm n)} {Γ : List (Fm PTm 1)}

def unitRow (z : SourceData) := row totalBody (totalParameters z) z.far z.conductor

theorem unit_at (z : SourceData) (p x : PTm n) (hp : Δ ⊢[PRAAx] lt p (scalarAt z.far x)) :
    Δ ⊢[PRAAx] ZT.eq ((unitRow z).val p x)
      (ZT.ofNat (ap2 (sumF totalBody) (scalarAt z.conductor x) (gainData z p x))) := by
  simpa only [unitRow,total_at] using row_at totalBody (totalParameters z) z.far z.conductor p x hp

theorem unit_after (z : SourceData) (p x : PTm n) (hp : Δ ⊢[PRAAx] le (scalarAt z.far x) p) :
    Δ ⊢[PRAAx] ZT.eq ((unitRow z).val p x) (ZT.ofNat zero) :=
  row_after totalBody (totalParameters z) z.far z.conductor p x hp

theorem unit_total (s : Scale) (z : SourceData) (inside : Γ ⊢[PRAAx] le z.far s.N) :
    Γ ⊢[PRAAx] ZT.eq (total s (unitRow z)) (ZT.ofNat (allUnits z s.w z.far (var 0))) := by
  have bound : Γ ⊢[PRAAx] le (scalarAt z.far (var 0 : PTm 1)) s.N := by
    rw [at_variable]
    exact inside
  simpa only [total,unitRow,allUnits,at_variable] using
    row_total totalBody (totalParameters z) s.w z.far z.conductor s.N (var 0) bound

#print axioms unit_at
#print axioms unit_after
#print axioms unit_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
