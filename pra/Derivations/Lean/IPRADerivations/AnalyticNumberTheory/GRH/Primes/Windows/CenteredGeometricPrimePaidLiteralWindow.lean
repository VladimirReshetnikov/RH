import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeLiteralDirections
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePhysicalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalWindowClock

/-! The literal chart comparison pays both original signed moments
at the allowance consumed by the physical window selector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidLiteralWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeLiteralDirections (literalError original_directions_at_literal_allowance)
open CenteredGeometricPrimeLiteralRows (projectedLiteralRows)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimePhysicalWindow (linearMassCap linearSourceRows normalized_total_mass_of_linear_rows)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (natScale)
open SignedGammaComputedMesh (meshPairAt)
open SignedGammaCubicWindowPayment (leastAllowance pay_scaled_columns_at_reciprocal_rate)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaPhysicalWindowClock (splitCost pay_physical_window_after_leading_bound)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original signed moments and the least allowance fit the same
window mass. The leading and fine mesh budgets are independent. -/
theorem paid_literal_moments (data : Data) (x Q l P T E C F G : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hG : Γ ⊢[PRAAx] le one G)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T)) :
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let A := pw a (num 3)
    let M := linearMassCap A T C
    let err := literalError a K T E M
    let L := leastAllowance data x err Q F one
    let v := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    (Γ ⊢[PRAAx] le (fineFloor a T) Q) →
    (Γ ⊢[PRAAx] le (splitCost K F) a) →
    (Γ ⊢[PRAAx] le (splitCost K err) Q) →
    (Γ ⊢[PRAAx] length P ≐ succ K) →
    (Γ ⊢[PRAAx] bounded (natScale (fact K) (entry P zero)) F one) →
    (Γ ⊢[PRAAx] linearSourceRows data x C) →
    (Γ ⊢[PRAAx] projectedLiteralRows data v (scaledNormalizer data x) P Q E (pw Q (succ K))) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+L) ⋏
      le (negativeMoment data x) (positiveMoment data x+L) ⋏
      le L (centralScale S (scalarAt data.horizon x) K*(sourceDenominator data x*G))) := by
  intro a S K A M err L v fine lead budget lengthP leading growth rows
  have mass := normalized_total_mass_of_linear_rows data x T C hS hCut growth
  have moments := original_directions_at_literal_allowance data x Q l P T E M F one
    hS ha hq hQ (le_refl one) hCut fine lengthP mass rows leading
  have paid := pay_physical_window_after_leading_bound a K err Q F one G ha (le_refl one) hG lead budget
  exact .andI moments.andE₁ (.andI moments.andE₂
    (pay_scaled_columns_at_reciprocal_rate data x err Q F one G ha hS hQ (le_refl one) paid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidLiteralWindow
