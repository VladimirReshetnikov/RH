import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderProjectedChartRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment

/-! Recover both literal natural moment inequalities from the
real-coordinate comparison of the original corrected chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeProjectedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (natScale)
open PrimeRemainderProjectedChartRows
  (projectedChartRows normalized_chart_rows_of_projection projected_leading_bound)
open PrimeRemainderRealPolynomial (coefficients coefficients_length)
open SignedGammaComputedMesh (harmonicClock meshPairAt namedNodes)
open SignedGammaCubicWindowPayment (chartError leastAllowance original_directions_at_least_allowance)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaLiteralBaseRows (physicalBody)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original natural moment inequalities use the same window
allowance after extracting the leading real-coordinate chart coefficient. -/
theorem original_directions_of_projected_chart (data : Data) (x Q l C T E M F H : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let U := pw a (num 3)
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let y := namedNodes data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let B := leastAllowance data x (chartError a K T E M) Q F H
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] projectedChartRows data.grid data.horizon (sourcePos data) (sourceNeg data)
      physicalBody p y (scaledNormalizer data x) C Q E J) →
    (Γ ⊢[PRAAx] bounded (natScale (fact K) (entry C zero)) F H) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro a U K J p y W B mass rows value
  have lengthRead := (coefficients_length C).eqTrans hC
  have hLen := le_congr (.eqRefl one) hC.eqSymm (Common.one_le_succ K)
  have hValue := projected_leading_bound C (fact K) F H hLen hH value
  have comparison := normalized_chart_rows_of_projection data.grid data.horizon (sourcePos data)
    (sourceNeg data) physicalBody p y (scaledNormalizer data x) C Q E J hQ rows
  exact original_directions_at_least_allowance data x Q l (coefficients C) T E M F H
    hS ha hq hK hQ hH hCut hFine hl lengthRead mass comparison hValue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeProjectedMoment
