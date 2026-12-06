import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeLiteralRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderProjectedChartRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment

/-! Recover both original cubic moment inequalities from the exact
literal mesh row comparison, with an explicit coefficient payment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralDirections

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeLiteralRows (literal_rows_against_projected_chart projectedLiteralRows)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer scaled_denominator_positive)
open CenteredGeometricPrimeMoment (Data positiveMoment negativeMoment)
open CenteredGeometricPrimeNormalizedMoment (original_moment_against_literal_chart_rows)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderProjectedChartRows (projected_leading_bound)
open PrimeRemainderRealPolynomial (coefficients coefficients_length)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedGammaComputedMesh (meshPairAt precision)
open SignedGammaCubicMomentDirection (cubic_divided_step_lower moment_directions_of_cubic_step)
open SignedGammaCubicWindowPayment (leastAllowance least_allowance_le_iff)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaLiteralBaseRows (meshRate)
open SignedGammaNormalizedErrorPayment (kernelCost)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leadingBound (C K : PTm n) : PTm n := baseBound (natScale (fact K) (entry C zero))

def literalError (a K T E M : PTm n) : PTm n :=
  let A := two*pw a (num 3)
  M*pw A K*kernelCost T A K+pw two K*E

/-- Both original natural inequalities at the least integer allowance
for the exact projected row error and an independently paid coefficient bound. -/
theorem original_directions_at_literal_allowance (data : Data) (x Q l C T E M F H : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let U := pw a (num 3)
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let B := leastAllowance data x (literalError a K T E M) Q F H
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] projectedLiteralRows data p (scaledNormalizer data x) C Q E J) →
    (Γ ⊢[PRAAx] bounded (natScale (fact K) (entry C zero)) F H) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro a U K J p W B mass rows leading
  let S := scalarAt data.grid.denominator x
  let V := scaledDenominator data x
  let r := precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let u := meshRate S a Q (succ K) l L r
  let er := literalError a K T E M
  have hLen := le_congr (.eqRefl one) hC.eqSymm (Common.one_le_succ K)
  have value := projected_leading_bound C (fact K) F H hLen hH leading
  have lengthRead := (coefficients_length C).eqTrans hC
  have literal := literal_rows_against_projected_chart data p (scaledNormalizer data x) C Q E J hQ rows
  have near := original_moment_against_literal_chart_rows data x Q l (coefficients C) T E M
    hS ha hq hQ hCut hFine lengthRead mass literal
  have gapAt := cubic_divided_step_lower S a Q (succ K) l L r T hS ha hQ (le_refl _) hFine
  have readU : Γ ⊢[PRAAx] u ≐ sndT p := (snd_pair x u).eqSymm
  have stepRead : Γ ⊢[PRAAx] quotient (qsub u qone) (radiusPoint one Q) ≐
      quotient (qsub (sndT p) qone) (radiusPoint one Q) :=
    qmul_congr (qsub_congr readU (.eqRefl _)) (.eqRefl _)
  have gap := lower_congr (qmul_congr (.eqRefl (radiusPoint S U)) stepRead) (.eqRefl _) (.eqRefl _) gapAt
  have hU := pw_one_le ha (num 3)
  have hV := scaled_denominator_positive data x ha hS hq
  have payment := (least_allowance_le_iff data x er Q F H B ha hQ hH).iffMp (le_refl B)
  exact moment_directions_of_cubic_step (positiveMoment data x) (negativeMoment data x)
    U V S U K (sndT p) Q (natScale (fact K) (entry (coefficients C) zero)) er F H B
    hU hV hU hS hQ hH gap near value payment

/-- Both original natural inequalities at the least integer allowance
for the exact projected row error and the computed coefficient bound. -/
theorem original_directions_of_literal_projected_chart (data : Data) (x Q l C T E M : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let U := pw a (num 3)
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let F := positivePart (numeratorOf (leadingBound C K))
    let H := denominatorOf (leadingBound C K)
    let B := leastAllowance data x (literalError a K T E M) Q F H
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] projectedLiteralRows data p (scaledNormalizer data x) C Q E J) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro a U K J p W F H B mass rows
  exact original_directions_at_literal_allowance data x Q l C T E M F H
    hS ha hq hQ (RationalArgmin.denominator_positive _) hCut hFine hC mass rows (initial_bounded _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralDirections
