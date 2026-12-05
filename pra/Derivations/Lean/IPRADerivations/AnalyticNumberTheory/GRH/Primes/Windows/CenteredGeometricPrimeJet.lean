import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCofinalMoment

/-! Read the signed coefficient comparison on the original centered
prime programs, including the stored center and logarithmic charge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (original_source_moments sourceNeg sourcePos)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SignedGammaCofinalMoment (fineDenominator harmonicIndex named_moment_at_precision ratePrecision)
open SignedGammaComputedMesh (meshPairAt namedNodes)
open SignedGammaLiteralBaseRows (physicalBody)
open SignedGammaNormalizedRateLimit (negativeLogSample slopeClock)
open SignedGammaPhysicalJetRows (chartRows)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual centered prime moment agrees after logarithmic rescaling
with the leading coefficient of the paid physical chart, at every
encoded order and every requested dyadic precision. -/
theorem centered_moment_against_chart (data : Data) (x C E fineFloor logFloor r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let fpos := sourcePos data
    let fneg := sourceNeg data
    let Q := fineDenominator data.grid data.horizon fpos fneg x E fineFloor r
    let l := harmonicIndex data.grid data.horizon fpos fneg x Q r
    let p := meshPairAt data.grid data.horizon fpos fneg x Q l
    let y := namedNodes data.grid data.horizon fpos fneg x Q
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let b := slopeClock a (ratePrecision data.grid data.horizon fpos fneg x r)+logFloor
    (Γ ⊢[PRAAx] chartRows data.grid data.horizon fpos fneg physicalBody p y C Q E) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (power (negativeLogSample S a b) K)
        (qsub (radiusPoint (positiveMoment data x) one) (radiusPoint (negativeMoment data x) one)))
      (natScale (fact K) (entry C zero)) one (unit r)) := by
  intro fpos fneg Q l p y a S K b chart
  have near := named_moment_at_precision data.grid data.horizon fpos fneg x C E fineFloor logFloor r
    hS ha hC chart
  have rows := original_source_moments (Γ := Γ) data x
  have signed := qsub_congr (radius_congr rows.andE₁ (.eqRefl one))
    (radius_congr rows.andE₂ (.eqRefl one))
  exact distance_congr (qmul_congr (.eqRefl _) signed) (.eqRefl _) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeJet
