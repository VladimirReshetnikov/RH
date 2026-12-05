import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricRowPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricTotalAmplitude

/-! Compare the scaled signed integer moment with the normalized local
chart using separate geometric, physical-step, and row denominators.
The exact common multiplier is applied before taking differences, so
the large integer normalization need not enter the chart error. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianPolynomialForwardDifferenceGridLinearity (combined combined_at normalized_combined)
open GaussianPolynomialForwardDifferenceNormalization (coefficient_error normalized)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product qadd qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerDifference (budget)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_power bounded_product power qone)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open SignedGammaGeometricAmplitudeBound (amplitudeCap geometric_amplitude_bounded sourceBound)
open SignedGammaGeometricDifferences (samples)
open SignedGammaGeometricRowPayment (literalRows nodeCount)
open SignedGammaGeometricTotalAmplitude (normalized_against_component_total_weight totalAmplitude)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody normalized_against_component)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaMomentJetComparison (normalized_rescale)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRows (V scale L : PTm n) : PTm n := combined V V scale qzero L

theorem scaled_row_at (V scale L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (scaledRows V scale L) i ≐ qmul scale (entry V i) :=
  (combined_at V V scale qzero L i hi).eqTrans
    ((qadd_congr (.eqRefl _) (qmul_zero_left _)).eqTrans
      (qadd_zero_right _ (qmul_canonical _ _)))

private theorem normalized_scale (V scale K h : PTm n) :
    Γ ⊢[PRAAx] normalized (scaledRows V scale (succ K)) K h ≐ qmul scale (normalized V K h) :=
  (normalized_combined V V scale qzero K h).eqTrans
    ((qadd_congr (.eqRefl _) (qmul_zero_left _)).eqTrans
      (qadd_zero_right _ (qmul_canonical _ _)))

private def componentError (grid : Grid) (H : PTm 1) (f : PTm 2) (p E B : PTm n) : Fm PTm n :=
  let x := fstT p
  let g := geometricGrid grid H
  let N := scalarAt H x
  let K := scalarAt grid.order x
  distanceBounded (normalized (samples (amplitudeBody g f) p N (succ K) zero) K (qsub (sndT p) qone))
    (radiusPoint (componentMoment g f N x) one) E B

private theorem moment_against_normalized_chart_from_components (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (p scale C h R B D F L U V Apos Aneg E J : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h R)
    (hRate : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L F)
    (hscale : Γ ⊢[PRAAx] bounded scale U V)
    (pos : Γ ⊢[PRAAx] componentError grid H fpos p Apos B)
    (neg : Γ ⊢[PRAAx] componentError grid H fneg p Aneg B)
    (hC : Γ ⊢[PRAAx] length C ≐ nodeCount grid p)
    (hRows : Γ ⊢[PRAAx] rowBound (scaledRows (literalRows grid H fpos fneg p) scale (nodeCount grid p))
      (GaussianPolynomialForwardDifferenceGrid.samples C (nodeCount grid p) qzero h) (nodeCount grid p) E J) :
    let x := fstT p
    let g := geometricGrid grid H
    let N := scalarAt H x
    let K := scalarAt grid.order x
    let step := power (quotient (qsub (sndT p) qone) h) K
    let W := Apos+Aneg
    let G := (V*pw F K)*B
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (componentMoment g fpos N x) one)
        (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (entry C zero))
      (((U*pw L K)*W)*J+(pw R K*(pw two K*E))*G) (G*J) := by
  intro x g N K step W G
  let d := qsub (sndT p) qone
  let f := amplitudeBody g fpos
  let j := amplitudeBody g fneg
  let Vpos := samples f p N (succ K) zero
  let Vneg := samples j p N (succ K) zero
  let Bpos := radiusPoint (componentMoment g fpos N x) one
  let Bneg := radiusPoint (componentMoment g fneg N x) one
  let rows := literalRows grid H fpos fneg p
  let scaled := scaledRows rows scale (succ K)
  have read : Γ ⊢[PRAAx] normalized rows K d ≐ qsub (normalized Vpos K d) (normalized Vneg K d) :=
    (normalized_combined Vpos Vneg qone minusOne K d).eqTrans
      (qadd_congr (one_mul_canonical _ (qmul_canonical _ _)) (negative_as_minusOne _).eqSymm)
  have original : Γ ⊢[PRAAx] distanceBounded (normalized rows K d) (qsub Bpos Bneg) W B :=
    distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_difference_same _ _ _ _ _ _ B hB pos neg)
  have rescale : Γ ⊢[PRAAx] normalized scaled K h ≐ qmul (qmul scale step) (normalized rows K d) :=
    (normalized_scale rows scale K h).eqTrans ((qmul_congr (.eqRefl scale)
      (normalized_rescale rows K d h D hD hd)).eqTrans (qmul_associative _ _ _).eqSymm)
  have hPower := pw_one_le hF K
  have hScale := positive_product V (pw F K) hV hPower
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ hScale hB
  have weight := bounded_product scale step U V (pw L K) (pw F K) hV hPower hscale
    (bounded_power (quotient d h) L F K hF hRate)
  have near : Γ ⊢[PRAAx] distanceBounded (qmul (qmul scale step) (qsub Bpos Bneg))
      (normalized scaled K h) ((U*pw L K)*W) G :=
    distance_symmetric _ _ _ G hG (distance_congr rescale.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left hScale hB weight original))
  have far := coefficient_error scaled C K qzero h R E J hC hR hh hJ hRows
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hG hJ near far

/-- The two source errors are scaled using the fractional bound for
the divided multiplier and the exact normalization. The chart error
uses the physical step independently of both of those ratios. -/
theorem moment_against_normalized_chart (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (p scale C h R B D F L U V P M A E J : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h R)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (scalarAt H (fstT p)*A) B)
    (hRate : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L F)
    (hscale : Γ ⊢[PRAAx] bounded scale U V)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (scalarAt H (fstT p)) (fstT p) P)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (scalarAt H (fstT p)) (fstT p) M)
    (hC : Γ ⊢[PRAAx] length C ≐ nodeCount grid p)
    (hRows : Γ ⊢[PRAAx] rowBound (scaledRows (literalRows grid H fpos fneg p) scale (nodeCount grid p))
      (GaussianPolynomialForwardDifferenceGrid.samples C (nodeCount grid p) qzero h) (nodeCount grid p) E J) :
    let x := fstT p
    let g := geometricGrid grid H
    let N := scalarAt H x
    let K := scalarAt grid.order x
    let step := power (quotient (qsub (sndT p) qone) h) K
    let W := N*(amplitudeCap grid H x P*budget (N+N) (N*(N*A)) K)+
      N*(amplitudeCap grid H x M*budget (N+N) (N*(N*A)) K)
    let G := (V*pw F K)*B
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (componentMoment g fpos N x) one)
        (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (entry C zero))
      (((U*pw L K)*W)*J+(pw R K*(pw two K*E))*G) (G*J) := by
  let x := fstT p
  have pos := normalized_against_component grid H fpos p (amplitudeCap grid H x P) A B D
    hB hD hu hd hstep hsmall (geometric_amplitude_bounded grid H fpos x P hpos)
  have neg := normalized_against_component grid H fneg p (amplitudeCap grid H x M) A B D
    hB hD hu hd hstep hsmall (geometric_amplitude_bounded grid H fneg x M hneg)
  exact moment_against_normalized_chart_from_components grid H fpos fneg p scale C h R B D F L U V _ _ E J
    hR hB hD hF hV hJ hd hh hRate hscale pos neg hC hRows

/-- Charge only the actual total amplitudes of both source columns. -/
theorem moment_against_normalized_chart_total_weight (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (p scale C h R B D F L U V A E J : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h R)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (scalarAt H (fstT p)*A) B)
    (hRate : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L F)
    (hscale : Γ ⊢[PRAAx] bounded scale U V)
    (hC : Γ ⊢[PRAAx] length C ≐ nodeCount grid p)
    (hRows : Γ ⊢[PRAAx] rowBound (scaledRows (literalRows grid H fpos fneg p) scale (nodeCount grid p))
      (GaussianPolynomialForwardDifferenceGrid.samples C (nodeCount grid p) qzero h) (nodeCount grid p) E J) :
    let x := fstT p
    let g := geometricGrid grid H
    let N := scalarAt H x
    let K := scalarAt grid.order x
    let step := power (quotient (qsub (sndT p) qone) h) K
    let W := totalAmplitude grid H fpos x*budget (N+N) (N*(N*A)) K+
      totalAmplitude grid H fneg x*budget (N+N) (N*(N*A)) K
    let G := (V*pw F K)*B
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (componentMoment g fpos N x) one)
        (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (entry C zero))
      (((U*pw L K)*W)*J+(pw R K*(pw two K*E))*G) (G*J) := by
  have pos := normalized_against_component_total_weight grid H fpos p A B D hB hD hu hd hstep hsmall
  have neg := normalized_against_component_total_weight grid H fneg p A B D hB hD hu hd hstep hsmall
  exact moment_against_normalized_chart_from_components grid H fpos fneg p scale C h R B D F L U V _ _ E J
    hR hB hD hF hV hJ hd hh hRate hscale pos neg hC hRows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedMoment
