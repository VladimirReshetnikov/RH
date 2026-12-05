import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricAmplitudeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentJetComparison
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Core.SumSplit
import IPRADerivations.Analysis.Polynomials.FiniteDifferences.Grids.GaussianPolynomialForwardDifferenceGridLinearity

/-! A local Taylor chart for the signed samples directly suffices for
the signed gamma moment comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaSignedSampleJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SignedGammaWindowSelection (Grid)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaGeometricDifferences (sample sample_lookup samples)
open SignedGammaLiteralMomentReadback (amplitudeBody normalized_against_component)
open SignedGammaGeometricAmplitudeBound (amplitudeCap geometric_amplitude_bounded sourceBound)
open SignedGammaMomentJetComparison (momentError normalized_rescale)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianPolynomialForwardDifferenceGridLinearity (combined combined_at normalized_combined)
open GaussianPolynomialForwardDifferenceNormalization (coefficient_error normalized)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical qadd qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_power power qone)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An arbitrary unsigned source column has a uniform cap independent
of the fine mesh, by summing its original entries through the fixed horizon. -/
theorem source_bound_from_sum (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sourceBound f N x (ap2 (sumF f) N x) := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let M := Syn.shift N
  let y := Syn.shift x
  let L := monus M (succ i)
  let Δ := lt i M :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] le (succ i) M := Prf.hyp0
  have split := (congrAp2 (sumF f) (eq_add_of_le hi) (.eqRefl y)).eqTrans
    (sum_split f (succ i) L y)
  have bound := le_trans (le_add_left (Γ := Δ) (inst2 f i y) (ap2 (sumF f) i y))
    (le_congr (sum_succ' f i y) (.eqRefl _) (le_add_right (ap2 (sumF f) (succ i) y) (ap2 (sumF (offB f)) L (pairT (succ i) y))))
  simpa only [Δ,i,M,y,Syn.shift,subst_ap2] using le_congr (.eqRefl _) split.eqSymm bound

def signedSamples (fpos fneg : PTm 2) (p N K : PTm n) : PTm n :=
  combined (samples fpos p N (succ K) zero) (samples fneg p N (succ K) zero)
    qone minusOne (succ K)

private theorem signed_linear (z w : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qadd (qmul qone z) (qmul minusOne w) ≐ qsub z w :=
  qadd_congr (one_mul_canonical z hz) (negative_as_minusOne w).eqSymm

/-- Read each literal signed node before comparing it with the chart. -/
theorem signed_sample_at (fpos fneg : PTm 2) (p N K j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ K)) :
    Γ ⊢[PRAAx] entry (signedSamples fpos fneg p N K) j ≐
      qsub (sample fpos p N j zero) (sample fneg p N j zero) := by
  have a := sample_lookup fpos p N (succ K) zero j hj
  have b := sample_lookup fneg p N (succ K) zero j hj
  exact (combined_at _ _ qone minusOne _ j hj).eqTrans
    ((qadd_congr (qmul_congr (.eqRefl _) a) (qmul_congr (.eqRefl _) b)).eqTrans
      (signed_linear _ _ (sum_canonical _ _ _)))

private theorem signed_normalized (fpos fneg : PTm 2) (p N K h : PTm n) :
    Γ ⊢[PRAAx] normalized (signedSamples fpos fneg p N K) K h ≐
      qsub (normalized (samples fpos p N (succ K) zero) K h)
        (normalized (samples fneg p N (succ K) zero) K h) :=
  (normalized_combined _ _ qone minusOne K h).eqTrans
    (signed_linear _ _ (qmul_canonical _ _))

private theorem paid_coefficient_error (V C K h Q E : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ K) (hQ : Γ ⊢[PRAAx] le one Q)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h Q)
    (rows : Γ ⊢[PRAAx] rowBound V (GaussianPolynomialForwardDifferenceGrid.samples C (succ K) qzero h)
        (succ K) E (pw Q (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (normalized V K h) (natScale (fact K) (entry C zero)) (pw two K*E) Q := by
  let J := pw Q (succ K)
  let P := pw Q K
  let T := pw two K*E
  have hJ : Γ ⊢[PRAAx] le one J := pw_one_le hQ (succ K)
  have budget : Γ ⊢[PRAAx] (P*T)*Q ≐ T*J :=
    (by ipra_ring : Γ ⊢[PRAAx] (P*T)*Q ≐ T*(P*Q)).eqTrans (congrMul (.eqRefl T) (pw_succ Q K).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ hJ hQ
    (le_of_eq_add (d := zero) (budget.eqSymm.eqTrans (add_zero _).eqSymm))
    (coefficient_error V C K qzero h Q E J hC hQ hh hJ rows)

/-- Use one local chart for the signed transform, with the same literal
integer gamma moments and ratio as in the unsigned comparisons. -/
theorem signed_against_single_chart (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (p C h Q L Upos Uneg A D E : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h Q)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A Q)
    (hsmall : Γ ⊢[PRAAx] le (Grid.scalarAt horizon (fstT p)*A) Q)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L one)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (Grid.scalarAt horizon (fstT p)) (fstT p) Upos)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (Grid.scalarAt horizon (fstT p)) (fstT p) Uneg)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (Grid.scalarAt grid.order (fstT p)))
    (hrows :
      let g := geometricGrid grid horizon
      let N := Grid.scalarAt horizon (fstT p)
      let K := Grid.scalarAt grid.order (fstT p)
      Γ ⊢[PRAAx] rowBound (signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p N K)
        (GaussianPolynomialForwardDifferenceGrid.samples C (succ K) qzero h) (succ K) E (pw Q (succ K))) :
    let x := fstT p
    let g := geometricGrid grid horizon
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power (quotient (qsub (sndT p) qone) h) K)
        (qsub (radiusPoint (componentMoment g fpos N x) one)
          (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (entry C zero))
      (momentError N K L (amplitudeCap grid horizon x Upos) A+
        momentError N K L (amplitudeCap grid horizon x Uneg) A+pw two K*E) Q := by
  intro x g N K
  let d := qsub (sndT p) qone
  let R := power (quotient d h) K
  let F := amplitudeBody g fpos
  let G := amplitudeBody g fneg
  let V := signedSamples F G p N K
  let Mpos := radiusPoint (componentMoment g fpos N x) one
  let Mneg := radiusPoint (componentMoment g fneg N x) one
  let Epos := momentError N K L (amplitudeCap grid horizon x Upos) A
  let Eneg := momentError N K L (amplitudeCap grid horizon x Uneg) A
  have scalar : Γ ⊢[PRAAx] bounded R (pw L K) one :=
    bound_congr (.eqRefl R) (.eqRefl _) (GaussianPolynomialPerturbation.one_power K)
      (bounded_power (quotient d h) L one K (le_refl one) hL)
  have compare (f : PTm 2) (U : PTm n) (hf : Γ ⊢[PRAAx] sourceBound f N x U) :
      Γ ⊢[PRAAx] distanceBounded (normalized (samples (amplitudeBody g f) p N (succ K) zero) K h)
        (qmul R (radiusPoint (componentMoment g f N x) one))
        (momentError N K L (amplitudeCap grid horizon x U) A) Q := by
    have bound := geometric_amplitude_bounded grid horizon f x U hf
    have model := normalized_against_component grid horizon f p (amplitudeCap grid horizon x U) A Q D
      hQ hD hu hd hstep hsmall bound
    exact distance_congr (normalized_rescale _ K d h D hD hd).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hQ scalar model)
  have diff := distance_difference_same (normalized (samples F p N (succ K) zero) K h)
    (normalized (samples G p N (succ K) zero) K h) (qmul R Mpos) (qmul R Mneg)
    Epos Eneg Q hQ (compare fpos Upos hpos) (compare fneg Uneg hneg)
  have signed : Γ ⊢[PRAAx] distanceBounded (normalized V K h) (qmul R (qsub Mpos Mneg)) (Epos+Eneg) Q :=
    distance_congr (signed_normalized F G p N K h).eqSymm (multiplication_difference R Mpos Mneg)
      (.eqRefl _) (.eqRefl _) diff
  exact distance_triangle_same _ _ _ _ _ _ hQ (distance_symmetric _ _ _ _ hQ signed)
    (paid_coefficient_error V C K h Q E hC hQ hh hrows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaSignedSampleJet
