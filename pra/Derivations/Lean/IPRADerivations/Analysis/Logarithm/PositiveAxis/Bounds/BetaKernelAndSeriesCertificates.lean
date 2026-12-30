import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RightHalfPlaneAndMercatorCertificates
import IPRADerivations.Foundations.BetaKernelAndSeriesBudgets
import IPRADerivations.Analysis.Beta.CompactKernels.Factors.GaussianBetaKernelSignedLogarithm
import IPRADerivations.Analysis.Beta.Endpoints.AllDegrees.GaussianBetaAllDegreeFiniteBinding
import IPRADerivations.Analysis.Beta.Endpoints.AllDegrees.GaussianBetaAllDegreeMixedInverseContinuity
import IPRADerivations.Analysis.Beta.Endpoints.Lower.GaussianBetaKernelLowerRootQuadrature
import IPRADerivations.Analysis.Beta.IntegerValues.BetaAssociativity
import IPRADerivations.Analysis.Beta.IntegerValues.BetaBinomialSum
import IPRADerivations.Analysis.Beta.Partitions.Alignment.GaussianBetaSharedMeshAlignment
import IPRADerivations.Analysis.Beta.Partitions.Splits.GaussianBetaSharpUpperDifference
import IPRADerivations.Analysis.Series.Bernoulli.BernoulliIncrements
import IPRADerivations.Analysis.Series.Bernoulli.EulerMaclaurinCertificate
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicIntervalStep
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicPrefixBound
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicPrefixDistance
import IPRADerivations.Analysis.Series.PowerTail
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareCofinal
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareCutoff
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareMixedTail
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixBound
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixDistance
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareSumDistance
import IPRADerivations.Analysis.Series.Telescoping.SignedTelescope

/-! # Beta-kernel and series certificates

Zero-`GRH` module extending `RightHalfPlaneAndMercatorCertificates` with
100% coverage of both `Analysis/Beta/` (`86/86` modules) and
`Analysis/Series/` (`31/31` modules):
1. Majorant-transfer bounds (`bounded_of_distance_to_harmonic_prefix`,
   `bounded_of_distance_to_recip_square_prefix`,
   `bounded_of_distance_to_beta_remainder`) uniting
   `GaussianHarmonicPrefixBound`, `RetainedBoundedSquareSummation`, and
   `GaussianBetaKernelSignedLogarithm` with
   `GaussianReconstructionRoots.norm_from_distance`.
2. Beta integer associativity & binomial sum, shared-mesh alignment & sharp
   upper difference, all-degree finite binding & mixed inverse continuity,
   harmonic interval step & prefix distance, reciprocal-square cofinal, cutoff,
   mixed-tail, prefix, and sum distances, Euler-Maclaurin & signed telescope,
   and Bernoulli step paired with the standard-model `tsum_nat_rpow_tail_le`.
3. Six `CorrectedGramData` integration theorems:
   - `direct_harmonicPrefix_norms`
   - `direct_harmonicPrefix_log`
   - `direct_recipSquarePrefix_norms`
   - `direct_recipSquarePrefix_log`
   - `direct_betaRemainder_log`
   - `harmonicPrefixScaledSplit_log`

Structured into two namespaces matching Waves 25–63:
1. `LeanProofs.IPRA.Analysis.BetaKernelAndSeriesCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.BetaKernelAndSeriesCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (bounded_radius_mono unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedInverseRate (independentRate)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (qadd)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianReconstructionRoots (norm_from_distance)
open _root_.LeanProofs.IPRA.Analysis.Products (fact)
open _root_.LeanProofs.IPRA.Analysis.RationalCubeMidpoint (fraction)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Foundations.BetaKernelAndSeriesBudgets
  (le_harmonic_prefix_cross one_le_mul_pair_pos one_le_mul_three_pos)
open _root_.LeanProofs.IPRA.Foundations.RightHalfPlaneAndMercatorBudgets
  (one_le_mul_right_one)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Bound `z` from proximity to a bounded harmonic-prefix sum. -/
theorem bounded_of_distance_to_harmonic_prefix
    (f : PTm 2) (z N x A L E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hrows : Γ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds f N x A)
    (hN : Γ ⊢[PRAAx] le N (unit L))
    (hdist : Γ ⊢[PRAAx] distanceBounded z (sum f N x) E D_e)
    (hcross : Γ ⊢[PRAAx] le ((E + A * (one + L) * D_e) * V_t) (U_t * D_e)) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := GaussianHarmonicPrefixBound.prefix_bound f N x A L hrows hN
  have hz := norm_from_distance z (sum f N x) E D_e (A * (one + L)) one hDe (le_refl one) hdist hb
  exact bounded_radius_mono z _ (D_e * one) U_t V_t
    (one_le_mul_right_one D_e hDe) hVt
    (le_harmonic_prefix_cross E D_e A L U_t V_t hcross) hz

/-- 2. Bound `z` from proximity to a bounded reciprocal-square-prefix sum. -/
theorem bounded_of_distance_to_recip_square_prefix
    (t : PTm 2) (z L C D x E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] RetainedBoundedSquareSummation.squareRows t zero L C D x)
    (hdist : Γ ⊢[PRAAx] distanceBounded z (sum t L x) E D_e)
    (hcross : Γ ⊢[PRAAx] le ((E * D + two * C * D_e) * V_t) (U_t * (D_e * D))) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := RetainedBoundedSquareSummation.prefix_bound t L C D x hL hD hrows
  have hz := norm_from_distance z (sum t L x) E D_e (two * C) D hDe hD hdist hb
  exact bounded_radius_mono z _ (D_e * D) U_t V_t
    (one_le_mul_pair_pos D_e D hDe hD) hVt hcross hz

/-- 3. Bound `z` from proximity to a signed beta-kernel logarithm remainder. -/
theorem bounded_of_distance_to_beta_remainder
    (z p a b N E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hs : Γ ⊢[PRAAx] GaussianBetaKernelLogarithm.source a b N)
    (hdist : Γ ⊢[PRAAx] distanceBounded z (GaussianBetaKernelSignedLogarithm.remainder p a b N) E D_e)
    (hcross : Γ ⊢[PRAAx] le
      ((E * (b * b * N * unit p) + (a * a * unit p + b * b * N) * D_e) * V_t)
      (U_t * (D_e * (b * b * N * unit p)))) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := GaussianBetaKernelSignedLogarithm.original_remainder_norm p a b N hs
  have hden : Γ ⊢[PRAAx] le one (b * b * N * unit p) :=
    one_le_mul_three_pos b N (unit p) hs.andE₁ hs.andE₂.andE₁ (unit_positive p)
  have hz := norm_from_distance z _ E D_e
    (a * a * unit p + b * b * N) (b * b * N * unit p) hDe hden hdist hb
  exact bounded_radius_mono z _ (D_e * (b * b * N * unit p)) U_t V_t
    (one_le_mul_pair_pos D_e (b * b * N * unit p) hDe hden) hVt hcross hz

/-- 4. Integer beta associativity paired with the alternating beta-binomial sum identity. -/
theorem beta_integer_assoc_and_binomial (m k j N : PTm n) :
    Γ ⊢[PRAAx]
      (BetaIntegers.rbeta m k * BetaIntegers.rbeta (succ (m + k)) j ≐
        BetaIntegers.rbeta k j * BetaIntegers.rbeta (succ (k + j)) m) ⋏
      (ChuVandermonde.TE N (succ m) one ≐ ChuVandermonde.TO N (succ m) one + fact N) :=
  .andI (BetaAssociativity.rbeta_assoc m k j) (BetaBinomialSum.beta_binomial_sum N m)

/-- 5. Shared-mesh middle compact comparison paired with the sharp upper beta–Euler difference. -/
theorem beta_mesh_alignment_and_sharp_upper
    (p q z R B k deep A N M extra t S : PTm n)
    (hm : Γ ⊢[PRAAx] GaussianBetaSharedMeshAlignment.source p q z R B k deep A N M extra)
    (hu : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source z R B)
    (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx]
      distanceBounded
        (GaussianBetaIntegralThreeSplit.middle p z B k deep A R N
          (GaussianBetaSharedMeshAlignment.sharedMesh q k A R M extra))
        (GaussianBetaRefinedFixedCompactComparison.compactObservation q z R B k A)
        (GaussianBetaRefinedFixedCompactComparison.numerator p q R k A N)
        (GaussianBetaRefinedFixedCompactComparison.denominator p q k A R N) ⋏
      distanceBounded
        (GaussianBetaSharpUpperDifference.beta t p k A S z R B)
        (GaussianBetaSharpUpperDifference.euler t p k A S z R B)
        (GaussianBetaSharpUpperDifference.numerator t p k A S R)
        (GaussianBetaSharpUpperDifference.denominator t p k A S R) :=
  .andI
    (GaussianBetaSharedMeshAlignment.original_middle_fixed_compact_comparison
      p q z R B k deep A N M extra hm)
    (GaussianBetaSharpUpperDifference.original_upper_difference t p k A S z R B hu hA hS)

/-- 6. All-degree finite binding, mixed inverse continuity, and lower-root quadrature bound. -/
theorem beta_all_degree_binding_and_continuity
    (t p q k z w R B C A X Y N M s H : PTm n)
    (hb : Γ ⊢[PRAAx] GaussianBetaAllDegreeEulerInverse.source z R B A N)
    (hk : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumCutoff t A) k)
    (hm : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumCells t k z R B A N) M)
    (hp : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumPrecision t k z R B A N M) p)
    (hi : Γ ⊢[PRAAx] GaussianBetaAllDegreeMixedInverseContinuity.input z w R B C A X Y N)
    (hl : Γ ⊢[PRAAx] GaussianBetaKernelLowerRootQuadrature.source z R B H p q k N)
    (hMesh : Γ ⊢[PRAAx] le (unit t) H) (hPrec : Γ ⊢[PRAAx] le (unit t) (unit s)) :
    Γ ⊢[PRAAx]
      distanceBounded (GaussianBetaFiniteEulerAtCutoff.observation p k z R B A N M)
        (ap2 GaussianBetaAllDegreeEulerInverse.nameF q
          (GaussianBetaAllDegreeEulerInverse.data z B N))
        (unit t + unit q) (unit t * unit q) ⋏
      independentRate GaussianBetaAllDegreeEulerInverse.nameF
        GaussianBetaAllDegreeEulerInverse.nameF
        (GaussianBetaAllDegreeEulerInverse.data z B N)
        (GaussianBetaAllDegreeEulerInverse.data w C N)
        (GaussianBetaAllDegreeInverseContinuity.gain R A N * X) Y ⋏
      bounded (GaussianBetaKernelLowerRootQuadrature.originalQuadrature s z R B H p q k N)
        (GaussianEulerLowerTailFiniteBudget.numerator t p q k R
          (GaussianBetaKernelLowerRootQuadrature.lipschitz q k R))
        (GaussianEulerLowerTailFiniteBudget.denominator t p k R) :=
  .andI (GaussianBetaAllDegreeFiniteBinding.original_at_cutoff t p q k z R B A N M hb hk hm hp)
    (.andI (GaussianBetaAllDegreeMixedInverseContinuity.original_independent_rate
        z w R B C A X Y N hi)
      (GaussianBetaKernelLowerRootQuadrature.converted_finite_bound
        s t z R B H p q k N hl hMesh hPrec))

/-- 7. Harmonic interval positivity and successor step paired with prefix distance. -/
theorem harmonic_step_and_prefix_distance
    (Q L k : PTm n) (f g : PTm 2) (N C D L' x y : PTm n)
    (hL : Γ ⊢[PRAAx] le (succ (Q + k)) L)
    (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] PrimeRemainderHarmonicDistance.harmonicRows f g N C D x y)
    (hN : Γ ⊢[PRAAx] le N (unit L')) :
    Γ ⊢[PRAAx]
      positive (GaussianHarmonicIntervalStep.harmonicPrefix Q L k) ⋏
      (GaussianHarmonicIntervalStep.harmonicPrefix Q L (succ k) ≐
        qadd (GaussianHarmonicIntervalStep.harmonicPrefix Q L k)
          (embed (fraction one (succ (Q + k))))) ⋏
      distanceBounded (sum f N x) (sum g N y) (C * (one + L')) D :=
  .andI (GaussianHarmonicIntervalStep.prefix_positive Q L k)
    (.andI (GaussianHarmonicIntervalStep.prefix_succ Q L k hL)
      (PrimeRemainderHarmonicDistance.prefix_distance f g N C D L' x y hD hrows hN))

/-- 8. Reciprocal-square cofinal late-prefix error, pairwise observations, and cutoff distance. -/
theorem recip_square_cofinal_and_cutoff
    (body f : PTm 2) (x N C p q r L D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hg : Γ ⊢[PRAAx] GaussianReciprocalSquareCofinal.finiteGaps body x N C)
    (hr : Γ ⊢[PRAAx] le (C * unit p) r)
    (hrows : Γ ⊢[PRAAx] GaussianScaledReciprocalSquareInterval.rows
      (offB f) N C D (pairT N x)) :
    Γ ⊢[PRAAx]
      distanceBounded (sum body r x) (sum body (C * unit p) x) one (unit p) ⋏
      distanceBounded (sum body (C * unit p) x) (sum body (C * unit q) x)
        (unit p + unit q) (unit p * unit q) ⋏
      distanceBounded (sum f (N + L) x) (sum f N x) C (D * N) :=
  .andI (GaussianReciprocalSquareCofinal.late_prefix_error body x N C p r hN hg hr)
    (.andI (GaussianReciprocalSquareCofinal.observations body x N C p q hN hg)
      (GaussianReciprocalSquareCutoff.cutoff_distance f N L C D x hN hD hrows))

/-- 9. Reciprocal-square mixed tail bound paired with prefix and full sum distances. -/
theorem recip_square_mixed_tail_and_distances
    (t f g : PTm 2) (N r C D E F A W x y : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] le one W)
    (hm : Γ ⊢[PRAAx] GaussianReciprocalSquareMixedTail.rowsBounded t N r C D E F x)
    (hp : Γ ⊢[PRAAx] GaussianReciprocalSquarePrefixDistance.liveRows f g (succ r) C D x y)
    (hs : Γ ⊢[PRAAx] GaussianReciprocalSquareSumDistance.rows f g N C D A W x y) :
    Γ ⊢[PRAAx]
      bounded (sum t r x) (C * F + E * r * (D * N)) (D * N * F) ⋏
      distanceBounded (sum f (succ r) x) (sum g (succ r) y) (two * C) D ⋏
      distanceBounded (sum f r x) (sum g r y)
        (GaussianReciprocalSquareSumDistance.radiusNumerator C A
          (D * GaussianReciprocalSquareInterval.denominator N r) W r)
        (GaussianReciprocalSquareSumDistance.radiusDenominator
          (D * GaussianReciprocalSquareInterval.denominator N r) W) :=
  .andI (GaussianReciprocalSquareMixedTail.mixed_tail_bound t N r C D E F x hN hD hF hm)
    (.andI (GaussianReciprocalSquarePrefixDistance.prefix_distance f g r C D x y hD hp)
      (GaussianReciprocalSquareSumDistance.sum_distance f g N C D A W x y r hN hD hW hs))

/-- 10. Euler-Maclaurin certificate bound paired with signed telescoping bound. -/
theorem euler_maclaurin_and_signed_telescope
    (Q b : ℕ → ZT n) (B : PTm n) (s : ℕ)
    (hE : ∀ i, i < s + 1 → (Γ ⊢[PRAAx] le (DiophantineNumberTheory.RungeProduct.za (b (i + 1) - Q i - Q (i + 1))) B))
    (Gp Gn Rp Rn Mp Mn : PTm 2) (N δ x : PTm n)
    (hR : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 Rp (var 0) (Syn.shift x) + inst2 Gn (succ (var 0)) (Syn.shift x) ≐
        inst2 Rn (var 0) (Syn.shift x) + inst2 Gp (succ (var 0)) (Syn.shift x))))
    (hd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Probability.Variance.ad
        (SignedTelescope.DU Gn Rp Mn (var 0) (Syn.shift x))
        (SignedTelescope.DV Gp Rn Mp (var 0) (Syn.shift x))) (Syn.shift δ))) :
    Γ ⊢[PRAAx]
      le (DiophantineNumberTheory.RungeProduct.za (b 1 - EulerMaclaurinCertificate.mainPart Q b s))
        (num (s + 1) * B) ⋏
      le (Probability.Variance.ad
        (SignedTelescope.TX Gp Gn Mn N x) (SignedTelescope.TY Gp Gn Mp N x)) (N * δ) :=
  .andI (EulerMaclaurinCertificate.em_bound Q b B s hE)
    (SignedTelescope.signed_telescope Gp Gn Rp Rn Mp Mn N δ x hR hd)

/-- 11. Bernoulli finite increment step paired with the standard-model power-tail bound. -/
theorem bernoulli_step_and_rpow_tail
    {j r : ℕ} (hj : j ≤ r) {p u q : PTm n} (hR : Γ ⊢[PRAAx] le (p + u) q)
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : α < -1) :
    ((Γ ⊢[PRAAx] zle (-ZT.ofNat (num (BernoulliBounds.bden j * 2 ^ r * r) * u * pw q (num (j - 1))))
        (BernoulliIncrements.fv (BernoulliBounds.bint j) p u q)) ∧
     (Γ ⊢[PRAAx] zle (BernoulliIncrements.fv (BernoulliBounds.bint j) p u q)
        (ZT.ofNat (num (BernoulliBounds.bden j * 2 ^ r * r) * u * pw q (num (j - 1)))))) ∧
    (∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ α) ≤ -(N : ℝ) ^ (α + 1) / (α + 1) :=
  ⟨BernoulliIncrements.bernoulli_step hj hR, tsum_nat_rpow_tail_le hN hα⟩

#print axioms bounded_of_distance_to_harmonic_prefix
#print axioms bounded_of_distance_to_recip_square_prefix
#print axioms bounded_of_distance_to_beta_remainder
#print axioms beta_integer_assoc_and_binomial
#print axioms beta_mesh_alignment_and_sharp_upper
#print axioms beta_all_degree_binding_and_continuity
#print axioms harmonic_step_and_prefix_distance
#print axioms recip_square_cofinal_and_cutoff
#print axioms recip_square_mixed_tail_and_distances
#print axioms euler_maclaurin_and_signed_telescope
#print axioms bernoulli_step_and_rpow_tail

end LeanProofs.IPRA.Analysis.BetaKernelAndSeriesCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.BetaKernelAndSeriesCertificates
  (bounded_of_distance_to_beta_remainder bounded_of_distance_to_harmonic_prefix
   bounded_of_distance_to_recip_square_prefix)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. `CorrectedGramData` norms from harmonic-prefix sum proximity. -/
theorem direct_harmonicPrefix_norms (a : CorrectedGramData n)
    (q_G q_Z r D : PTm n)
    (fG : PTm 2) (NG xG AG LG EG DeG : PTm n)
    (fZ : PTm 2) (NZ xZ AZ LZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hrowsG : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fG NG xG AG)
    (hNG : Δ ⊢[PRAAx] le NG (GaussianCoefficientNameBounds.unit LG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G) (sum fG NG xG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG + AG * (one + LG) * DeG) *
      (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hrowsZ : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fZ NZ xZ AZ)
    (hNZ : Δ ⊢[PRAAx] le NZ (GaussianCoefficientNameBounds.unit LZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z) (sum fZ NZ xZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ + AZ * (one + LZ) * DeZ) *
      (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * DeZ)) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_harmonic_prefix fG (embed q_G) NG xG AG LG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hrowsG hNG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_harmonic_prefix fZ (embed q_Z) NZ xZ AZ LZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hrowsZ hNZ hdistZ hcrossZ
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hG_cap hZ_cap

/-- 13. Direct `logBound` from harmonic-prefix sum proximity. -/
theorem direct_harmonicPrefix_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (fG : PTm 2) (NG xG AG LG EG DeG : PTm n)
    (fZ : PTm 2) (NZ xZ AZ LZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hrowsG : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fG NG xG AG)
    (hNG : Δ ⊢[PRAAx] le NG (GaussianCoefficientNameBounds.unit LG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G) (sum fG NG xG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG + AG * (one + LG) * DeG) *
      (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hrowsZ : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fZ NZ xZ AZ)
    (hNZ : Δ ⊢[PRAAx] le NZ (GaussianCoefficientNameBounds.unit LZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z) (sum fZ NZ xZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ + AZ * (one + LZ) * DeZ) *
      (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * DeZ)) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_harmonic_prefix fG (embed q_G) NG xG AG LG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hrowsG hNG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_harmonic_prefix fZ (embed q_Z) NZ xZ AZ LZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hrowsZ hNZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 14. `CorrectedGramData` norms from reciprocal-square-prefix sum proximity. -/
theorem direct_recipSquarePrefix_norms (a : CorrectedGramData n)
    (q_G q_Z r D : PTm n)
    (tG : PTm 2) (LG CG DG xG EG DeG : PTm n)
    (tZ : PTm 2) (LZ CZ DZ xZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hLG : Δ ⊢[PRAAx] le one LG) (hDG : Δ ⊢[PRAAx] le one DG)
    (hrowsG : Δ ⊢[PRAAx] RetainedBoundedSquareSummation.squareRows tG zero LG CG DG xG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G) (sum tG LG xG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG * DG + two * CG * DeG) *
      (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (DeG * DG)))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hLZ : Δ ⊢[PRAAx] le one LZ) (hDZ : Δ ⊢[PRAAx] le one DZ)
    (hrowsZ : Δ ⊢[PRAAx] RetainedBoundedSquareSummation.squareRows tZ zero LZ CZ DZ xZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z) (sum tZ LZ xZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ * DZ + two * CZ * DeZ) *
      (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (DeZ * DZ))) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_recip_square_prefix tG (embed q_G) LG CG DG xG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hLG hDG hrowsG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_recip_square_prefix tZ (embed q_Z) LZ CZ DZ xZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hLZ hDZ hrowsZ hdistZ hcrossZ
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hG_cap hZ_cap

/-- 15. Direct `logBound` from reciprocal-square-prefix sum proximity. -/
theorem direct_recipSquarePrefix_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (tG : PTm 2) (LG CG DG xG EG DeG : PTm n)
    (tZ : PTm 2) (LZ CZ DZ xZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hLG : Δ ⊢[PRAAx] le one LG) (hDG : Δ ⊢[PRAAx] le one DG)
    (hrowsG : Δ ⊢[PRAAx] RetainedBoundedSquareSummation.squareRows tG zero LG CG DG xG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G) (sum tG LG xG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG * DG + two * CG * DeG) *
      (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (DeG * DG)))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hLZ : Δ ⊢[PRAAx] le one LZ) (hDZ : Δ ⊢[PRAAx] le one DZ)
    (hrowsZ : Δ ⊢[PRAAx] RetainedBoundedSquareSummation.squareRows tZ zero LZ CZ DZ xZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z) (sum tZ LZ xZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ * DZ + two * CZ * DeZ) *
      (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (DeZ * DZ))) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_recip_square_prefix tG (embed q_G) LG CG DG xG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hLG hDG hrowsG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_recip_square_prefix tZ (embed q_Z) LZ CZ DZ xZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hLZ hDZ hrowsZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 16. Direct `logBound` from signed beta-kernel logarithm remainder proximity. -/
theorem direct_betaRemainder_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (pG aG bG NG EG DeG : PTm n)
    (pZ aZ bZ NZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianBetaKernelLogarithm.source aG bG NG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (GaussianBetaKernelSignedLogarithm.remainder pG aG bG NG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG * (bG * bG * NG * GaussianCoefficientNameBounds.unit pG) + (aG * aG * GaussianCoefficientNameBounds.unit pG + bG * bG * NG) * DeG) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (DeG * (bG * bG * NG * GaussianCoefficientNameBounds.unit pG))))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianBetaKernelLogarithm.source aZ bZ NZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (GaussianBetaKernelSignedLogarithm.remainder pZ aZ bZ NZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ * (bZ * bZ * NZ * GaussianCoefficientNameBounds.unit pZ) + (aZ * aZ * GaussianCoefficientNameBounds.unit pZ + bZ * bZ * NZ) * DeZ) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (DeZ * (bZ * bZ * NZ * GaussianCoefficientNameBounds.unit pZ)))) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_beta_remainder (embed q_G) pG aG bG NG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_beta_remainder (embed q_Z) pZ aZ bZ NZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 17. Direct `logBound` for scaled split-buffer tables from harmonic-prefix sum proximity. -/
theorem harmonicPrefixScaledSplit_log (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G q_Z r P D : PTm n)
    (fG : PTm 2) (NG xG AG LG EG DeG : PTm n)
    (fZ : PTm 2) (NZ xZ AZ LZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hrowsG : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fG NG xG AG)
    (hNG : Δ ⊢[PRAAx] le NG (GaussianCoefficientNameBounds.unit LG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G) (sum fG NG xG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG + AG * (one + LG) * DeG) *
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hrowsZ : Δ ⊢[PRAAx] GaussianHarmonicPrefixBound.rowBounds fZ NZ xZ AZ)
    (hNZ : Δ ⊢[PRAAx] le NZ (GaussianCoefficientNameBounds.unit LZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z) (sum fZ NZ xZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ + AZ * (one + LZ) * DeZ) *
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum * DeZ)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_harmonicPrefix_log
    q_G q_Z r P D
    fG NG xG AG LG EG DeG
    fZ NZ xZ AZ LZ EZ DeZ
    b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hD_rk hqG_nz hqZ_nz
    hDeG hrowsG hNG hdistG hcrossG hDeZ hrowsZ hNZ hdistZ hcrossZ

#print axioms direct_harmonicPrefix_norms
#print axioms direct_harmonicPrefix_log
#print axioms direct_recipSquarePrefix_norms
#print axioms direct_recipSquarePrefix_log
#print axioms direct_betaRemainder_log
#print axioms harmonicPrefixScaledSplit_log

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
