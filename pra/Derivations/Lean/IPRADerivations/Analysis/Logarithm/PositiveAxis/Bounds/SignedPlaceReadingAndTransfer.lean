import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicLogarithmProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.MonicNormHeightAndRateBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness
import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.SignedScaledCeiling
import IPRADerivations.Foundations.VolumeDiagramAndHeckeReserve

/-! # Signed place reading, ceiling pricing, harmonic transfer, and exact fee budgets

Extracts and generalizes to arbitrary arity `n` strictly outside `GRH/` with
zero `GRH/` imports:
1. `placeLog_bounds` (`TerminalPlaceLog.bounds`).
2. `interval_ratio`, `signed_radius_sub`, `sample_at_mesh`, `placeError`,
   `place_at_interval`, and `place_read` (`TerminalPlaceReading`).
3. `signedSupport`, `signedClock`, `signedArchimedean`, `signedReading`,
   `signedClock_paid`, `heightBudget_of_signed_product`,
   `heightBudget_of_signed_bounds`, and `lowerVolume_of_signed_bounds`
   (`TerminalSignedHeight` + `SignedVolumeAndCompletionBudgets`).
4. `placeBudget`, `place_weighted_upper`, `placeMesh`, `place_split_distance`,
   and `place_price_read` (`TerminalPlacePrice`).
5. `placeCharge`, `placeBalance`, `place_multiplier`, `support_of_horizon`,
   `arch_sample_upper`, and `scheduled_place_read` (`TerminalPlaceSchedule`).
6. `placeCeilingTop`, `placeCeilingBottom`, `placeCeiling_prices`,
   `placeCeiling_read`, and `placeCeiling_fixed` (`TerminalPlaceCeiling`).
7. `placeDebit`, `place_transfer_compare`, `placePrior`, and `place_transfer`
   (`TerminalPlaceTransfer`).
8. `ArchRates`, `exactFee`, `exactFeeAt`, `exactFeeBudget`, and
   `exactFeeBudget_fits_and_paid` (`TerminalRateExactFees`, generalized away
   from `GRH`-specific `Chart`/`SourceData`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer

open_ipra
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (f_pos subst_isP)
open _root_.LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianConstantName (constantF constant_at)
open _root_.LeanProofs.IPRA.Analysis.GaussianDominantPairAlgebra (radiusPoint radius_represents)
open _root_.LeanProofs.IPRA.Analysis.GaussianExponentialReference (unit_monotone)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedDifference (difference_distance)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedExponentialCeiling
  (ceilingNumerator ceilingDenominator)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedPositiveExponentialOrder
  (realOrder real_order_at scalar_coordinate_distance)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm (logF sample source)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithmProperness
  (sample_interval_error)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (canonical_unique qadd represents represents_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (distanceBounded qsub qsub_canonical qsub_represents)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qsub_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (normHeightDenominator normHeightNumerator paid_log_nonnegative)
open _root_.LeanProofs.IPRA.Analysis.PolynomialBisection
  (zle_add zle_refl zle_scale zle_scale_cancel)
open _root_.LeanProofs.IPRA.Analysis.Products (fact)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (add)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed embed_canonical embed_congr embed_from_representation native)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianNameEmbedding (distance_from_radius)
open _root_.LeanProofs.IPRA.Analysis.RationalHarmonicInterval
  (at_common common common_value horizon interval numerator refinement)
open _root_.LeanProofs.IPRA.Analysis.RationalHarmonicIntervalProduct (finite_product_error)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (normalize normalize_preserves_value)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (capRadius ceilingClock ceiling_clock_paid paid_ceiling_logarithm_order
    rational_logarithm_power_order)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Analysis.RationalValueBounds
  (crossLeft order_of_upper_zero upper upper_congr upper_mono upper_mono_den
    upper_mono_one upper_of_radius upper_order_right upper_triangle_same
    upper_two_errors_same)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capDenominator capNumerator denominatorProduct numeratorProduct powerCaps
    signedBounds signedCap signed_rational_height subst_capDenominator
    subst_capNumerator)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicRow (close covered)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicProduct (mass product)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog
  (negative positive ready support total weight)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget completionHeightDifference)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open _root_.LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds)
open _root_.LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
  (completionCost heightBudget lowerVolume lower_volume_of_height_and_index rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Place log product bounds (`TerminalPlaceLog`)
-- ============================================================================

private def powerPair (T i m : PTm n) :=
  pairT (pw i (isP i * (m * (signedCap T i).pos)))
    (pred (pw i (isP i * (m * (signedCap T i).neg))))
ipra_subst powerPair [subst_isP, signedCap]

private theorem at_prime (T C m i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] entry (powerCaps T C m) i ≐ powerPair T i m := by
  let f : PTm 2 := powerPair (fstT (var 1)) (var 0) (sndT (var 1))
  refine (sequence_decode f hi).eqTrans ?_
  ipra_congr (powerPair (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair T m, .eqRefl i, snd_pair T m] using [f, inst2, subst_powerPair]

private theorem guard_covered (T M L m i a : PTm n) (h : Γ ⊢[PRAAx] ready T M L i)
    (ha : Γ ⊢[PRAAx] le a ((signedCap T i).pos + (signedCap T i).neg)) :
    Γ ⊢[PRAAx] covered M L i (m * (isP i * a)) := by
  unfold covered
  ipra_enter [he] with [h, ha]
  ipra_cases (isP_01 i) as [hz, hp] with [h, ha, he]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) (mul_eq_zero_of_right (mul_eq_zero_of_left hz)) he)
  have hi := prime_of_isP hp
  refine .andI (le_trans Common.one_le_two hi.andE₁) ((h.impE hi).impE (le_trans ?_ ha))
  ipra_cases (zero_or_succ a) as [hz, hs] with [he]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) (mul_eq_zero_of_right (mul_eq_zero_of_right hz)) he)
  exact Order.zero_lt_of_eq_succ hs

private theorem switch_exp (a m i : PTm n) :
    Γ ⊢[PRAAx] pw i (isP i * (m * a)) ≐ pw i (m * (isP i * a)) :=
  congrAp2 powF (by ipra_ring) (.eqRefl _)

/-- Read both numerator and denominator products of a signed valuation table on
a common harmonic mesh (`TerminalPlaceLog.bounds`). -/
theorem placeLog_bounds (T C m M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] support T C M L) :
    let B := powerCaps T C m
    Γ ⊢[PRAAx] close M L (numeratorProduct B C) (m * (weight T C M L).pos) (m * mass positive C T) ⋏
      close M L (denominatorProduct B C) (m * (weight T C M L).neg) (m * mass negative C T) := by
  intro B
  let f : PTm 2 := capNumerator (var 1) (var 0)
  let g : PTm 2 := capDenominator (var 1) (var 0)
  refine .andI (product f positive M L m C B T hM ?_) (product g negative M L m C B T hM ?_)
  · ipra_enter [hi]
    ipra_scope i sh Δ shifting [T, C, m, M, L]
    simp only [B, f, positive, inst2, subst_capNumerator,
      _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight.subst_powerCaps,
      _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog.subst_up,
      Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact .andI (((at_prime T' C' m' i hi).fstE).eqTrans (switch_exp _ m' i))
      (guard_covered T' M' L' m' i _ (h.allOpen.wk.impE hi) (le_add_right _ _))
  · ipra_enter [hi]
    ipra_scope i sh Δ shifting [T, C, m, M, L]
    simp only [B, g, negative, inst2, subst_capDenominator,
      _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight.subst_powerCaps,
      _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog.subst_down,
      Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
    have den := (congrSucc (at_prime T' C' m' i hi).sndE).eqTrans (f_pos i _).eqSymm
    exact .andI (den.eqTrans (switch_exp _ m' i))
      (guard_covered T' M' L' m' i _ (h.allOpen.wk.impE hi) (le_add_left _ _))

-- ============================================================================
-- Section 2: Finite-sample place reading (`TerminalPlaceReading`)
-- ============================================================================

private theorem difference_eq (q r s F : PTm n) (a b c : ZT n) (hF : Γ ⊢[PRAAx] le one F)
    (left : Γ ⊢[PRAAx] represents q (native a) F) (right : Γ ⊢[PRAAx] represents r (native b) F)
    (target : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalArithmetic.represents s c F)
    (eq : ZT.toZ Γ a - ZT.toZ Γ b = ZT.toZ Γ c) :
    Γ ⊢[PRAAx] qsub q r ≐ embed s := by
  refine canonical_unique _ _ _ _ (qsub_canonical q r) (embed_canonical s) hF
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (qsub_represents q r _ _ F hF left right))
    (embed_from_representation s c F target)
  apply _root_.LeanProofs.IPRA.Analysis.GaussianRootAlgebra.equal_of_values
  · simpa only [_root_.LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_sub, native,
      _root_.LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.eval_re_code] using eq
  · simp only [_root_.LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_sub, native,
      _root_.LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.eval_im_code,
      ZT.toZ_ofNat, Q.mk_zero, map_zero, sub_zero]

/-- Subtracting harmonic intervals for `a/1` and `b/1` recovers the interval for `a/b`. -/
theorem interval_ratio (a b M : PTm n) :
    Γ ⊢[PRAAx] qsub (embed (interval a one M)) (embed (interval b one M)) ≐
      embed (interval a b M) := by
  let L := horizon a one M + horizon b one M + horizon a b M
  have x : Γ ⊢[PRAAx] le (horizon a one M) L := le_trans (le_add_right _ _) (le_add_right _ _)
  have y : Γ ⊢[PRAAx] le (horizon b one M) L := le_trans (le_add_left _ _) (le_add_right _ _)
  have z : Γ ⊢[PRAAx] le (horizon a b M) L := le_add_left _ _
  refine (qsub_congr (embed_congr (at_common a one M L x).eqSymm)
    (embed_congr (at_common b one M L y).eqSymm)).eqTrans
      (Prf.eqTrans ?_ (embed_congr (at_common a b M L z)))
  refine difference_eq _ _ _ _ _ _ _ (factorial_positive L)
    (embed_from_representation _ _ _ (common_value a one M L))
    (embed_from_representation _ _ _ (common_value b one M L)) (common_value a b M L) ?_
  simp only [numerator, ZT.toZ]
  ring

/-- Difference of positive/negative radius points represents the normalized signed weight. -/
theorem signed_radius_sub (F m : PTm n) (w : ZT n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] qsub (radiusPoint (m * w.pos) F) (radiusPoint (m * w.neg) F) ≐
      embed (normalize (ZT.ofNat m * w) F) := by
  refine difference_eq _ _ _ F (ZT.ofNat (m * w.pos)) (ZT.ofNat (m * w.neg)) _ hF
    (radius_represents _ _ hF) (radius_represents _ _ hF) (normalize_preserves_value _ _ hF) ?_
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  unfold ZT.toZ
  ring

/-- Distance between a sampled logarithm at clock `p` and the harmonic interval at mesh `M ≤ 2^p`. -/
theorem sample_at_mesh (p a b M : PTm n) (h : Γ ⊢[PRAAx] source a b)
    (hM : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le M (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b) (embed (interval a b M)) (num 10) M := by
  let Q := _root_.LeanProofs.IPRA.Analysis.GammaEulerConstantName.mesh p
  have hMQ : Γ ⊢[PRAAx] le M Q := le_trans hp (by
    change Γ ⊢[PRAAx] le (unit p) (num 4 * unit p)
    ipra_le!)
  have hQ := le_trans hM hMQ
  have first := distance_radius_mono_den hM hp (sample_interval_error p a b h)
  have x := distance_from_radius _ _ _ _ hM (refinement a b M Q h.andE₁ h.andE₂ hM hQ)
  have y := distance_radius_mono_den hM hMQ
    (distance_from_radius _ _ _ _ hQ (refinement a b Q M h.andE₁ h.andE₂ hQ hM))
  have same : Γ ⊢[PRAAx] interval a b (Q * M) ≐ interval a b (M * Q) := by
    ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl a, .eqRefl b, mul_comm Q M]
  have tail := distance_triangle_same _ _ _ _ _ _ hM (distance_symmetric _ _ _ _ hM y)
    (distance_congr (embed_congr same) (.eqRefl _) (.eqRefl _) (.eqRefl _) x)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hM first tail)

/-- Total mesh error constant for reading a signed cap table with multiplicity `m`. -/
def placeError (T C m : PTm n) : PTm n := num 10 + num 4 * (m * total T C)

/-- Harmonic-interval approximation to the signed prime product table. -/
theorem place_at_interval (T C m M L : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] support T C M L) :
    let U := numeratorProduct (powerCaps T C m) C
    let V := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] source U V ⋏ distanceBounded (embed (interval U V M))
      (embed (normalize (ZT.ofNat m * weight T C M L) (fact L))) (num 4 * (m * total T C)) M := by
  intro U V
  ipra_rcases placeLog_bounds T C m M L hM h as ⟨hu, hv⟩
  have src : Γ ⊢[PRAAx] source U V := .andI hu.andE₁ hv.andE₁
  have terms := distance_congr (interval_ratio U V M)
    (signed_radius_sub _ m (weight T C M L) (factorial_positive L))
    (.eqRefl _) (.eqRefl _) (difference_distance _ _ _ _ _ _ _ hM hu.andE₂ hv.andE₂)
  exact .andI src (distance_congr (.eqRefl _) (.eqRefl _) (by unfold total; ipra_ring) (.eqRefl _) terms)

/-- Sampled logarithm approximation to the signed prime product table (`TerminalPlaceReading.read`). -/
theorem place_read (T C m M L p : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le M (unit p)) (h : Γ ⊢[PRAAx] support T C M L) :
    let U := numeratorProduct (powerCaps T C m) C
    let V := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] source U V ⋏ distanceBounded (sample p U V)
      (embed (normalize (ZT.ofNat m * weight T C M L) (fact L))) (placeError T C m) M := by
  intro U V
  ipra_rcases place_at_interval T C m M L hM h as ⟨src, terms⟩
  exact .andI src (distance_triangle_same _ _ _ _ _ _ hM (sample_at_mesh p U V M src hM hp) terms)

-- ============================================================================
-- Section 3: Signed height reading and lower volume (`TerminalSignedHeight`)
-- ============================================================================

def signedSupport (x S extra : PTm n) : PTm n :=
  succ (denominatorOf (_root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding.power x S)) + extra

def signedClock (D extra : PTm n) : PTm n := binaryLength (two * D) + extra

def signedArchimedean (x S U V : PTm n) : Fm PTm n :=
  le (pw V S * zabs (numeratorOf (_root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding.power x S)))
    (pw U S * denominatorOf (_root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding.power x S))

def signedReading (T C S m U V D extra : PTm n) (a : ZT n) : Fm PTm n :=
  upper (fstT (sample (signedClock D extra) (normHeightNumerator T C S m U)
    (normHeightDenominator T C S m V))) (normalize (ZT.ofNat (m * S) * a) D) one D

private theorem den_prod_positive (T C : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorProduct T C) := by
  let f : PTm 2 := capDenominator (var 1) (var 0)
  refine prod_one_le_bounded f T C (.allI (.impI ?_))
  simp only [f, inst2, subst_capDenominator, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact Common.one_le_succ _

/-- Clock payment for a signed height reading (`TerminalSignedHeight.paid`). -/
theorem signedClock_paid (m S D extra err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (he : Γ ⊢[PRAAx] le two err) :
    let P := unit (signedClock D extra)
    Γ ⊢[PRAAx] le (two * D) P ⋏ le (D + one * P) (((m * S) * err) * P) := by
  intro P
  have digits : Γ ⊢[PRAAx] le (two * D) P :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_right _ _))
  have cost : Γ ⊢[PRAAx] le two ((m * S) * err) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul (Common.one_le_mul _ _ hm hs) he)
  exact .andI digits (by ipra_le! with [digits, mul_le_mul_right P cost])

/-- Extract `heightBudget` from a signed product inequality and `signedReading`. -/
theorem heightBudget_of_signed_product (T C S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two err)
    (product : Γ ⊢[PRAAx] le (normHeightDenominator T C S m V) (normHeightNumerator T C S m U))
    (read : Γ ⊢[PRAAx] signedReading T C S m U V D p₀
      (completionHeightDifference N b ℓ r v H loss vp vm gp gm idx)) :
    Γ ⊢[PRAAx] heightBudget N b ℓ r v H loss vp vm gp gm idx err := by
  have den : Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) :=
    Common.one_le_mul _ _ (pw_one_le hv S) (den_prod_positive (powerCaps T C m) C)
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    (signedClock D p₀) D (m * S) one err _ den product hD (Common.one_le_mul m S hm hs)
    (signedClock_paid m S D p₀ err hm hs he).andE₂ read
  change Γ ⊢[PRAAx] le (zero + (v * H + two * r * gp + vm + zero))
    (vp + two * idx + completionCost N b ℓ r v + v * (ℓ + loss) + two * r * gm + err + zero) at sign
  unfold heightBudget
  exact le_congr (by ipra_ring) (by ipra_ring) sign

/-- Extract `heightBudget` directly from finite signed bounds and archimedean cap. -/
theorem heightBudget_of_signed_bounds (x T C₀ S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two err) (hx : Γ ⊢[PRAAx] nonzero x)
    (places : Γ ⊢[PRAAx] signedBounds T (signedSupport x S C₀) x S m)
    (cap : Γ ⊢[PRAAx] signedArchimedean x S U V)
    (read : Γ ⊢[PRAAx] signedReading T (signedSupport x S C₀) S m U V D p₀
      (completionHeightDifference N b ℓ r v H loss vp vm gp gm idx)) :
    Γ ⊢[PRAAx] heightBudget N b ℓ r v H loss vp vm gp gm idx err := by
  let C := signedSupport x S C₀
  have prod := signed_rational_height x T C S m (pw U S) (pw V S)
    hx (le_add_right _ _) places cap
  exact heightBudget_of_signed_product T C S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err
    hm hs hv hD he prod read

/-- Chain `heightBudget_of_signed_bounds` directly into `lowerVolume` via
`lower_volume_of_height_and_index`. -/
theorem lowerVolume_of_signed_bounds (x T C₀ S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two err) (hx : Γ ⊢[PRAAx] nonzero x)
    (places : Γ ⊢[PRAAx] signedBounds T (signedSupport x S C₀) x S m)
    (cap : Γ ⊢[PRAAx] signedArchimedean x S U V)
    (read : Γ ⊢[PRAAx] signedReading T (signedSupport x S C₀) S m U V D p₀
      (completionHeightDifference N b ℓ r v H loss vp vm gp gm idx))
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N b * v) ((rankFactor N b + one) * r))
    (levelPay : Γ ⊢[PRAAx] le ℓ loss)
    (indexPay : Γ ⊢[PRAAx] le idx (num 3 * v * loss)) :
    Γ ⊢[PRAAx] lowerVolume r v H loss vp vm gp gm err :=
  lower_volume_of_height_and_index N b ℓ r v H loss vp vm gp gm idx err
    hrv rank levelPay indexPay
    (heightBudget_of_signed_bounds x T C₀ S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err
      hm hs hv hD he hx places cap read)

-- ============================================================================
-- Section 4: Place pricing (`TerminalPlacePrice`)
-- ============================================================================

def placeBudget (D F : PTm n) (a w b : ZT n) : Fm PTm n :=
  zle (a * ZT.ofNat F + w * ZT.ofNat D) (b * ZT.ofNat F)

private theorem place_ordered (D F : PTm n) (a w b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] placeBudget D F a w b) :
    let x := add (normalize a D) (normalize w F)
    let y := normalize b D
    Γ ⊢[PRAAx] le (crossLeft x y) (crossLeft y x) := by
  intro x y
  have sum := _root_.LeanProofs.IPRA.Analysis.RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (normalize_preserves_value w F hF)
  refine order_of_upper_zero (le_refl one)
    (_root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.from_signed x y _ _ _ _ _ _
      (Common.one_le_mul _ _ hD hF) hD sum (normalize_preserves_value _ _ hD) ?_)
  refine _root_.LeanProofs.IPRA.IntOrder.zle_congr ?_ ?_ (zle_scale D h)
  all_goals
    simp only [_root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.left,
      _root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.right,
      ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring

/-- Add a normalized finite weight bounded by `placeBudget` to an archimedean upper bound. -/
theorem place_weighted_upper (q D F M : PTm n) (a w b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] placeBudget D F a w b)
    (arch : Γ ⊢[PRAAx] upper (fstT q) (normalize a D) two M) :
    Γ ⊢[PRAAx] upper (fstT (qadd q (embed (normalize w F)))) (normalize b D) two M := by
  let x := normalize w F
  have read : Γ ⊢[PRAAx] fstT (embed x) ≐ x :=
    (fst_pair _ _).eqTrans (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_fixed_point x
      (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_well_formed _ _ hF))
  have extra : Γ ⊢[PRAAx] upper (add (fstT q) x) (add (normalize a D) x) two M :=
    _root_.LeanProofs.IPRA.Analysis.RationalUpperAddition.add_upper_order_right arch (le_refl _)
  have paid := upper_order_right _ _ _ _ _ extra (place_ordered D F a w b hD hF h)
  exact upper_congr ((fst_pair _ _).eqTrans
    (_root_.LeanProofs.IPRA.Analysis.RationalAlgebra.add_congr (.eqRefl (fstT q)) read)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

def placeMesh (T C m D : PTm n) : PTm n := (num 24 + num 4 * (m * total T C)) * D

/-- Split the distance between a full product logarithm sample and its archimedean plus finite parts. -/
theorem place_split_distance (T C m M L p U V : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le M (unit p))
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V) :
    let X := numeratorProduct (powerCaps T C m) C
    let Y := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] distanceBounded (sample p (U * X) (V * Y))
      (qadd (sample p U V) (embed (normalize (ZT.ofNat m * weight T C M L) (fact L))))
      (num 22 + num 4 * (m * total T C)) M := by
  intro X Y
  ipra_rcases place_at_interval T C m M L hM h as ⟨pair, terms⟩
  have full : Γ ⊢[PRAAx] source (U * X) (V * Y) := .andI
    (Common.one_le_mul _ _ src.andE₁ pair.andE₁) (Common.one_le_mul _ _ src.andE₂ pair.andE₂)
  have first := distance_triangle_same _ _ _ _ _ _ hM (sample_at_mesh p _ _ M full hM hp)
    (finite_product_error U V X Y M src.andE₁ src.andE₂ pair.andE₁ pair.andE₂ hM)
  have last := _root_.LeanProofs.IPRA.Analysis.GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hM
    (distance_symmetric _ _ _ _ hM (sample_at_mesh p U V M src hM hp)) terms
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hM first last)

/-- Turn an archimedean sample bound and a `placeBudget` into a `signedReading`. -/
theorem place_price_read (T C S m U V D M L p : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (placeMesh T C m D) M)
    (hp : Γ ⊢[PRAAx] le M (unit (signedClock D p)))
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V)
    (arch : Γ ⊢[PRAAx] upper (fstT (sample (signedClock D p) (pw U S) (pw V S))) (normalize a D) two M)
    (finite : Γ ⊢[PRAAx] placeBudget D (fact L) a (ZT.ofNat m * weight T C M L) (ZT.ofNat (m * S) * b)) :
    Γ ⊢[PRAAx] signedReading T C S m U V D p b := by
  have pos : Γ ⊢[PRAAx] le one M := le_trans (by ipra_pos using [placeMesh]) hM
  have powered : Γ ⊢[PRAAx] source (pw U S) (pw V S) :=
    .andI (pw_one_le src.andE₁ _) (pw_one_le src.andE₂ _)
  have first := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ pos
    (place_split_distance T C m M L _ _ _ pos hp h powered))
  have last := place_weighted_upper _ _ _ _ _ _ _ hD (factorial_positive L) finite arch
  exact upper_mono_one pos (le_congr (by unfold placeMesh; ipra_ring) (.eqRefl _) hM)
    (upper_triangle_same pos first last)

-- ============================================================================
-- Section 5: Place scheduling (`TerminalPlaceSchedule`)
-- ============================================================================

def placeCharge (S m : PTm n) (v : ZT n) : ZT n :=
  ZT.ofNat S * (ZT.ofNat m * (v + ZT.ofNat one))

def placeBalance (T C S D M L : PTm n) (v b : ZT n) : Fm PTm n :=
  zle (ZT.ofNat D * weight T C M L) (ZT.ofNat (S * fact L) * (b - v - ZT.ofNat one))

/-- Cancel the multiplicity `m` between `placeBalance` and `placeBudget`. -/
theorem place_multiplier (T C S m D M L : PTm n) (v b : ZT n)
    (h : Γ ⊢[PRAAx] placeBalance T C S D M L v b) :
    Γ ⊢[PRAAx] placeBudget D (fact L) (placeCharge S m v)
      (ZT.ofNat m * weight T C M L) (ZT.ofNat (m * S) * b) := by
  have a := zle_refl (Γ := Γ) (placeCharge S m v * ZT.ofNat (fact L))
  refine _root_.LeanProofs.IPRA.IntOrder.zle_congr ?_ ?_ (zle_add a (zle_scale m h))
  all_goals
    simp only [placeCharge, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring

/-- Any factorial horizon `L ≥ M * C` automatically covers the support of `T`. -/
theorem support_of_horizon (T C M L : PTm n) (h : Γ ⊢[PRAAx] le (M * C) L) :
    Γ ⊢[PRAAx] support T C M L := by
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [C, M, L]
  have n : Δ ⊢[PRAAx] le (i + one) C' := le_congr (by ipra_ring) (.eqRefl _) hi
  exact .impI (.impI (le_trans (mul_le_mul_left M' n) h).wk.wk)

/-- Read an archimedean `realOrder` bound at sample precision `p` with `M ≤ 2^p`. -/
theorem arch_sample_upper (U V S D p M : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le M (unit p))
    (order : Γ ⊢[PRAAx] realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S)) (embed (normalize a D))) :
    Γ ⊢[PRAAx] upper (fstT (sample p (pw U S) (pw V S))) (normalize a D) two M := by
  let x := normalize a D
  have read := (congrFst (constant_at (Γ := Γ) p (embed x))).eqTrans
    ((fst_pair _ _).eqTrans (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_fixed_point x
      (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_well_formed _ _ hD)))
  exact upper_mono_den (unit_positive p) hp (upper_two_errors_same (unit_positive p)
    (upper_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p order)))

/-- Scheduled `signedReading` from an archimedean `realOrder` and finite `placeBalance`. -/
theorem scheduled_place_read (T C S m U V D M L : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (placeMesh T C m D) M)
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V)
    (order : Γ ⊢[PRAAx] realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S))
      (embed (normalize (placeCharge S m v) D)))
    (finite : Γ ⊢[PRAAx] placeBalance T C S D M L v b) :
    Γ ⊢[PRAAx] signedReading T C S m U V D (binaryLength M) b := by
  have hp : Γ ⊢[PRAAx] le M (unit (signedClock D (binaryLength M))) :=
    le_trans (binary_length_correct M).andE₁ (unit_monotone (le_add_left _ _))
  exact place_price_read T C S m U V D M L _ _ b hD hM hp h src
    (arch_sample_upper U V S D _ M _ hD hp order) (place_multiplier T C S m D M L v b finite)

-- ============================================================================
-- Section 6: Computable archimedean ceiling (`TerminalPlaceCeiling`)
-- ============================================================================

def placeCeilingTop (D m : PTm n) (v : ZT n) : PTm n :=
  pw (ceilingNumerator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)) m

def placeCeilingBottom (D m : PTm n) (v : ZT n) : PTm n :=
  pw (ceilingDenominator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)) m

/-- Positivity and `realOrder` bound for the computable archimedean ceiling. -/
theorem placeCeiling_prices (D m S : PTm n) (v : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let U := placeCeilingTop D m v
    let V := placeCeilingBottom D m v
    Γ ⊢[PRAAx] source U V ⋏ realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S))
      (embed (normalize (placeCharge S m v) D)) := by
  intro U V
  have single := paid_ceiling_logarithm_order D one (ceilingClock D v) v hD (ceiling_clock_paid D v)
  have src : Γ ⊢[PRAAx] source U V := .andI
    (pw_one_le single.andE₁.andE₁ m) (pw_one_le single.andE₁.andE₂ m)
  exact .andI src (rational_logarithm_power_order U V S D _ hD src
    (rational_logarithm_power_order _ _ m D _ hD single.andE₁ single.andE₂))

/-- Combine `placeCeiling_prices` with `scheduled_place_read`. -/
theorem placeCeiling_read (T C S m D M L : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (placeMesh T C m D) M)
    (h : Γ ⊢[PRAAx] support T C M L) (finite : Γ ⊢[PRAAx] placeBalance T C S D M L v b) :
    Γ ⊢[PRAAx] le one (placeCeilingBottom D m v) ⋏
      signedReading T C S m (placeCeilingTop D m v) (placeCeilingBottom D m v)
        D (binaryLength M) b := by
  have price := placeCeiling_prices D m S v hD
  exact .andI price.andE₁.andE₂ (scheduled_place_read T C S m _ _ D M L v b
    hD hM h price.andE₁ price.andE₂ finite)

/-- Fixed-mesh specialization `M = placeMesh T C m D`, `L = M * C`. -/
theorem placeCeiling_fixed (T C S m D : PTm n) (v b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let M := placeMesh T C m D
    (Γ ⊢[PRAAx] placeBalance T C S D M (M * C) v b) →
    (Γ ⊢[PRAAx] le one (placeCeilingBottom D m v) ⋏
      signedReading T C S m (placeCeilingTop D m v) (placeCeilingBottom D m v)
        D (binaryLength M) b) := by
  intro M finite
  exact placeCeiling_read T C S m D M (M * C) v b hD (le_refl _)
    (support_of_horizon _ _ _ _ (le_refl _)) finite

-- ============================================================================
-- Section 7: Harmonic mesh transfer (`TerminalPlaceTransfer`)
-- ============================================================================

def placeDebit (T C D : PTm n) : PTm n := placeError T C one * D

private theorem coord_upper (q r A M B D : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] distanceBounded q r A M) (paid : Γ ⊢[PRAAx] le (A * D) (B * M)) :
    Γ ⊢[PRAAx] upper (fstT q) (fstT r) B D :=
  upper_mono _ _ _ _ _ _ hM (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hM h)) paid

private theorem fst_embed_norm (x : ZT n) (L : PTm n) :
    Γ ⊢[PRAAx] fstT (embed (normalize x (fact L))) ≐ normalize x (fact L) :=
  (fst_pair _ _).eqTrans (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_fixed_point _
    (_root_.LeanProofs.IPRA.Analysis.RationalNormalForm.normalize_well_formed _ _ (factorial_positive L)))

/-- Compare signed table weights on two meshes `(M, L)` and `(N, K)` (`TerminalPlaceTransfer.compare`). -/
theorem place_transfer_compare (T C M L N K D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] support T C M L) (g : Γ ⊢[PRAAx] support T C N K)
    (ha : Γ ⊢[PRAAx] le (placeDebit T C D) (A * M))
    (hb : Γ ⊢[PRAAx] le (placeDebit T C D) (B * N)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D * fact K) * weight T C M L)
      (ZT.ofNat (D * fact L) * weight T C N K + ZT.ofNat ((A + B) * fact L * fact K)) := by
  let p := binaryLength (M + N)
  have hp : Γ ⊢[PRAAx] le (M + N) (unit p) := (binary_length_correct _).andE₁
  have left := (place_read T C one M L p hM (le_trans (le_add_right _ _) hp) h).andE₂
  have right := (place_read T C one N K p hN (le_trans (le_add_left _ _) hp) g).andE₂
  have u := upper_triangle_same hD
    (coord_upper _ _ _ _ _ _ hM (distance_symmetric _ _ _ _ hM left) ha)
    (coord_upper _ _ _ _ _ _ hN right hb)
  have s := _root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _
    (normalize_preserves_value _ _ (factorial_positive L))
    (normalize_preserves_value _ _ (factorial_positive K))
    (upper_congr (fst_embed_norm _ L) (fst_embed_norm _ K) (.eqRefl _) (.eqRefl _) u)
  unfold _root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.left
    _root_.LeanProofs.IPRA.Analysis.RationalRepresentedUpper.right at s
  ipra_zle zsl s

def placePrior (T C S D N K E : PTm n) (v b : ZT n) : Fm PTm n :=
  zle (ZT.ofNat D * weight T C N K + ZT.ofNat ((one + E) * fact K))
    (ZT.ofNat (S * fact K) * (b - v - ZT.ofNat one))

/-- Transfer a `placePrior` on `(N, K)` to `placeBalance` on the adaptive mesh `M = placeMesh T C m D`. -/
theorem place_transfer (T C S D m N K E : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hN : Γ ⊢[PRAAx] le one N) (g : Γ ⊢[PRAAx] support T C N K)
    (he : Γ ⊢[PRAAx] le (placeDebit T C D) (E * N))
    (price : Γ ⊢[PRAAx] placePrior T C S D N K E v b) :
    let M := placeMesh T C m D
    Γ ⊢[PRAAx] placeBalance T C S D M (M * C) v b := by
  intro M
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos using [M, placeMesh]
  have ha : Γ ⊢[PRAAx] le (placeDebit T C D) (one * M) := by
    unfold placeDebit placeError M placeMesh
    ipra_le!
  have s := place_transfer_compare T C M (M * C) N K D one E hD hM hN
    (support_of_horizon _ _ _ _ (le_refl _)) g ha he
  have t := zle_scale (fact (M * C)) price
  apply zle_scale_cancel (factorial_positive K)
  ipra_zle zsl s + zsl t

-- ============================================================================
-- Section 8: Generalized exact rounded fee budgets (`TerminalRateExactFees`)
-- ============================================================================

/-- Archimedean charge tuple for an exact rounded `HeightBudget`. -/
structure ArchRates (n : ℕ) where
  covolume : ZT n
  short : ZT n
  gamma : ZT n
  volume : ZT n

/-- Exact integer ceiling of `D * W / (clearing * F)`. -/
def exactFee (D clearing F : PTm n) (W : ZT n) : ZT n :=
  zceil (ZT.ofNat D * W) (clearing * F)

/-- Fee sufficiency inequality `D * W ≤ (clearing * F) * v`. -/
def exactFeeAt (D clearing F : PTm n) (W v : ZT n) : Fm PTm n :=
  zle (ZT.ofNat D * W) (ZT.ofNat (clearing * F) * v)

/-- Build a `HeightBudget` whose finite index/gamma/volume charges are the exact
ceilings of the weighted fee numerators `W_idx`, `W_gam`, `W_vol`. -/
def exactFeeBudget (a : ArchRates n) (D clearing F : PTm n)
    (W_idx W_gam W_vol : ZT n) : HeightBudget n :=
  let index := exactFee D clearing F W_idx
  let gamma := exactFee D clearing F W_gam
  let volume := exactFee D clearing F W_vol
  ⟨a.covolume, a.short, a.gamma, a.volume, index, gamma, volume,
    a.gamma + gamma, a.volume + volume⟩

/-- The exact-ceiling budget automatically fits and pays all three finite fee checks. -/
theorem exactFeeBudget_fits_and_paid (a : ArchRates n) (D clearing F : PTm n)
    (W_idx W_gam W_vol : ZT n)
    (hc : Γ ⊢[PRAAx] le one clearing) (hF : Γ ⊢[PRAAx] le one F) :
    let b := exactFeeBudget a D clearing F W_idx W_gam W_vol
    Γ ⊢[PRAAx] b.fits ⋏ exactFeeAt D clearing F W_idx b.index ⋏
      exactFeeAt D clearing F W_gam b.gammaFinite ⋏ exactFeeAt D clearing F W_vol b.volumeFinite := by
  intro b
  have hden : Γ ⊢[PRAAx] le one (clearing * F) := Common.one_le_mul _ _ hc hF
  have each (W : ZT n) : Γ ⊢[PRAAx] exactFeeAt D clearing F W (exactFee D clearing F W) :=
    (zceil_bounds (ZT.ofNat D * W) (clearing * F) hden).andE₁
  exact .andI (.andI (zle_refl _) (zle_refl _))
    (.andI (each W_idx) (.andI (each W_gam) (each W_vol)))

#print axioms placeLog_bounds
#print axioms interval_ratio
#print axioms signed_radius_sub
#print axioms sample_at_mesh
#print axioms place_at_interval
#print axioms place_read
#print axioms signedClock_paid
#print axioms heightBudget_of_signed_product
#print axioms heightBudget_of_signed_bounds
#print axioms lowerVolume_of_signed_bounds
#print axioms place_weighted_upper
#print axioms place_split_distance
#print axioms place_price_read
#print axioms place_multiplier
#print axioms support_of_horizon
#print axioms arch_sample_upper
#print axioms scheduled_place_read
#print axioms placeCeiling_prices
#print axioms placeCeiling_read
#print axioms placeCeiling_fixed
#print axioms place_transfer_compare
#print axioms place_transfer
#print axioms exactFeeBudget_fits_and_paid

end LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
