import IPRADerivations.Foundations.ReserveClockAndExceptionBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PolynomialTableHadamardBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CorrectedGainAndEmbeddingFees
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIndexBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicGram
import IPRADerivations.Analysis.Polynomials.Products.RationalGramDenominators
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralPowerProduct

/-! # Automatic reserve-funded strict remainders and power-basis finite-place certificates

Zero-`GRH` extraction and generalization to arbitrary arity `n`:
1. `TerminalCrossReserve.{positive, widen}` (`sensitivity_pos`, `entryTests_widen`).
2. `badDenominator` and `correctedElement` power-basis / index-bound finite-place
   probes (`badDenominator_pos`, `badDenominator_divisor`, `neutral_correctedElement`,
   `localProbe_automatic`, `localProbe_bound`, `finiteNet_at_prime`,
   `finiteNet_signedBounds`), discharging every prime `p ≥ N` not dividing
   `badDenominator` automatically with no `localNewtonExtra` shift.
3. `CorrectedGramData` automatic reserve-funded strict-remainder and power-basis
   methods (`aggregateLate`, `gramNormBound_of_strictRateTests_auto`,
   `norms_of_strictTests_auto`, `signedArchimedean_of_strictTests_auto`,
   `log_of_strictTests_and_floors_auto`, `finiteNet_signedBounds_of_floors`).

Structured into two namespaces matching Waves 25–31:
1. `LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds`
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees (correctedGain_active)
open _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples (entryTests)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicFactorBounds
  (entryDistances entry_distance_at rowDistances subst_entryDistances)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicSensitivity (sensitivity)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (subst_unit unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder (distance_radius_mono)
open _root_.LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators
  (clean outside positive split subst_total subst_vector total vector vector_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicGram
  (element neutral subst_element)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGram (gram)
open _root_.LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicIteration (shape subst_iterate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct
  (product_remainder_shape subst_productRemainder)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero subst_nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped subst_rows)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_positive prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedBounds signedCap)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid (scalarAt)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable
  (padding subst_table table)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open _root_.LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds
  (lt_add_succ_of_le lt_add_succ_of_lt nonneg_zero_zt triple_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Reserve sensitivity and entry-distance widening (`TerminalCrossReserve`)
-- ============================================================================

/-- Positivity of the characteristic-polynomial sensitivity factor for `k ≥ 1`. -/
theorem sensitivity_pos (k A : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (sensitivity k A) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two k) (factorial_positive k)) hk)
    (pw_one_le (le_add_left one A) _)

/-- Exact `entryTests` at nominal error `0` imply `entryTests` at any error `E`. -/
theorem entryTests_widen (T c b N k m A X t E : PTm n)
    (h : Γ ⊢[PRAAx] entryTests T c b N k m A X zero t) :
    Γ ⊢[PRAAx] entryTests T c b N k m A X E t := by
  unfold entryTests
  ipra_enter [hi]
  have row := h.allOpen.wk.impE hi
  unfold entryDistances rowDistances
  ipra_enter [hj, hl] with [row] using [subst_entryDistances, subst_unit]
  have small := entry_distance_at _ _ _ _ _ _ _ row hj hl
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) small

-- ============================================================================
-- Section 2: Power-basis / index-bound finite-place certificates
-- ============================================================================

/-- Product of literal coefficient denominators for `F`, both Gram tables `P, Q`, `G`, and `Z`. -/
def badDenominator (F m P Q h k d G Z : PTm n) : PTm n :=
  total F m P Q h k d * (vector G m * vector Z m)

/-- Corrected element `D · G^u · Z` formed in the monic quotient defined by `F`. -/
def correctedElement (F m P Q h k d G Z u : PTm n) : PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.element
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
    (element F m P Q h k d)
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m)
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows Z m) m u

ipra_subst badDenominator [subst_total, subst_vector]
ipra_subst correctedElement
  [_root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.element,
   subst_productRemainder, subst_iterate, subst_rows,
   subst_element,
   _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding.subst_scalarOne]

def localException (p F m P Q h k d G Z : PTm n) (e : ZT n) : Fm PTm n :=
  dvd p (badDenominator F m P Q h k d G Z) ⋎ lt e.pos e.neg

def localProbe (p F m P Q h k d G Z u S v : PTm n) (e : ZT n) : Fm PTm n :=
  localException p F m P Q h k d G Z e ⟶
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.test
      p F (correctedElement F m P Q h k d G Z u) m S e ⋎
     _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test
      p F (correctedElement F m P Q h k d G Z u) m S v e)

def netExponent (a E : ZB) (c : PTm 1) (p x : PTm n) : ZT n :=
  E.val p x - ZT.ofNat (scalarAt c x) * a.val p x

def finiteNetRow (a E : ZB) (c : PTm 1) (p F m P Q h k d G Z u S v N x : PTm n) : Fm PTm n :=
  (lt p N ⟶ localProbe p F m P Q h k d G Z u S v (netExponent a E c p x)) ⋏
  (le N p ⟶ localProbe p F m P Q h k d G Z u S v (ZT.ofNat zero))

def finiteNetChecks (a E : ZB) (c : PTm 1) (V : PTm 2)
    (F m P Q h k d G Z u S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (badDenominator (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift G) (Syn.shift Z))) ⟶
    prime (var 0) ⟶
    finiteNetRow a E c (var 0) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift G) (Syn.shift Z)
      (Syn.shift u) (Syn.shift S) (inst2 V (var 0) (Syn.shift x)) (Syn.shift N) (Syn.shift x))

/-- Positivity of the combined literal denominator product `badDenominator`. -/
theorem badDenominator_pos (F m P Q h k d G Z : PTm n) :
    Γ ⊢[PRAAx] le one (badDenominator F m P Q h k d G Z) :=
  triple_pos _ _ _
    (positive F m P Q h k d)
    (vector_positive G m) (vector_positive Z m)

/-- Every prime dividing `badDenominator` is bounded above by `badDenominator`. -/
theorem badDenominator_divisor (p F m P Q h k d G Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd p (badDenominator F m P Q h k d G Z)) :
    Γ ⊢[PRAAx] le p (badDenominator F m P Q h k d G Z) := by
  have pos := badDenominator_pos (Γ := Γ) F m P Q h k d G Z
  ipra_cases (zero_or_succ (badDenominator F m P Q h k d G Z)) as [hz, hs] with [hp, hd, pos]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) hz pos)
  · exact dvd_le' (prime_eq_succ_pred hp) hd hs

/-- Outside `badDenominator`, `F` and the corrected element `D · G^u · Z` are both `p`-integral. -/
theorem neutral_correctedElement (p F m P Q h k d G Z u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (good : Γ ⊢[PRAAx] neg (dvd p (badDenominator F m P Q h k d G Z))) :
    Γ ⊢[PRAAx] coefficients p F m ⋏
      _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion.rows
        p (correctedElement F m P Q h k d G Z u) m := by
  have all := split p (total F m P Q h k d) (vector G m * vector Z m) hp good
  have pair := split p (vector G m) (vector Z m) hp all.andE₂
  have inp := outside p F m P Q h k d hp all.andE₁
  have hGc := clean p G m hp pair.andE₁
  have hZc := clean p Z m hp pair.andE₂
  have hF_rows := _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.field p F m inp.andE₁
  have hG_rows := _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.field p G m hGc
  have hZ_rows := _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.field p Z m hZc
  have hD_rows := neutral
    p F m P Q h k d hp hm inp.andE₁ inp.andE₂.andE₁ inp.andE₂.andE₂
  let Fr := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m
  let Dr := element F m P Q h k d
  let Gr := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m
  let Zr := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows Z m
  have hLen : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Foundations.SequenceComposition.length Fr ≐ m :=
    sequence_length _ _ _
  have hFs := shaped (Γ := Γ) F m
  have hDs := (ready F m (gram P Q d h k) k (d + d) hm).andE₂.andE₂
  have hGs := shaped (Γ := Γ) G m
  have hZs := shaped (Γ := Γ) Z m
  have hPow := _root_.LeanProofs.IPRA.Analysis.RationalIntegralPowerProduct.power
    p Fr Gr m u hp hm hLen hFs hGs hF_rows hG_rows
  have hDG := _root_.LeanProofs.IPRA.Analysis.RationalIntegralRemainder.remainder
    p Fr Dr (_root_.LeanProofs.IPRA.Analysis.RationalMonicIteration.iterate Fr Gr m
      _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding.scalarOne u) m
    hp hm hLen hFs hDs (shape _ _ _ _ _) hF_rows hD_rows hPow
  have hDGZ := _root_.LeanProofs.IPRA.Analysis.RationalIntegralRemainder.remainder
    p Fr _ Zr m hp hm hLen hFs (product_remainder_shape _ _ _ _) hZs hF_rows hDG hZ_rows
  exact .andI inp.andE₁ hDGZ

/-- Outside `badDenominator` and for nonnegative allowance `e`, `localProbe` holds automatically. -/
theorem localProbe_automatic (p F m P Q h k d G Z u S v : PTm n) (e : ZT n)
    (good : Γ ⊢[PRAAx] neg (dvd p (badDenominator F m P Q h k d G Z)))
    (nonneg : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] localProbe p F m P Q h k d G Z u S v e := by
  refine .impI ?_
  ipra_cases Prf.hyp0 as [hd, hn] with [good.wk, nonneg.wk]
  · exact .botE _ (good.wk.impE hd)
  · exact le_lt_absurd _ nonneg.wk hn

/-- Soundness of `localProbe` for the signed prime exponent of the corrected element's norm. -/
theorem localProbe_bound (p F m P Q h k d G Z u S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
      (correctedElement F m P Q h k d G Z u) m))
    (tests : Γ ⊢[PRAAx] localProbe p F m P Q h k d G Z u S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (correctedElement F m P Q h k d G Z u) m))) (ZT.ofNat m * e) := by
  have hshape := _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.shaped (Γ := Γ)
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
    (element F m P Q h k d)
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m)
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows Z m) m u
  ipra_by_cases bad : localException p F m P Q h k d G Z e with *
  · ipra_cases (tests.impE bad) as [basic, raised] with [hp, hm, hn, hshape]
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
        p F (correctedElement F m P Q h k d G Z u) m S e hp hm hshape hn basic
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound
        p F (correctedElement F m P Q h k d G Z u) m S v e hp hm hshape hn raised
  · have good : (neg (localException p F m P Q h k d G Z e) :: Γ) ⊢[PRAAx]
        neg (dvd p (badDenominator F m P Q h k d G Z)) :=
      .impI (bad.wk.impE (.orI₁ Prf.hyp0))
    have nonneg : (neg (localException p F m P Q h k d G Z e) :: Γ) ⊢[PRAAx]
        le e.neg e.pos :=
      (lt_or_le e.pos e.neg).orE (.botE _ (bad.wk.impE (.orI₂ Prf.hyp0))) Prf.hyp0
    have neut := neutral_correctedElement p F m P Q h k d G Z u hp hm good
    exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
      p F (correctedElement F m P Q h k d G Z u) m S e hp hm hshape hn
      (.andI neut.andE₁ (.orI₁ (.andI nonneg neut.andE₂)))

/-- Pointwise prime bound against the zero-padded `net` gain table. -/
theorem finiteNet_at_prime (a E : ZB) (c : PTm 1)
    (p F m P Q h k d G Z u S v N C x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le N C)
    (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
      (correctedElement F m P Q h k d G Z u) m))
    (tests : Γ ⊢[PRAAx]
      lt p (N + succ (badDenominator F m P Q h k d G Z)) ⟶ prime p ⟶
        finiteNetRow a E c p F m P Q h k d G Z u S v N x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (correctedElement F m P Q h k d G Z u) m)))
      (ZT.ofNat m * signedCap (table (net a E c) N C x) p) := by
  ipra_cases (lt_or_le p N) as [early, late] with [hi, hp, hN, hm, hn, tests]
  · have hlt := lt_add_succ_of_lt p N (badDenominator F m P Q h k d G Z) early
    have probe := ((tests.impE hlt).impE hp).andE₁.impE early
    have b := localProbe_bound p F m P Q h k d G Z u S v (netExponent a E c p x) hp hm hn probe
    have eq := correctedGain_active a E c p N C x early hN
    exact zle_congr rfl (by
      rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq eq).symm) b
  · have probe : (le N p :: Γ) ⊢[PRAAx]
        localProbe p F m P Q h k d G Z u S v (ZT.ofNat zero) := by
      ipra_by_cases hd : dvd p (badDenominator F m P Q h k d G Z) with *
      · have hle := badDenominator_divisor p F m P Q h k d G Z hp hd
        have hlt := lt_add_succ_of_le p N (badDenominator F m P Q h k d G Z) hle
        exact ((tests.impE hlt).impE hp).andE₂.impE late
      · exact localProbe_automatic p F m P Q h k d G Z u S v (ZT.ofNat zero) hd nonneg_zero_zt
    have b := localProbe_bound p F m P Q h k d G Z u S v (ZT.ofNat zero) hp hm hn probe
    have pad := padding (net a E c) N C p x hi late
    have zeroCap : (le N p :: Γ) ⊢[PRAAx]
        ZT.eq (signedCap (table (net a E c) N C x) p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq pad.andE₁, natEq pad.andE₂]
      rfl
    exact zle_congr rfl (by
      rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm) b

/-- All finite-place `signedBounds` from `finiteNetChecks`, with no `localNewtonExtra` shift. -/
theorem finiteNet_signedBounds (a E : ZB) (c : PTm 1) (V : PTm 2)
    (F m P Q h k d G Z u S N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
      (correctedElement F m P Q h k d G Z u) m))
    (tests : Γ ⊢[PRAAx] finiteNetChecks a E c V F m P Q h k d G Z u S N x) :
    Γ ⊢[PRAAx] signedBounds (table (net a E c) N C x) C
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (correctedElement F m P Q h k d G Z u) m) S m := by
  unfold signedBounds
  ipra_enter [hi, hp] with [hN, hm, hn]
    using [subst_nonzero, subst_norm, subst_rows, subst_correctedElement, subst_table]
  exact finiteNet_at_prime a E c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hp hN hm hn tests.allOpen.wk.wk

#print axioms sensitivity_pos
#print axioms entryTests_widen
#print axioms badDenominator_pos
#print axioms badDenominator_divisor
#print axioms neutral_correctedElement
#print axioms localProbe_automatic
#print axioms localProbe_bound
#print axioms finiteNet_at_prime
#print axioms finiteNet_signedBounds

end LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds

-- ============================================================================
-- Section 3: Automatic reserve-funded strict tests and finite-place bounds
--            on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples
  (compare_entries entryCharge gramFactors_of_observations gramPrice
   gramPrice_of_ratios gramRatio gramSideTests gridTable grid_comparisons
   stage_allowance)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (sign)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalL1 (nonnegative_of_representation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (GramRates toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.PolynomialTableHadamardBounds
  (gridTable_gramSideTests_of_samples reducedTable_samples strictTable_to_reducedTable)
open _root_.LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors (strictAllowance)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize_preserves_value)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal (sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows norm_slack_at_exact_samples polynomial residualNumerator
   stageDenominator stage_payments)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDeterminantTermsGaussianEmbedding
  (embeddedTable embedded_shape)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready reduced shaped)
open _root_.LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms
  (slack_remove_late stageDenominator_funded)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.ColumnHadamardCapBudgets (strict_allowance_pair_rooms)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds
  (reserve_clock_ge reserve_sum_pos)
open _root_.LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (gram_amount_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

def badDenominator : PTm n :=
  _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds.badDenominator
    a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree a.gamma a.volume

def finiteNetChecks (a_zb E_zb : ZB) (c : PTm 1) (V : PTm 2) (r S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds.finiteNetChecks
    a_zb E_zb c V a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree
    a.gamma a.volume (a.auxiliary r) S N x

def gramRootsLate (W U V t : PTm n) : PTm n :=
  _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds.samples
    (polynomial a.F a.degree) a.degree
    (stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost t)

def gramSamplesLate (W U V t : PTm n) : PTm n :=
  gridTable a.left a.right a.entryDegree a.rowCount a.columnCount (a.gramRootsLate W U V t) a.degree

def gramTestsLate (r W L M U V t : PTm n) : Fm PTm n :=
  gramSideTests (a.gramSamplesLate W U V t) a.rowCount one one a.columnCount a.degree r L M

/-- Aggregate paired Gram side tests on a delayed solver clock `t ≥ a.clock a.D U V a.gramCost`. -/
theorem aggregateLate (r W L M U V t : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hs : Γ ⊢[PRAAx] sign M)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (late : Γ ⊢[PRAAx] le (a.clock a.D U V a.gramCost) t)
    (pay : Γ ⊢[PRAAx] gramPrice a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] a.gramTestsLate r W L M U V t) :
    Γ ⊢[PRAAx] a.normBound a.D U V := by
  let P := a.companion W
  let Q := appendZero (a.vector W)
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have e := grid_comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount
    (a.gramRootsLate W U V t) a.degree t
  have close := compare_entries a.F a.D a.degree a.gramTable a.columnCount
    (a.entryDegree + a.entryDegree) (a.gramRootsLate W U V t) _ (a.gramSamplesLate W U V t)
    a.rowCount one one zero t
    hm (embedded_shape a.pairing a.columnCount (a.entryDegree + a.entryDegree))
    (reduced a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm)
    (stage_allowance a.F a.D P Q a.degree U V a.gramCost t)
    (actual_root_rows a.F a.degree (stageDenominator a.F a.D P Q a.degree U V a.gramCost t) hm p.andE₁) e
  let Y := sampledValues a.D a.degree (a.gramRootsLate W U V t)
  have caps := gramFactors_of_observations (a.gramSamplesLate W U V t) a.rowCount one one
    a.columnCount a.degree r L M U V Y t a.gramCost hh (le_refl _) hr hs hv pay rows close
  have sl := norm_slack_at_exact_samples a.F a.D P Q a.degree U V a.gramCost t
    (.andI hm (.andI (shaped _ _) (ready a.modulus a.degree a.pairing a.columnCount
      (a.entryDegree + a.entryDegree) hm).andE₂.andE₂))
    hv (a.bezout W hm sep) caps
  exact slack_remove_late _ _ _ _ t (pw_one_le hv a.degree) late sl

/-- Deduce `a.gramNormBound r z` directly from `strictRateTests` with automatic reserve funding. -/
theorem gramNormBound_of_strictRateTests_auto (r W A B C D s : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A B C D s z) :
    Γ ⊢[PRAAx] a.gramNormBound r z := by
  let U := z.gramNum a.columnCount r
  let V := z.gramDen a.columnCount r
  let N := residualNumerator a.F a.degree
  let V_all := strictAllowance a.left a.entryDegree a.rowCount a.F a.degree a.sourceRad N s a.columnCount B D
  let W_all := strictAllowance a.right a.entryDegree a.rowCount a.F a.degree a.sourceRad N s a.columnCount B D
  let L := one + (V_all + W_all)
  let t₀ := a.clock a.D U V a.gramCost
  let t := t₀ + binaryLength L
  let D_st := stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost t
  have hL : Γ ⊢[PRAAx] le one L := reserve_sum_pos V_all W_all
  have rooms := strict_allowance_pair_rooms (Γ := Γ) V_all W_all
  have paid : Γ ⊢[PRAAx] le L D_st :=
    stageDenominator_funded a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost t₀ L
  have roots := actual_root_rows a.F a.degree D_st hm (le_trans hL paid)
  unfold strictRateTests ratePrices at tests
  ipra_rcases tests as ⟨hs_rem, ⟨hB, hD, hSp, hMp⟩, hL_t, hR_t⟩
  have redL := strictTable_to_reducedTable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rooms.andE₂.andE₁ hL_t
  have redR := strictTable_to_reducedTable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rooms.andE₂.andE₂ hR_t
  have samp := reducedTable_samples a.left a.right a.entryDegree a.rowCount a.F a.degree a.sourceRad
    N L s a.columnCount r A B C D (a.gramRootsLate W U V t) D_st
    hm hs_rem hB hD hL paid roots redL redR
  have sideTests := gridTable_gramSideTests_of_samples a.left a.right a.entryDegree a.rowCount
    a.columnCount r (a.gramRootsLate W U V t) a.degree A B C D
    z.selectedNum z.selectedDen z.shortNum z.shortDen
    hr hB hD pos.andE₁ pos.andE₂.andE₁ hSp hMp samp
  have hb := pos.andE₁
  have he := pos.andE₂.andE₁
  have hv := gram_amount_pos z.selectedDen z.shortDen a.columnCount r hb he
  have hsign := nonnegative_of_representation (gramRatio z.shortNum z.shortDen) _ _ he
    (normalize_preserves_value (ZT.ofNat z.shortNum) z.shortDen he)
  exact a.aggregateLate r W (gramRatio z.selectedNum z.selectedDen) (gramRatio z.shortNum z.shortDen)
    U V t hm hh hr hsign hv sep (reserve_clock_ge t₀ (binaryLength L))
    (gramPrice_of_ratios a.columnCount r z.selectedNum z.selectedDen z.shortNum z.shortDen hb he)
    sideTests

/-- Deduce all three factor `norms` from reserve-funded `strictRateTests` and gamma/volume samples. -/
theorem norms_of_strictTests_auto (r W A B C D s K_G K_Z : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A B C D s z)
    (hG : Γ ⊢[PRAAx] a.samples a.G W z.gammaNum z.gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W z.volumeNum z.volumeDen K_Z) :
    Γ ⊢[PRAAx] a.norms r z :=
  .andI (a.gramNormBound_of_strictRateTests_auto r W A B C D s z hm hh hr pos sep tests)
    (.andI
      (a.estimated a.G W z.gammaNum z.gammaDen K_G hm
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.shaped _ _) pos.andE₂.andE₂.andE₁ sep hG)
      (a.estimated a.Z W z.volumeNum z.volumeDen K_Z hm
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.shaped _ _) pos.andE₂.andE₂.andE₂ sep hZ))

/-- Deduce `signedArchimedean` for `a.q r` from reserve-funded `strictRateTests` and samples. -/
theorem signedArchimedean_of_strictTests_auto (r S D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col s_rem K_G K_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) :=
  a.signedArchimedean_of_norms r S D b hm hD
    (a.norms_of_strictTests_auto r W A_col B_col C_col D_col s_rem K_G K_Z
      (toGramRates b D (a.auxiliary r)) hm hh hr (toGramRates_positive b D (a.auxiliary r) hD)
      sep tests hG hZ)

/-- Logarithmic bound on `a.q r` with reserve-funded `strictRateTests` and sample-floor nonvanishing. -/
theorem log_of_strictTests_and_floors_auto (r P D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col s_rem K_G K_Z U_nz V_nz B_nz K_nz : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hV_nz : Γ ⊢[PRAAx] le one V_nz) (hB_nz : Γ ⊢[PRAAx] le one B_nz)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z)
    (caps_nz : Γ ⊢[PRAAx] a.floorCaps (a.H r) W U_nz V_nz B_nz K_nz)
    (low_nz : Γ ⊢[PRAAx] a.sampleFloors (a.H r) W U_nz V_nz B_nz K_nz) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_norms r P D b hm hD
    (a.q_nonzero_of_sample_floors r W U_nz V_nz B_nz K_nz hm hV_nz hB_nz sep caps_nz low_nz)
    (a.norms_of_strictTests_auto r W A_col B_col C_col D_col s_rem K_G K_Z
      (toGramRates b D (a.auxiliary r)) hm hh hr (toGramRates_positive b D (a.auxiliary r) hD)
      sep tests hG hZ)

/-- Deduce finite-place `signedBounds` for `a.q r` from `finiteNetChecks` and sample floors. -/
theorem finiteNet_signedBounds_of_floors (a_zb E_zb : ZB) (c : PTm 1) (V_idx : PTm 2)
    (r S N C x W U_nz V_nz B_nz K_nz : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hV_nz : Γ ⊢[PRAAx] le one V_nz) (hB_nz : Γ ⊢[PRAAx] le one B_nz)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (caps_nz : Γ ⊢[PRAAx] a.floorCaps (a.H r) W U_nz V_nz B_nz K_nz)
    (low_nz : Γ ⊢[PRAAx] a.sampleFloors (a.H r) W U_nz V_nz B_nz K_nz)
    (tests : Γ ⊢[PRAAx] a.finiteNetChecks a_zb E_zb c V_idx r S N x) :
    Γ ⊢[PRAAx] signedBounds (table (net a_zb E_zb c) N C x) C (a.q r) S a.degree :=
  _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds.finiteNet_signedBounds
    a_zb E_zb c V_idx a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree a.gamma a.volume (a.auxiliary r) S N C x hN hm
    (a.q_nonzero_of_sample_floors r W U_nz V_nz B_nz K_nz hm hV_nz hB_nz sep caps_nz low_nz)
    tests

#print axioms aggregateLate
#print axioms gramNormBound_of_strictRateTests_auto
#print axioms norms_of_strictTests_auto
#print axioms signedArchimedean_of_strictTests_auto
#print axioms log_of_strictTests_and_floors_auto
#print axioms finiteNet_signedBounds_of_floors

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
