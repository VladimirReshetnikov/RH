import IPRADerivations.Foundations.PowerCommutationAndZeroSlack
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.StrictReserveAndLocalBasisBounds

/-! # Root-independent Horner row coefficient caps, power reflection, and full-rank nonvanishing

Zero-`GRH` module at arbitrary arity `n` eliminating the remaining solver-root
evaluations (`hG_samples`/`hZ_samples`) and sample-floor witnesses
(`hcaps_nz`/`hlow_nz`) on `CorrectedGramData`:
1. `rowCoeffCap` / `rowPowerCap` / `rowFullRank` (and unit-ball helpers) in
   `LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank` (8 theorems).
2. `CorrectedGramData` methods eliminating `samples`, `floorCaps`, and
   `sampleFloors` in favor of `rowPowerCap` and `fullRank` (9 theorems).

Structured into two namespaces matching Waves 25–32:
1. `LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank`
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (bounded_radius_mono subst_unit unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds
  (samples subst_samples)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation
  (sourceRadius subst_sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion
  (rowShape subst_values values)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct (factorsBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget
  (denominator denominator_positive size size_prefix subst_denominator subst_size)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal (listBody)
open _root_.LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors (bounded_of_power)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeProduct
  (determinant_numerator_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed scalarOne scalarZero subst_embed subst_scalarZero)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal
  (sampledValues sampled_value_at subst_sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingUniformResidual
  (root_row_at subst_rootRows)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows polynomial residualNumerator stageDenominator stageValueCaps
   stage_payments subst_polynomial subst_residualNumerator subst_stageDenominator)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicIteration (iterate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (norm_power)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embeddedMatrix inverseCheck multiplicationMatrix norm norm_nonzero norm_nonzero_of_full_rank)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicVandermondeResidual
  (coefficientRows subst_coefficientRows)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open _root_.LeanProofs.IPRA.Foundations.PowerCommutationAndZeroSlack
  (le_mul_one_of_le pw_comm unit_power_cleared_le zero_slack_cleared_le zero_slack_den_pos)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Root-independent Horner size bound on the monic polynomial coefficients of `X`. -/
def rowCoeffCap (X m R A B : PTm n) : Fm PTm n :=
  let G := values (coefficientRows X m) m (embed scalarZero)
  le (size G R (length G) * B) (A * denominator G)

ipra_subst rowCoeffCap
  [subst_size, subst_length, subst_values, subst_coefficientRows, subst_embed,
   subst_scalarZero, subst_denominator]

/-- Root-independent Horner size bound on the `s`-th power of `X` modulo `F`. -/
def rowPowerCap (F X m R A B s : PTm n) : Fm PTm n :=
  le one s ⋏ rowCoeffCap (iterate F X m scalarOne s) m R (pw A s) (pw B s)

/-- Full-rank certificate for the embedded multiplication matrix of `X` modulo `F`. -/
def rowFullRank (F X m : PTm n) : Fm PTm n :=
  rank (embeddedMatrix F X m) m m ≐ m

/-- Unit-ball specialization of `rowCoeffCap`. -/
def rowCoeffCapUnit (X m R : PTm n) : Fm PTm n :=
  rowCoeffCap X m R one one

/-- Unit-ball specialization of `rowPowerCap`. -/
def rowPowerCapUnit (F X m R s : PTm n) : Fm PTm n :=
  rowPowerCap F X m R one one s

/-- Evaluate a `rowCoeffCap` bound at any point `z` inside the radius-`R` disk. -/
theorem rowCoeffCap_eval_bound (X m z R A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z R one)
    (h : Γ ⊢[PRAAx] rowCoeffCap X m R A B) :
    Γ ⊢[PRAAx] bounded (evaluate (values (coefficientRows X m) m (embed scalarZero)) z) A B :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive _) hB h (size_prefix _ _ _ _ hz (le_refl _))

/-- Transfer `rowCoeffCap` to entry `i` of `sampledValues X m L`. -/
theorem rowCoeffCap_sampled_at (X m L R A B i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded (entry L i) R one)
    (h : Γ ⊢[PRAAx] rowCoeffCap X m R A B) :
    Γ ⊢[PRAAx] bounded (entry (sampledValues X m L) i) A B :=
  bound_congr (sampled_value_at X m L i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (rowCoeffCap_eval_bound X m (entry L i) R A B hB hz h)

/-- Derive `stageValueCaps F X P Q m A B zero t` from root-independent `rowCoeffCap`. -/
theorem rowCoeffCap_stageValueCaps (F X P Q m A B t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] rowCoeffCap X m (sourceRadius (polynomial F m)) A B) :
    Γ ⊢[PRAAx] stageValueCaps F X P Q m A B zero t := by
  have p := stage_payments (Γ := Γ) F X P Q m A B zero t
  have roots := actual_root_rows F m (stageDenominator F X P Q m A B zero t) hm p.andE₁
  unfold stageValueCaps factorsBounded
  ipra_enter [hi] with [hB, h, roots]
    using [subst_rowCoeffCap, subst_sourceRadius, subst_polynomial, subst_stageDenominator,
      subst_samples, subst_sampledValues, subst_unit, subst_rootRows, subst_residualNumerator]
  ipra_scope i sh Δ shifting [F, X, P, Q, m, A, B, t]
  have row := root_row_at _ _ _ _ _ _ _ roots hi
  have ev := rowCoeffCap_sampled_at X' m'
    (samples (polynomial F' m') m' (stageDenominator F' X' P' Q' m' A' B' zero t'))
    (sourceRadius (polynomial F' m')) A' B' i hi hB row.andE₁ h
  simp only [inst2, listBody, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact bounded_radius_mono _ _ _ _ _ hB (zero_slack_den_pos B' (unit t') hB (unit_positive t'))
    (zero_slack_cleared_le A' B' (unit t')) ev

/-- Reflect a norm bound on `X^s mod F` back to a norm bound on `X`. -/
theorem normBound_reflect_power (F X m A B s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hX : Γ ⊢[PRAAx] rowShape X m zero)
    (hs : Γ ⊢[PRAAx] le one s) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (embed (norm F (iterate F X m scalarOne s) m))
      (pw (pw A s) m) (pw (pw B s) m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F X m)) (pw A m) (pw B m) :=
  bounded_of_power (embed (norm F X m)) (pw A m) (pw B m) s hs (pw_one_le hB m)
    (bound_congr (norm_power F X m s hm len hf hX)
      (pw_comm A s m) (pw_comm B s m) h)

/-- Full rank of the embedded multiplication matrix implies `nonzero (norm F X m)`. -/
theorem rowFullRank_nonzero (F X m : PTm n) (hr : Γ ⊢[PRAAx] rowFullRank F X m) :
    Γ ⊢[PRAAx] nonzero (norm F X m) :=
  determinant_numerator_positive (multiplicationMatrix F X m) m
    (norm_nonzero_of_full_rank F X m hr)

/-- Build `rowCoeffCapUnit` from a plain unscaled Horner size comparison. -/
theorem rowCoeffCap_unit_of_le (X m R : PTm n)
    (h : let G := values (coefficientRows X m) m (embed scalarZero)
      Γ ⊢[PRAAx] le (size G R (length G)) (denominator G)) :
    Γ ⊢[PRAAx] rowCoeffCapUnit X m R :=
  le_mul_one_of_le _ _ h

/-- Build `rowPowerCapUnit` from a plain unscaled Horner size comparison at power `s ≥ 1`. -/
theorem rowPowerCap_unit_of_le (F X m R s : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : let G := values (coefficientRows (iterate F X m scalarOne s) m) m (embed scalarZero)
      Γ ⊢[PRAAx] le (size G R (length G)) (denominator G)) :
    Γ ⊢[PRAAx] rowPowerCapUnit F X m R s :=
  .andI hs (unit_power_cleared_le _ _ s (le_mul_one_of_le _ _ h))

/-- Explicit inverse check implies `nonzero (norm F X m)`. -/
theorem rowUnitTest_nonzero (F X Y m : PTm n) (h : Γ ⊢[PRAAx] inverseCheck F X Y m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F X m) :=
  determinant_numerator_positive (multiplicationMatrix F X m) m (norm_nonzero F X Y m h)

#print axioms rowCoeffCap_eval_bound
#print axioms rowCoeffCap_sampled_at
#print axioms rowCoeffCap_stageValueCaps
#print axioms normBound_reflect_power
#print axioms rowFullRank_nonzero
#print axioms rowCoeffCap_unit_of_le
#print axioms rowPowerCap_unit_of_le
#print axioms rowUnitTest_nonzero

end LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank

-- ============================================================================
-- Section 2: Zero-solver-root coefficient and full-rank methods on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (GramRates toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicIteration (iterate shape)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped)
open _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank
  (normBound_reflect_power rowCoeffCap_stageValueCaps rowFullRank_nonzero)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

private theorem prime_two_here : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

def rowCoeffCap (X A B : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank.rowCoeffCap
    X a.degree a.sourceRad A B

def rowPowerCap (X A B s : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank.rowPowerCap
    a.F X a.degree a.sourceRad A B s

def fullRank (r : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank.rowFullRank
    a.F (a.H r) a.degree

def fullRankOf (X : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank.rowFullRank
    a.F X a.degree

/-- Produce `a.samples X W A B zero` from root-independent `a.rowCoeffCap X A B`. -/
theorem samples_of_rowCoeffCap (X W A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] a.rowCoeffCap X A B) :
    Γ ⊢[PRAAx] a.samples X W A B zero :=
  rowCoeffCap_stageValueCaps a.F X (a.companion W) (appendZero (a.vector W))
    a.degree A B (a.clock X A B zero) hm hB h

/-- Deduce `a.normBound X A B` from root-independent `a.rowCoeffCap X A B`. -/
theorem normBound_of_rowCoeffCap (X W A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hX : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hB : Γ ⊢[PRAAx] le one B) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.rowCoeffCap X A B) :
    Γ ⊢[PRAAx] a.normBound X A B :=
  a.estimated X W A B zero hm hX hB sep (a.samples_of_rowCoeffCap X W A B hm hB h)

/-- Deduce `a.normBound X A B` from root-independent `a.rowPowerCap X A B s`. -/
theorem normBound_of_rowPowerCap (X W A B s : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hX : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hB : Γ ⊢[PRAAx] le one B) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.rowPowerCap X A B s) :
    Γ ⊢[PRAAx] a.normBound X A B :=
  normBound_reflect_power a.F X a.degree A B s hm (sequence_length _ _ _) (shaped _ _) hX
    h.andE₁ hB
    (a.normBound_of_rowCoeffCap (iterate a.F X a.degree scalarOne s) W (pw A s) (pw B s)
      hm (shape _ _ _ _ _) (pw_one_le hB s) sep h.andE₂)

/-- Nonvanishing of `a.q r` directly from full rank of its embedded multiplication matrix. -/
theorem q_nonzero_of_fullRank (r : PTm n) (hr : Γ ⊢[PRAAx] a.fullRank r) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  rowFullRank_nonzero a.F (a.H r) a.degree hr

/-- Nonvanishing of `a.q r` from full ranks of the three factor matrices `D`, `G`, and `Z`. -/
theorem q_nonzero_of_factor_fullRanks (r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hG : Γ ⊢[PRAAx] a.fullRankOf a.G)
    (hZ : Γ ⊢[PRAAx] a.fullRankOf a.Z) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  (valuation (two : PTm n) a.F a.D a.G a.Z a.degree (a.auxiliary r) prime_two_here hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    (rowFullRank_nonzero a.F a.D a.degree hD)
    (rowFullRank_nonzero a.F a.G a.degree hG)
    (rowFullRank_nonzero a.F a.Z a.degree hZ)).andE₁

/-- Deduce all three factor `norms` with ZERO solver-root evaluations. -/
theorem norms_of_strict_and_powerCaps (r D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col s_rem s_G s_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG_pow : Γ ⊢[PRAAx] a.rowPowerCap a.G one one s_G)
    (hZ_pow : Γ ⊢[PRAAx] a.rowPowerCap a.Z one one s_Z) :
    Γ ⊢[PRAAx] a.norms r (toGramRates b D (a.auxiliary r)) :=
  a.norms_of_unit_bounds r D b hD hg_nonneg hv_nonneg
    (a.gramNormBound_of_strictRateTests_auto r W A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)) hm hh hr (toGramRates_positive b D (a.auxiliary r) hD) sep tests)
    (a.normBound_of_rowPowerCap a.G W one one s_G hm (shaped _ _) (le_refl one) sep hG_pow)
    (a.normBound_of_rowPowerCap a.Z W one one s_Z hm (shaped _ _) (le_refl one) sep hZ_pow)

/-- Deduce `signedArchimedean` for `a.q r` with ZERO solver-root evaluations. -/
theorem signedArchimedean_of_strict_and_powerCaps (r S D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col s_rem s_G s_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG_pow : Γ ⊢[PRAAx] a.rowPowerCap a.G one one s_G)
    (hZ_pow : Γ ⊢[PRAAx] a.rowPowerCap a.Z one one s_Z) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) :=
  a.signedArchimedean_of_norms r S D b hm hD
    (a.norms_of_strict_and_powerCaps r D b W A_col B_col C_col D_col s_rem s_G s_Z
      hm hh hr hD hg_nonneg hv_nonneg sep tests hG_pow hZ_pow)

/-- Logarithmic bound on `a.q r` with ZERO solver-root evaluations and ZERO floor/unit witnesses. -/
theorem log_of_strict_powerCaps_and_fullRank (r P D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col s_rem s_G s_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG_pow : Γ ⊢[PRAAx] a.rowPowerCap a.G one one s_G)
    (hZ_pow : Γ ⊢[PRAAx] a.rowPowerCap a.Z one one s_Z)
    (hrank : Γ ⊢[PRAAx] a.fullRank r) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_norms r P D b hm hD (a.q_nonzero_of_fullRank r hrank)
    (a.norms_of_strict_and_powerCaps r D b W A_col B_col C_col D_col s_rem s_G s_Z
      hm hh hr hD hg_nonneg hv_nonneg sep tests hG_pow hZ_pow)

/-- Deduce finite-place `signedBounds` for `a.q r` from `a.fullRank r` and `a.finiteNetChecks`. -/
theorem finiteNet_signedBounds_of_fullRank (a_zb E_zb : ZB) (c : PTm 1) (V_idx : PTm 2)
    (r S N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hrank : Γ ⊢[PRAAx] a.fullRank r)
    (tests : Γ ⊢[PRAAx] a.finiteNetChecks a_zb E_zb c V_idx r S N x) :
    Γ ⊢[PRAAx] signedBounds (table (net a_zb E_zb c) N C x) C (a.q r) S a.degree :=
  _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds.finiteNet_signedBounds
    a_zb E_zb c V_idx a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree a.gamma a.volume (a.auxiliary r) S N C x hN hm
    (a.q_nonzero_of_fullRank r hrank) tests

#print axioms samples_of_rowCoeffCap
#print axioms normBound_of_rowCoeffCap
#print axioms normBound_of_rowPowerCap
#print axioms q_nonzero_of_fullRank
#print axioms q_nonzero_of_factor_fullRanks
#print axioms norms_of_strict_and_powerCaps
#print axioms signedArchimedean_of_strict_and_powerCaps
#print axioms log_of_strict_powerCaps_and_fullRank
#print axioms finiteNet_signedBounds_of_fullRank

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
