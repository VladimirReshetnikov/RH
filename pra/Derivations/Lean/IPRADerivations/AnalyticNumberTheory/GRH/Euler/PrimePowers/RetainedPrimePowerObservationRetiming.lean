import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision

/-! Refining the actual prime-power coefficient observations in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerObservationRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lpf_congr)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianEuclideanDistanceName (point_cn_at)
open GaussianGammaFiniteApproximantName (logF log_regular log_sample_at)
open GeneratedExponentTables (count)
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample table_sample_at)
open ComplexPhase (logSample)
open RetainedCharacterTablePrecision (retained_table_distance)
open RetainedPrimePowerCoefficients (base base_prime base_divides coefficient indicator)
open GaussianRationalRiemannRefinement (term_distance_at)
open GaussianNameArithmetic (product_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Retiming the original harmonic-log mesh at a fixed positive argument. -/
theorem log_later (N l l' : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le l l') :
    Γ ⊢[PRAAx] distanceBounded (logSample l' N) (logSample l N) two (unit l) := by
  have exactNear := distance_congr (log_sample_at l' N) (log_sample_at l N) (.eqRefl _) (.eqRefl _)
    (point_cn_at logF N l' l (log_regular N hN))
  ipra_radius_mono exactNear with [GaussianExponentialReference.unit_monotone hl]
    using [GaussianEuclideanPointDistance.unit, unit]

/-- The live row of the actual generated exponent packet, at the same
integer argument and two ordered character precisions. -/
theorem character_later (q ordinal c c' N v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor v) c) (hcc : Γ ⊢[PRAAx] le c c') :
    Γ ⊢[PRAAx] distanceBounded (sample q ordinal c' N) (sample q ordinal c N) productBudget (unit v) := by
  have qpos := Common.pos_of_one_le hq
  have near := term_distance_at rowBody rowBody q _ _ productBudget (unit v) (rem N q)
    (retained_table_distance q ordinal c c' v qpos hi hc hcc)
    (LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative.rem_lt' qpos N)
  rw [row_body_at, row_body_at] at near
  exact distance_congr (table_sample_at q ordinal c' N qpos) (table_sample_at q ordinal c N qpos)
    (.eqRefl _) (.eqRefl _) near

private theorem base_bound (N B : PTm n)
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] le (base N) (unit B) := by
  ipra_rcases le_total N two as hle | hge with [hB, hN]
  · have e : (le N two :: Γ) ⊢[PRAAx] base N ≐ base zero :=
      lpf_congr (congrSucc (congrSucc (hle.eqTrans (zero_monus two).eqSymm)))
    have cap : (le N two :: Γ) ⊢[PRAAx] le (base zero) two :=
      le_congr (lpf_congr (congrSucc (congrSucc (zero_monus two))).eqSymm) (.eqRefl _)
        (LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd zero).andE₂
    ipra_le! with [e, cap, hB]
  · exact le_trans (base_divides N hge).andE₂ hN

private theorem indicator_bound (N : PTm n) : Γ ⊢[PRAAx] le (indicator N) one := by
  have cases : Γ ⊢[PRAAx] (indicator N ≐ zero) ⋎ (indicator N ≐ one) := by
    unfold indicator
    apply bit_cases
  ipra_rcases cases as e | e
  · ipra_le! with [e]
  · ipra_le! with [e]

/-- The two literal samplers in a prime-power coefficient can be
refined together, with the same prime base, exponent test, and packet. -/
theorem coefficient_later (q ordinal c c' l l' N B v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c)
    (hcv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) c) (hcc : Γ ⊢[PRAAx] le c c')
    (hlv : Γ ⊢[PRAAx] le v l) (hll : Γ ⊢[PRAAx] le l l')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient q ordinal c' l' N)
      (coefficient q ordinal c l N) (productBudget*B+num 4) (unit v) := by
  let b := base N
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos [(base_prime (Γ := Γ) N).andE₁] using [b]
  have charBound : Γ ⊢[PRAAx] bounded (sample q ordinal c N) two one := by
    ipra_radius_mono LocalEulerScheduledUnit.sample_unit_reserve q ordinal c N (Common.pos_of_one_le hq) hi hc
  have logBound := NonprincipalHarmonicLogDyadicBound.log_sample_bounded l' b B hb (base_bound N B hB hN)
  have logNear : Γ ⊢[PRAAx] distanceBounded (logSample l' b) (logSample l b) two (unit v) := by
    ipra_radius_mono log_later b l l' hb hll with [GaussianExponentialReference.unit_monotone hlv]
  have weighted := product_distance _ _ _ _ _ _ _ _ _ (unit_positive v)
    (character_later q ordinal c c' N v hq hi hcv hcc) logNear logBound charBound
  have mask := bounded_radius_mono_one (Γ := Γ) (indicator_bound N) (CharacterPiRadius.natural_point_bounded (indicator N))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ (unit_positive v) mask weighted)

open RetainedPrimePowerEulerLine (source subst_source term subst_data body body_at prefixSample)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianCoefficientNameBounds (subst_unit)

def retimes (v c c' l l' K K' p p' : PTm n) : Fm PTm n :=
  (le (phasePrecisionFloor v) c ⋏ le c c') ⋏ (le v l ⋏ le l l') ⋏
    (le v K ⋏ le K K') ⋏ (le v p ⋏ le p p')

ipra_subst retimes [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

def rowCost (B : PTm n) : PTm n :=
  (productBudget*B+num 4)*num 3+(two*binaryLength (unit B))*num 4

ipra_subst rowCost [productBudget,pw,subst_ap2,subst_binaryLength,subst_unit,
  two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- At a fixed index the precise prime-power observation can be
retimed in all four samplers together. -/
theorem row_later (q ordinal c c' l l' K K' p p' tpos tneg D i B v : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hr : Γ ⊢[PRAAx] retimes v c c' l l' K K' p p')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le (succ i) (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (term q ordinal c' l' K' p' tpos tneg D (succ i))
      (term q ordinal c l K p tpos tneg D (succ i)) (rowCost B) (unit v) := by
  let N := succ i
  let L := binaryLength (unit B)
  dsimp only [source] at hs
  dsimp only [retimes] at hr
  ipra_rcases hs as ⟨hq, ho, hc, _, hD⟩ with [hr, hB, hN]
  ipra_rcases hr as ⟨⟨hcv, hcc⟩, ⟨hlv, hll⟩, ⟨hKv, hKK⟩, ⟨hpv, hpp⟩⟩ with [hq, ho, hc, hD, hB, hN]
  have hN₁ : Γ ⊢[PRAAx] le one N := by ipra_pos using [N]
  have co := coefficient_later q ordinal c c' l l' N B v hq ho hc hcv hcc hlv hll hB hN
  have weight := RawCharacterWeightPrecision.weighted_phase_later K K' p' two one tpos tneg D N
    (le_refl one) hKK (.andI hN₁ hD)
  have phase := RawCharacterPrecision.weighted_phase_later K p p' two one tpos tneg D N hN₁ hpp
  have combined : Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K' p' two one tpos tneg D N)
      (ComplexQuarticVariation.weightedPhase K p two one tpos tneg D N) (num 4) (unit v) := by
    ipra_metric_chain [weight, phase]
      with [GaussianExponentialReference.unit_monotone hKv, GaussianExponentialReference.unit_monotone hpv]
  have coefficientSize : Γ ⊢[PRAAx] bounded (coefficient q ordinal c l N) (two*L) one := by
    ipra_radius_mono RetainedPrimePowerCoefficients.coefficient_bound q ordinal c l N (unit B) hq ho hc hN
  have phaseSize := CorrectedCharacterScheduledTail.weight_bounded_three K' p' two one tpos tneg D i hD
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ _ _ (unit_positive v) co combined phaseSize coefficientSize)

/-- The exact finite Euler sum at an unchanged cutoff has a primitive
recursive retiming budget, uniform in the signed ordinate. -/
theorem same_cutoff (M q ordinal c c' l l' K K' p p' tpos tneg D B v : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hr : Γ ⊢[PRAAx] retimes v c c' l l' K K' p p')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hM : Γ ⊢[PRAAx] le M (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample M q ordinal c' l' K' p' tpos tneg D)
      (prefixSample M q ordinal c l K p tpos tneg D) (M*rowCost B) (unit v) := by
  apply sum_distance body body M _ _ (rowCost B) (unit v) (unit_positive v)
  ipra_enter [live] with [src := hs, timing := hr, b := hB, m := hM]
    using [subst_source, subst_retimes, subst_data, subst_rowCost, subst_unit, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact distance_congr (body_at _ _ _ _ _ _ _ _ _ (var 0)).eqSymm (body_at _ _ _ _ _ _ _ _ _ (var 0)).eqSymm
    (.eqRefl _) (.eqRefl _) (row_later _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) _ _ src timing b (le_trans live m))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerObservationRetiming
