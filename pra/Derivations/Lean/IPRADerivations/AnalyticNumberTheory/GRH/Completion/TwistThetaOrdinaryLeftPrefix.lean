import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelAllHigh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReciprocalSlice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryBoundaryClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonClock
import IPRADerivations.Core.RewriteTactics

/-! The actual ordinary plain prefix follows from the extended compact
Poisson comparison. Both native coefficient cutoffs are restored before
applying the detector bound on the compact part. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLeftPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open RectangularGridIndex (column last row)
open TwistChoiceSelection (parameters)
open TwistThetaCommonChartSchedule (columns)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (origin_polynomial_split)
open TwistThetaCompactReflectedTruncation (stored_compact_rows)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAbelHead (headBudget)
open TwistThetaOrdinaryAbelAllHigh (all_high_prefix width_head_guards)
open TwistThetaOrdinaryAbelBudget (head_cost_paid)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards stored_head_on_chart)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryPoissonClock (restore_extended_rows)
open TwistThetaOrdinaryReciprocalSlice (stored_compact_slice)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedLogCap storedDegree)
open TwistThetaOrdinaryStoredSubstitution (substSchedule subst_uniform subst_storedPlainPrefix)
open TwistThetaOrdinaryBoundaryClosure (leftPrefixInputs subst_selectorData target_of_left_prefix)
open TwistThetaOrdinaryStoredResidual (storedResidual)
open TwistThetaOrdinaryStripResidual (degree)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalOriginalMajorants (poissonRows)
open TwistThetaStripBoundaryInputs (gridPoint boundaryRadius)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripInteriorCaps (computedMeshFloor)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator width)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator indexed_vertex)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reciprocal comparison on the actual compact prefix, before
discarding the appended finite tails on the two sides. -/
def extendedCompactRows (d t z Y C p extraLow extraHigh : PTm n) : Fm PTm n :=
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let A := quo V (num 16*succ d)
  poissonRows plainBody plainBody (succ d) V A (monus I A)
    (J.columns+extraLow) (coefficientCutoff t+extraHigh) d one J.rowClock p zero zero z t (num 4*num 64)

@[simp] theorem subst_extendedCompactRows {m : ℕ} (σ : Fin n → PTm m)
    (d t z Y C p extraLow extraHigh : PTm n) :
    Fm.subst (extendedCompactRows d t z Y C p extraLow extraHigh) σ =
      extendedCompactRows (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y)
        (Syn.subst σ C) (Syn.subst σ p) (Syn.subst σ extraLow) (Syn.subst σ extraHigh) := by
  have chart := subst_uniform σ t z Y C
  simp [extendedCompactRows, ← chart, substSchedule, one]

/-- The comparison at independently chosen late observations before
restoring the two cutoffs and the original low clock. -/
def cofinalCompactRows (d t z Y C pLow pHigh extraLow extraHigh : PTm n) : Fm PTm n :=
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let A := quo V (num 16*succ d)
  le J.rowClock pLow ⋏
    poissonRows plainBody plainBody (succ d) V A (monus I A)
      (J.columns+extraLow) (coefficientCutoff t+extraHigh) d one pLow pHigh zero zero z t (num 4*(two*num 64))

@[simp] theorem subst_cofinalCompactRows {m : ℕ} (σ : Fin n → PTm m)
    (d t z Y C pLow pHigh extraLow extraHigh : PTm n) :
    Fm.subst (cofinalCompactRows d t z Y C pLow pHigh extraLow extraHigh) σ =
      cofinalCompactRows (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y)
        (Syn.subst σ C) (Syn.subst σ pLow) (Syn.subst σ pHigh) (Syn.subst σ extraLow) (Syn.subst σ extraHigh) := by
  have chart := subst_uniform σ t z Y C
  simp [cofinalCompactRows, ← chart, substSchedule, one, two]

/-- The compact part of the exact prefix starts only after the Abel seam. -/
def storedCompactRows (d t z Y C p : PTm n) : Fm PTm n :=
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let A := quo V (num 16*succ d)
  le A I ⟶ poissonRows plainBody plainBody (succ d) V A (monus I A)
    J.columns (coefficientCutoff t) d one J.rowClock p zero zero z t (num 64)

@[simp] theorem subst_storedCompactRows {m : ℕ} (σ : Fin n → PTm m)
    (d t z Y C p : PTm n) :
    Fm.subst (storedCompactRows d t z Y C p) σ =
      storedCompactRows (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y)
        (Syn.subst σ C) (Syn.subst σ p) := by
  have chart := subst_uniform σ t z Y C
  simp [storedCompactRows, ← chart, substSchedule, one]

private theorem compact_guards (d t z Y C : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (conductor : Γ ⊢[PRAAx] le (succ d) (t*t)) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let P := succ d
    let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
    let A := quo V (num 16*P)
    let L := monus I A
    (Γ ⊢[PRAAx] le A I) →
      (Γ ⊢[PRAAx] le one A ⋏ le one V ⋏ le ((A+L)*t) V ⋏ ((num 16*P)*A ≐ V)) := by
  intro J V P I A L after
  ipra_rcases head_chart_guards P t z Y C (Common.one_le_succ d) ht conductor as ⟨hV, _, _, fit, _, hA, seam, _⟩
  have cut : Γ ⊢[PRAAx] A+L ≐ I := (eq_add_of_le after).eqSymm
  have below := le_congr (congrMul cut.eqSymm (.eqRefl t)) (.eqRefl _) fit
  have readSeam : Γ ⊢[PRAAx] (num 16*P)*A ≐ num 16*(P*A) := by ipra_ring
  exact .andI hA (.andI hV (.andI below (readSeam.eqTrans seam)))

theorem stored_of_extended (d t z Y C p extraLow extraHigh : PTm n)
    (scale : Γ ⊢[PRAAx] le (num 64) t) (conductor : Γ ⊢[PRAAx] le (succ d) (t*t))
    (comparison : Γ ⊢[PRAAx] extendedCompactRows d t z Y C p extraLow extraHigh) :
    Γ ⊢[PRAAx] storedCompactRows d t z Y C p := by
  unfold storedCompactRows
  ipra_enter [after] with [scale, conductor, comparison]
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let A := quo V (num 16*succ d)
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let L := monus I A
  let Δ := le A I :: Γ
  have h64 : Δ ⊢[PRAAx] le one (num 64 : PTm n) := by ipra_le!
  ipra_rcases (compact_guards d t z Y C (le_trans h64 scale) conductor) after as ⟨hA, hV, below, seam⟩
  exact stored_compact_rows (succ d) V A L J.columns extraLow (coefficientCutoff t) extraHigh
    d J.rowClock p z t (num 64) (le_trans (by ipra_le!) scale) h64 scale (Common.one_le_succ d)
    hA hV below seam conductor (le_add_right _ _) (le_refl _) comparison

/-- Pay the exact stored rows from both later theta observations and
arbitrarily extended coefficient cutoffs. -/
theorem stored_of_cofinal (d t z Y C pLow pHigh extraLow extraHigh : PTm n)
    (scale : Γ ⊢[PRAAx] le (num 128) t) (conductor : Γ ⊢[PRAAx] le (succ d) (t*t))
    (comparison : Γ ⊢[PRAAx] cofinalCompactRows d t z Y C pLow pHigh extraLow extraHigh) :
    Γ ⊢[PRAAx] storedCompactRows d t z Y C pHigh := by
  unfold storedCompactRows
  ipra_enter [after] with [scale, conductor, comparison]
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let A := quo V (num 16*succ d)
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let L := monus I A
  let Δ := le A I :: Γ
  have h64 : Δ ⊢[PRAAx] le one (num 64 : PTm n) := by ipra_le!
  have large : Δ ⊢[PRAAx] le (num 48 : PTm n) t := le_trans (by ipra_le!) scale
  have enough : Δ ⊢[PRAAx] le (two*num 64 : PTm n) t := le_congr (by ipra_ring) (.eqRefl _) scale
  ipra_rcases (compact_guards d t z Y C (le_trans (by ipra_le!) large) conductor) after as ⟨hA, hV, below, seam⟩
  unfold cofinalCompactRows at comparison
  ipra_rcases comparison as ⟨late, extended⟩
  exact (restore_extended_rows (succ d) d t z Y C (coefficientCutoff t) A L
    pLow pHigh (num 64) extraLow extraHigh large (Common.one_le_succ d) h64 (le_refl _) enough
    hA conductor (le_refl _)) hV below seam late extended

private theorem time_floor (q g W h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W) :
    Γ ⊢[PRAAx] le (num 128) (pw (q*W) g) := by
  ipra_rcases (width_head_guards q g W h hq hg scheduled) as ⟨large, base⟩
  have hS := le_trans (pw_one_le Common.one_le_two g) base
  have exponents : Γ ⊢[PRAAx] le (num 7) (num 50) := by ipra_le!
  have first := le_congr (pw_numeral 2 7) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exponents)
  have second := le_congr (pw_one (q*W)) (.eqRefl _) (pw_le_pw_exp hS hg)
  exact le_trans first (le_trans large second)

set_option maxHeartbeats 1100000 in
/-- The remaining left-prefix norm follows from the exact stored
compact comparison. If the prefix ends before the seam, the native Abel
estimate pays the whole prefix directly. -/
private theorem prefix_bound_of_rows (d q a g W s p₀ p z h b i : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let S := q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] storedCompactRows d t z Y C p) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedPlainPrefix d t z Y C) (gridPoint Y b i)) (two*C) one) := by
  intro S t Y C later poisson
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let r := J.rowClock
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let P := succ d
  let A := quo V (num 16*P)
  let L := monus I A
  let M := radius Y+one
  let E := storedLogCap t J
  let D := denominator b
  let B := phaseDenominator D
  let w := shifted (phaseNumerator (column (width b) i) D (imaginaryNumerator Y b (row (width b) i))) B
  ipra_rcases (width_head_guards q g W h hq hg scheduled) as ⟨large, base⟩
  have hS : Γ ⊢[PRAAx] le one S := le_trans (pw_one_le Common.one_le_two g) base
  have ht : Γ ⊢[PRAAx] le one t := pw_one_le hS g
  have scale : Γ ⊢[PRAAx] le (num 64) t := le_trans (by ipra_le!) (time_floor q g W h hq hg scheduled)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  have paidConductor : Γ ⊢[PRAAx] le P (t*t) := le_congr (.eqRefl _)
    (by unfold t; ipra_pow_eq) conductor
  ipra_rcases (head_chart_guards P t z Y C hP ht paidConductor)
    as ⟨_, _, _, _, _, _, seam, _⟩
  ipra_cases le_total I A as [before, after]
    with [hd, odd, hq, hW, size, hg, scheduled, conductor, hb, hi, clock₀, clock, off,
      later, poisson, scale, ht, hP, paidConductor, seam, large, base]
  · have high := le_congr (.eqRefl _) seam (mul_le_mul_left (num 16) (mul_le_mul_left P before))
    exact (all_high_prefix d q g W z h b i hd odd hq hg scheduled conductor hb hi) high
  · let Δ := le A I :: Γ
    have cut : Δ ⊢[PRAAx] A+L ≐ I := (eq_add_of_le after).eqSymm
    have clip : Δ ⊢[PRAAx] le (A+L) I := le_congr cut.eqSymm (.eqRefl _) (le_refl I)
    have compactRows := poisson.impE after
    have hB : Δ ⊢[PRAAx] le one B := by
      ipra_pos with [denominator_positive b hb] using [D, B, phaseDenominator]
    ipra_rcases (indexed_vertex Y b i hb hi) as ⟨⟨_, phase, _, disk⟩, readPoint⟩
    have diskM : Δ ⊢[PRAAx] bounded (coefficient w B) M one :=
      bounded_radius_mono_one (le_add_right (radius Y) one) disk
    have head := (stored_head_on_chart d t z Y C A w (radius Y) B hd odd ht paidConductor hB phase diskM)
      after (le_refl A)
    have compact := (stored_compact_slice d q a g W s p₀ p z Y L w (radius Y) B
      hq hW size scale paidConductor hB phase diskM clock₀ clock off) clip later compactRows
    have budget := head_cost_paid S g P hP large base conductor
    have charge : Δ ⊢[PRAAx] le (one+headBudget P) (S*S) := by
      have loose : Δ ⊢[PRAAx] le (one+headBudget P) (num 64*(num 320*(TwistCharacterPowerBound.dyadicExponent P+two)+one)) :=
        by unfold headBudget; ipra_le!
      exact le_trans loose budget
    let point := centered w B
    have terminal : Δ ⊢[PRAAx] storedPlainPrefix d t z Y C ≐
        originPolynomial plainBody (A+L) J.columns d V one r zero z M E r := by
      change Δ ⊢[PRAAx] originPolynomial plainBody I J.columns d V one r zero z M E r ≐
        originPolynomial plainBody (A+L) J.columns d V one r zero z M E r
      ipra_congr! with [cut.eqSymm]
    have split := origin_polynomial_split (Γ := Δ) plainBody A L J.columns d V one r zero z M E r point
    have read := (evaluate_congr terminal readPoint.eqSymm).eqTrans split
    have sum := bounded_sum_one (bounded_radius_mono_one charge head) compact
    have cap : Δ ⊢[PRAAx] le (S*S+(S*S+one)) (two*C) := by
      refine le_congr (.eqRefl _) ?_ (le_add_right (S*S+(S*S+one)) (num 5))
      unfold C
      ipra_ring
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one cap sum)

/-- The remaining left-prefix norm follows from the one literal extended
compact comparison. If the prefix ends before the seam, the native Abel
estimate pays the whole prefix directly. -/
theorem prefix_bound (d q a g W s p₀ p z h b i extraLow extraHigh : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let S := q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] extendedCompactRows d t z Y C p extraLow extraHigh) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedPlainPrefix d t z Y C) (gridPoint Y b i)) (two*C) one) := by
  intro S t Y C later comparison
  have scale : Γ ⊢[PRAAx] le (num 64) t := le_trans (by ipra_le!) (time_floor q g W h hq hg scheduled)
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  exact (prefix_bound_of_rows d q a g W s p₀ p z h b i hd odd hq hW size hg scheduled conductor
    hb hi clock₀ clock off) later (stored_of_extended d t z Y C p extraLow extraHigh scale paid comparison)

ipra_subst TwistThetaPanelSchedule.precision
ipra_subst TwistThetaReciprocalDetectorClock.normClock [TwistThetaLeftMellinFineCells.thetaRadius]

set_option maxHeartbeats 900000 in
/-- The extended compact comparison on the original time chart pays the
object-language left-prefix premise for the ordinary strip certificate. -/
private theorem left_prefix_of_rows (d q a g W s p₀ p z h b : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let Y := stripHeight (q*W) g h
    let C := (q*W)*(q*W)+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] storedCompactRows d t z Y C p) →
    (Γ ⊢[PRAAx] leftPrefixInputs (storedPlainPrefix d t z Y C) Y b (two*C)) := by
  intro t Y C later poisson
  unfold leftPrefixInputs
  ipra_enter [hi, _left] with [hd, odd, hq, hW, size, hg, scheduled, conductor, hb, clock₀, clock, off, later, poisson]
    using [Y, t, C, AnalyticNumberTheory.Fermat.subst_prime, TwistThetaWidthRefinedScores.subst_widthPrecision,
      subst_selectorData, subst_inst2, subst_storedPlainPrefix, subst_storedCompactRows,
      TwistThetaStripBoundaryInputs.gridPoint]
  ipra_scope i sh Δ
  exact (prefix_bound_of_rows (sh d) (sh q) (sh a) (sh g) (sh W) (sh s) (sh p₀) (sh p) (sh z) (sh h)
    (sh b) i hd odd hq hW size hg scheduled conductor hb hi clock₀ clock off)
    later poisson

/-- The extended compact comparison on the original time chart pays the
object-language left-prefix premise for the ordinary strip certificate. -/
theorem left_prefix_of_compact (d q a g W s p₀ p z h b extraLow extraHigh : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let Y := stripHeight (q*W) g h
    let C := (q*W)*(q*W)+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] extendedCompactRows d t z Y C p extraLow extraHigh) →
    (Γ ⊢[PRAAx] leftPrefixInputs (storedPlainPrefix d t z Y C) Y b (two*C)) := by
  intro t Y C later comparison
  have scale : Γ ⊢[PRAAx] le (num 64) t := le_trans (by ipra_le!) (time_floor q g W h hq hg scheduled)
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  exact (left_prefix_of_rows d q a g W s p₀ p z h b hd odd hq hW size hg scheduled conductor
    hb clock₀ clock off) later (stored_of_extended d t z Y C p extraLow extraHigh scale paid comparison)

set_option maxHeartbeats 850000 in
/-- The compact reciprocal comparison supplies the original stored residual
bound at the literal rational target. -/
theorem target_of_stored_rows (d q a g W s p₀ p z h clock j A D : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) g) clock)
    (hj : Γ ⊢[PRAAx] le (stripHeight (q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] storedCompactRows d t z Y C p) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S))) := by
  intro S Y t C later poisson
  let P := storedResidual d t z Y C
  let m := storedDegree t z Y C
  let b := computedMeshFloor P (degree m m m) S g h clock j*D
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ _ (Common.one_le_succ _) hD
  have left := (left_prefix_of_rows d q a g W s p₀ p z h b
    hd odd hq hW size hg scheduled conductor hb clock₀ clockP off) later poisson
  exact (target_of_left_prefix d q a g W s p₀ z h clock j A D B hd odd hq hW size hg large
    scheduled clock₀ off hD hp hj hA hRight hB) left

/-- The compact reciprocal comparison supplies the original stored residual
bound at the literal rational target. -/
theorem target_of_compact (d q a g W s p₀ p z h clock j A D extraLow extraHigh : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) g) clock)
    (hj : Γ ⊢[PRAAx] le (stripHeight (q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] extendedCompactRows d t z Y C p extraLow extraHigh) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S))) := by
  intro S Y t C later comparison
  have scale : Γ ⊢[PRAAx] le (num 64) t := le_trans (by ipra_le!) (time_floor q g W h hq hg scheduled)
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  exact (target_of_stored_rows d q a g W s p₀ p z h clock j A D B hd odd hq hW size hg large scheduled conductor
    clock₀ clockP off hD hp hj hA hRight hB) later
    (stored_of_extended d t z Y C p extraLow extraHigh scale paid comparison)

/-- The original rational target bound allows independently chosen later
clocks before truncating the compact reciprocal comparison. -/
theorem target_of_cofinal (d q a g W s p₀ pLow p z h clock j A D extraLow extraHigh : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) g) clock)
    (hj : Γ ⊢[PRAAx] le (stripHeight (q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] cofinalCompactRows d t z Y C pLow p extraLow extraHigh) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S))) := by
  intro S Y t C later comparison
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  exact (target_of_stored_rows d q a g W s p₀ p z h clock j A D B hd odd hq hW size hg large scheduled conductor
    clock₀ clockP off hD hp hj hA hRight hB) later
    (stored_of_cofinal d t z Y C pLow p extraLow extraHigh (time_floor q g W h hq hg scheduled) paid comparison)

#print axioms prefix_bound
#print axioms left_prefix_of_compact
#print axioms target_of_compact
#print axioms target_of_cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLeftPrefix
