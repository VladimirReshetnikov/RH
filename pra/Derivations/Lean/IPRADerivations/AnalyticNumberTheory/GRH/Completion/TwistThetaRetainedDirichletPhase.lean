import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedDirichletPhaseBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinCommonColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDirichletPrefix

/-! Compare the stored and native Dirichlet prefixes throughout the
strip. The two angular clocks can occur in either order. Their common
precision pays the coefficient variation before finite summation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedDirichletPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_triangle_same distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces induces)
open TwistThetaCharacterAmplitudes (characterBody rawCharacterBody character_at raw_character_at character_distance)
open TwistThetaCoefficientPhaseTransfer (nativeData subst_nativeData subst_data native_clock_transfer rowError subst_rowError)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedDirichletPhaseBudget (demand detector_paid native_paid)
open TwistThetaRetainedPrimitiveData (data)
open TwistThetaRightDirichletPrefix (dirichletPrefix term_at subst_prefixData)
open TwistThetaStripMellinCommonColumn (strip_coefficient_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phase_floor {u s : PTm n} (h : Γ ⊢[PRAAx] le u s) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor u) (phaseClock (succ s)) := by
  unfold phaseClock phasePrecisionFloor
  ipra_le! with [h]

private theorem coefficient_near (Q o s c a u i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (paid : Γ ⊢[PRAAx] le u s) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c) :
    Γ ⊢[PRAAx] distanceBounded (inst2 characterBody i (data Q o s))
      (inst2 rawCharacterBody i (nativeData Q o c a)) rowError (unit u) := by
  let q := conductor Q o
  let b := primitiveOrdinal Q o
  let p := phaseClock (succ s)
  have selected := selected_induces Q o (Common.pos_of_one_le hQ) ho
  unfold induces at selected
  ipra_rcases selected as ⟨good, _, index, _⟩
  have hq := Common.pos_of_one_le good
  have hU := unit_positive (Γ := Γ) u
  have early := phase_floor paid
  have near : Γ ⊢[PRAAx] distanceBounded (sample q b c (succ i)) (sample q b p (succ i))
      productBudget (unit u) := by
    ipra_cases le_total p c as [forward, backward] with [hq, index, early, late, hU]
    · exact native_clock_transfer q b p c (succ i) u hq index early forward
    · exact distance_symmetric _ _ _ _ hU (native_clock_transfer q b c p (succ i) u hq index late backward)
  have shrink := distance_radius_mono_den hU (unit_monotone paid)
    (character_distance q b p s (succ i) hq index (le_refl _))
  have combined := distance_triangle_same _ _ _ _ _ _ hU near (distance_symmetric _ _ _ _ hU shrink)
  exact distance_congr (character_at q b p s i).eqSymm (raw_character_at q b c a i).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hU combined)

/-- The power observations are identical. The factor nine is a
uniform bound on their norms throughout the half strip. -/
theorem prefix_at_precision (Q o d N s c a r w R B u P : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (paid : Γ ⊢[PRAAx] le u s) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hP : Γ ⊢[PRAAx] le one P) (budget : Γ ⊢[PRAAx] le (demand N P) (unit u)) :
    Γ ⊢[PRAAx] distanceBounded (dirichletPrefix characterBody N d (data Q o s) r w B)
      (dirichletPrefix rawCharacterBody N d (nativeData Q o c a) r w B) one P := by
  have hU := unit_positive (Γ := Γ) u
  refine distance_radius_mono _ _ (N*(num 9*rowError)) _ _ _ hU hP
    (le_congr (.eqRefl _) (one_mul _).eqSymm budget) ?_
  unfold dirichletPrefix
  apply qsum_distance_bounded _ _ _ _ _ _ _ hU
  ipra_enter [_hi] with [hQ, ho, paid, late, half, hU] using [subst_count, subst_unit, subst_data,
    subst_nativeData, subst_rowError, subst_prefixData, subst_phasePrecisionFloor, subst_shifted,
    GaussianEulerLowerPowerCoefficients.subst_source]
  ipra_scope i sh Δ shifting [Q, o, d, s, c, a, r, w, R, B, u]
  have near := coefficient_near Q' o' s' c' a' u' i hQ ho paid late
  have twisted := multiply_distance_bound _ _ _ _ _ hU (character_unit d' (succ i)) near
  have scaled := distance_mul_left_one hU (strip_coefficient_bound i r' w' R' B' half) twisted
  have left := (term_at (Γ := Δ) characterBody i d' (data Q' o' s') r' w' B').eqTrans (qmul_commutative _ _)
  have right := (term_at (Γ := Δ) rawCharacterBody i d' (nativeData Q' o' c' a') r' w' B').eqTrans
    (qmul_commutative _ _)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) scaled

/-- No extra phase or cutoff is imposed on the native Euler prefix. -/
theorem prefix_distance (Q o d s t z Y C w R B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (large : Γ ⊢[PRAAx] le (num 128) t) (bits : Γ ⊢[PRAAx] le (detectorBits t) s)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    let J := uniformSchedule t z Y C
    let x := nativeData Q o J.characterClock J.characterPrecision
    Γ ⊢[PRAAx] distanceBounded (dirichletPrefix characterBody J.columns d (data Q o s) J.rowClock w B)
      (dirichletPrefix rawCharacterBody J.columns d x J.rowClock w B) one (accuracyDenominator t) := by
  intro J x
  let c := J.characterClock
  let a := J.characterPrecision
  let P := accuracyDenominator t
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have late : Γ ⊢[PRAAx] le (phaseClock (succ a)) c :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have fixed := detector_paid t s large bits
  have raw := native_paid t z Y C (le_trans (by ipra_le!) large)
  ipra_cases le_total s a as [first, second] with [hQ, ho, hP, late, fixed, raw, half]
  · exact prefix_at_precision Q o d J.columns s c a J.rowClock w R B s P hQ ho
      (le_refl _) (le_trans (phase_floor first) late) half hP fixed
  · exact prefix_at_precision Q o d J.columns s c a J.rowClock w R B a P hQ ho
      second (le_trans (phase_floor (le_refl _)) late) half hP raw

#print axioms prefix_at_precision
#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedDirichletPhase
