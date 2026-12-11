import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReciprocalMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripMollifierScore
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalSliceBound

/-! The original unmarked test pays the reflected compact slice at its
exact refinement. Both theta series and the stored polynomial retain
their original observation programs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReciprocalSlice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (factorial_positive)
open RationalAlgebra (add_associative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalNonnegativePowers (fraction_congr)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive subst_panelCount)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaGammaStripChart (radius)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision fine_power_clock_paid)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards prefix_slice_logs)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryReciprocalMeshBudget (scheduled_mesh_paid)
open TwistThetaOrdinaryStripMollifierScore (ordinary_unmarked_scores)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedLogCap)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorRange (refinement)
open TwistThetaReciprocalOriginalMajorants (poissonRows)
open TwistThetaReciprocalOriginalSliceBound (original_slice_bound_at_phase)
open TwistThetaRefinedGridQuadrature (refinedGrid refinedGridBody)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst refinedGrid [RationalFiniteSum.subst_sum, subst_panelCount, subst_refinementData]

private theorem pays_reflected_padding (F X : PTm n)
    (hX : Γ ⊢[PRAAx] le one X)
    (score : Γ ⊢[PRAAx] rationalLE (add F (fraction two (num 64))) (fraction (monus X one) one)) :
    Γ ⊢[PRAAx] rationalLE (add F (fraction (num 32) (num 64))) (fraction X one) := by
  let U := monus X one
  let H : PTm n := num 64
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos
  have half : Γ ⊢[PRAAx] rationalLE (fraction (num 30) H) (fraction one one) :=
    fraction_order _ _ _ _ hH (le_refl one) (by unfold H; ipra_le!)
  have bound := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ score half
  have left : Γ ⊢[PRAAx] add (add F (fraction two H)) (fraction (num 30) H) ≐ add F (fraction (num 32) H) :=
    (add_associative _ _ _).eqTrans (add_congr (.eqRefl F)
      ((add_fraction_same two (num 30) H hH).eqTrans (fraction_congr (by ipra_ring) (.eqRefl H))))
  have right : Γ ⊢[PRAAx] add (fraction U one) (fraction one one) ≐ fraction X one :=
    (add_fraction_same U one one (le_refl one)).eqTrans
      (fraction_congr ((add_comm U one).eqTrans (eq_add_of_le hX).eqSymm) (.eqRefl one))
  exact rationalLE_congr left right bound

/-- At the exact detector cutoff, absorb the reciprocal padding in the
spare unit of the selected score. -/
theorem padded_score (f : PTm 2) (N d K T R j p x z X : PTm n)
    (hX : Γ ⊢[PRAAx] le one X)
    (score : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid f (N+zero) d K T R j p x z (num 64)) (fraction two (num 64)))
      (fraction (monus X one) one)) :
    Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N d K T R j p x z (num 64)) (fraction (num 32) (num 64)))
      (fraction X one) := by
  have read : Γ ⊢[PRAAx] refinedGrid f (N+zero) d K T R j p x z (num 64) ≐
      refinedGrid f N d K T R j p x z (num 64) := by
    ipra_congr! with [add_zero N] using [subst_refinedGrid]
  exact pays_reflected_padding _ X hX (rationalLE_congr (add_congr read (.eqRefl _)) (.eqRefl _) score)

set_option maxHeartbeats 750000 in
/-- An unmarked ordinary candidate pays the original plain score on the
exact reciprocal refinement, including its entire 32/H padding. -/
theorem reflected_score_paid (d q a g W s p₀ p z P V A L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g)) (hP : Γ ⊢[PRAAx] le one P)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let N := coefficientCutoff t
    let K := meshFactor t N
    let R := refinement P V A L
    let F := refinedGrid plainBody N d K t R one p zero z (num 64)
    Γ ⊢[PRAAx] rationalLE (add F (fraction (num 32) (num 64))) (fraction ((q*W)*(q*W)) one) := by
  intro t N K R F
  have hR : Γ ⊢[PRAAx] le one R := positive_product P _ hP (factorial_positive _)
  have hBase := le_trans Common.one_le_two size
  have hX := positive_product (q*W) (q*W) hBase hBase
  have score := (ordinary_unmarked_scores d q a g W s p₀ p z zero R (num 64)
    hq hW size large hR (by ipra_le!) clock₀ clock off).andE₁
  exact padded_score plainBody N d K t R one p zero z _ hX score

set_option maxHeartbeats 950000 in
/-- The compact slice estimate is uniform in the amplitude row, its
parity, and the conductor used for reflection. -/
theorem compact_slice (f : PTm 2) (d P t X j x p z Y L w R B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (large : Γ ⊢[PRAAx] le (num 64) t)
    (conductor : Γ ⊢[PRAAx] le P (t*t)) (hj : Γ ⊢[PRAAx] le j one)
    (hB : Γ ⊢[PRAAx] le one B) (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) (radius Y+one) one) :
    let C := X+num 3
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let r := J.rowClock
    let N := coefficientCutoff t
    let K := meshFactor t N
    let I := pred (K*J.detectorRefinement)
    let A := quo V (num 16*P)
    (Γ ⊢[PRAAx] le (A+L) I) →
    (Γ ⊢[PRAAx] le (precision N (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] unitAmplitudes f J.columns x) → (Γ ⊢[PRAAx] unitAmplitudes f N x) →
    (Γ ⊢[PRAAx] poissonRows f f P V A L J.columns N d j r p x x z t (num 64)) →
    (Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N d K t (refinement P V A L) j p x z (num 64))
      (fraction (num 32) (num 64))) (fraction X one)) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice f A L J.columns d V j r x z
      (radius Y+one) (storedLogCap t J) r) (centered w B)) (X+one) one) := by
  intro C J V r N K I A clip later first second poisson paid
  let H : PTm n := num 64
  let Hpow := two*H+unit r
  let E := storedLogCap t J
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [ht] using [N, coefficientCutoff]
  have hK := mesh_factor_positive t N ht
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos
  ipra_rcases (head_chart_guards P t z Y C hP ht conductor) as ⟨hV, columns, _thetaClock, fit, _, hA, seam, funded⟩
  have below : Γ ⊢[PRAAx] le ((A+L)*t) V := le_trans (mul_le_mul_right t clip) fit
  have ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)) := le_congr seam (.eqRefl _) (le_refl _)
  have meshPaid := scheduled_mesh_paid P t z Y C H ht (le_refl H) conductor
  have logs : Γ ⊢[PRAAx] TwistThetaReciprocalOriginalPolynomial.sliceLogs A L V E :=
    prefix_slice_logs A L I V E clip (le_add_right _ _)
  have powers : Γ ⊢[PRAAx] le (two*H) Hpow := le_add_right _ _
  have hHpow : Γ ⊢[PRAAx] le one Hpow := le_trans (unit_positive r) (le_add_left _ _)
  have late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow) := by
    apply le_of_pw_two_le
    have radius : Γ ⊢[PRAAx] le one (thetaRadius V) := by ipra_pos with [hV] using [thetaRadius]
    have rest : Γ ⊢[PRAAx] le one (two*(thetaRadius V*thetaRadius V)*Hpow) := by ipra_pos with [radius, hHpow]
    exact le_trans (le_add_left (unit r) (two*H)) (le_trans
      (le_congr (one_mul Hpow) (mul_assoc _ _ _) (mul_le_mul_right Hpow rest)) (fine_power_clock_paid V Hpow))
  have Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r) :=
    le_trans (mul_le_mul_left (num 5*thetaRadius V) large) funded
  have bound := original_slice_bound_at_phase f f P V A L J.columns N K t H Hpow d j r p
    x x z w R B X one (radius Y+one) E r hP hV hA columns hN hK ht hH hB (le_refl one)
    powers (.orI₂ phase) below conductor ceiling hj first second meshPaid later poisson paid disk logs late Taylor
  exact bounded_radius_mono _ _ _ _ _ (le_congr (.eqRefl _) (Common.mul_one_right H).eqSymm hH) (le_refl one)
    (by unfold H; ipra_le!) bound

set_option maxHeartbeats 950000 in
/-- At the stored ordinary chart, a compact reflected Poisson comparison
pays the literal compact polynomial slice at the original unmarked test. -/
theorem stored_compact_slice (d q a g W s p₀ p z Y L w R B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 64) (pw (q*W) g))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) g*pw (q*W) g))
    (hB : Γ ⊢[PRAAx] le one B) (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) (radius Y+one) one)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q g W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let X := (q*W)*(q*W)
    let C := X+num 3
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let r := J.rowClock
    let N := coefficientCutoff t
    let K := meshFactor t N
    let I := pred (K*J.detectorRefinement)
    let A := quo V (num 16*succ d)
    (Γ ⊢[PRAAx] le (A+L) I) →
    (Γ ⊢[PRAAx] le (precision N (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody (succ d) V A L J.columns N d one r p zero zero z t (num 64)) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice plainBody A L J.columns d V one r zero z
      (radius Y+one) (storedLogCap t J) r) (centered w B)) (X+one) one) := by
  intro t X C J V r N K I A clip later poisson
  let P := succ d
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  have paid := reflected_score_paid d q a g W s p₀ p z P V A L hq hW size (le_trans (by ipra_le!) large)
    hP clock₀ clock off
  exact (compact_slice plainBody d P t X one zero p z Y L w R B hP large conductor (le_refl _) hB phase disk)
    clip later (plain_unit_amplitudes _ _) (plain_unit_amplitudes _ _) poisson paid

#print axioms padded_score
#print axioms compact_slice
#print axioms reflected_score_paid
#print axioms stored_compact_slice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReciprocalSlice
