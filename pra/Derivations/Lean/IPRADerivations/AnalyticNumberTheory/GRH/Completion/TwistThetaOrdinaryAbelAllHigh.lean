import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMellinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripNormalizationSchedule

/-! If the full stored plain prefix is inside the reciprocal high-time
range, the direct Abel estimate pays the ordinary left boundary input. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelAllHigh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open RectangularGridIndex (column last row)
open TwistChoiceCount (widthExponent width slack meanConst)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryAbelBudget (head_cost_paid)
open TwistThetaOrdinaryAbelHead (headBudget)
open TwistThetaOrdinaryAbelSchedule (stored_head_on_chart)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator)
open TwistThetaStripMollifierVertex (indexed_vertex phaseNumerator phaseDenominator)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both exponential size guards follow at every width above the
literal detector schedule. -/
theorem width_head_guards (q g W h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (width q g h) W) :
    Γ ⊢[PRAAx] le (pw two (num 50)) (q*W) ⋏ le (pw two g) (q*W) := by
  have wide : Γ ⊢[PRAAx] le (width q g h) (q*W) := le_trans scheduled
    (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W hq))
  have exp50 : Γ ⊢[PRAAx] le (num 50) (widthExponent q g h) := le_add_left _ _
  have mean : Γ ⊢[PRAAx] le one (meanConst g) := by ipra_pos with [hg] using [meanConst]
  have factor : Γ ⊢[PRAAx] le one (num 12*meanConst g*(q*q)) := by ipra_pos with [hq, mean]
  have margin : Γ ⊢[PRAAx] le g (slack q g) :=
    le_congr (one_mul g) (.eqRefl _) (mul_le_mul_right g factor)
  have exponent : Γ ⊢[PRAAx] le g (widthExponent q g h) :=
    le_trans margin (by ipra_le! using [widthExponent])
  exact .andI (le_trans (pw_le_pw_exp Common.one_le_two exp50) wide)
    (le_trans (pw_le_pw_exp Common.one_le_two exponent) wide)

set_option maxHeartbeats 750000 in
/-- The actual stored initial sum satisfies the entire left plain cap
whenever all its cells precede the exact Abel seam. -/
theorem all_high_prefix (d q g W z h b i : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (width q g h) W)
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (TwistThetaStripGrid.width b) (height (stripHeight (q*W) g h) b))) :
    let S := q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    let J := uniformSchedule t z Y C
    let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
    (Γ ⊢[PRAAx] le (num 16*(succ d*I)) J.timeDenominator) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedPlainPrefix d t z Y C) (gridPoint Y b i)) (two*C) one) := by
  intro S t Y C J I high
  let D := denominator b
  let A := column (TwistThetaStripGrid.width b) i
  let v := imaginaryNumerator Y b (row (TwistThetaStripGrid.width b) i)
  let B := phaseDenominator D
  let w := shifted (phaseNumerator A D v) B
  let P := succ d
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  ipra_rcases (width_head_guards q g W h hq hg scheduled) as ⟨large, base⟩
  have hS : Γ ⊢[PRAAx] le one S := le_trans (pw_one_le Common.one_le_two g) base
  have ht := pw_one_le hS g
  have samePower : Γ ⊢[PRAAx] pw S (two*g) ≐ t*t := by ipra_pow_eq using [t]
  have hConductor : Γ ⊢[PRAAx] le P (t*t) := le_congr (.eqRefl _) samePower conductor
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [denominator_positive b hb] using [B, D, phaseDenominator]
  ipra_rcases (indexed_vertex Y b i hb hi) as ⟨⟨_, phase, _, disk⟩, readPoint⟩
  have diskM := bounded_radius_mono_one (le_add_right (radius Y) one) disk
  have hCut : Γ ⊢[PRAAx] le one (num 16*P) := by ipra_pos with [hP]
  have inside : Γ ⊢[PRAAx] le I (quo J.timeDenominator (num 16*P)) :=
    Division.le_quo_of_mul_le (Common.pos_of_one_le hCut)
      (le_congr (by unfold P; ipra_ring) (.eqRefl _) high)
  have cap := (stored_head_on_chart d t z Y C I w (radius Y) B hp odd ht hConductor hB phase diskM)
    (le_refl I) inside
  have payment : Γ ⊢[PRAAx] le (one+headBudget P) (two*C) := by
    have cost := head_cost_paid S g P hP large base conductor
    have small : Γ ⊢[PRAAx] le (one+headBudget P) (num 64*(num 320*(TwistCharacterPowerBound.dyadicExponent P+two)+one)) := by
      unfold headBudget
      ipra_le!
    have room : Γ ⊢[PRAAx] le (S*S) (two*C) :=
      le_trans (le_add_right (S*S) (num 3))
        (le_congr (one_mul C) (.eqRefl _) (mul_le_mul_right C Common.one_le_two))
    exact le_trans (le_trans small cost) room
  exact bound_congr (evaluate_congr (.eqRefl (storedPlainPrefix d t z Y C)) readPoint)
    (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one payment cap)

#print axioms width_head_guards
#print axioms all_high_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelAllHigh
