import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedLeftPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredRight

/-! Both literal retained Mellin polynomials are uniformly bounded on
the whole stored strip. The original detector supplies the two suffix
caps, and only the first polynomial has an additional Abel prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredMellinBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open RectangularGridIndex (last)
open RetainedPrimitivePacket (conductor)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCommonMellinPolynomialSlices (origin_polynomial_split)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryStoredMollifierCap (indexed_suffix_cap_of_score)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime storedLogCap)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedLeftPrefix (time_floor prefix_bound)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaRetainedStoredRight (storedPolynomials indexed_mollifier_cap)
open TwistThetaRetainedStripMollifierScore (retained_unmarked_scores)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (height width)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 950000 in
theorem stored_mellin_bounds (d Q o a g W s p₀ z h b i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (small : Γ ⊢[PRAAx] le (conductor Q o*succ d) (pw (Q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (Q*W) g h) b)))
    (bits : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero) :
    let S := Q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    let P := storedPolynomials d Q o s t z Y C
    let point := gridPoint Y b i
    Γ ⊢[PRAAx] bounded (evaluate P.1 point) (two*C+C) one ⋏ bounded (evaluate P.2 point) C one := by
  intro S t Y C P point
  have large : Γ ⊢[PRAAx] le (num 48) t := le_trans (by ipra_le!) (time_floor Q g W h hQ hg scheduled)
  ipra_split
  · let J := uniformSchedule t z Y C
    let E := lowerTime t Y
    let T := upperTime t Y
    let j := thetaParity Q o
    let x := data Q o s
    let R := J.detectorRefinement
    let r := J.rowClock
    let V := J.timeDenominator
    let I := pred (meshFactor t (coefficientCutoff t)*R)
    let H := J.upperTime*V
    have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
    have hT : Γ ⊢[PRAAx] le two T := by ipra_le! using [T, upperTime]
    have wide : Γ ⊢[PRAAx] le (radius Y) (T+one) := by ipra_le! using [T, upperTime]
    have amp := (selected_amplitudes Q o s J.columns (Common.pos_of_one_le hQ) ho).andE₁
    have tail := (indexed_suffix_cap_of_score characterBody d Q g W z Y b i E T J.frozenPiClock j x
      hQ hW large hE hT wide hb hi (theta_parity_le_one Q o)) amp
      (fun live late => (retained_unmarked_scores d o Q a g W s p₀ r z
        (TwistThetaCommonChartSchedule.appendedColumns J.accuracyDenominator) R
        (num 4+unit r) hQ ho hW size large live (le_add_right _ _) clock₀ late off).andE₁)
    have head := prefix_bound d Q o a g W s p₀ z h b i hQ ho hW size hg scheduled
      hd odd class7 cop small hb hi bits clock₀ off
    have split := origin_polynomial_split (Γ := Γ) characterBody I H J.columns d V j r x z
      (radius Y+one) (storedLogCap t J) r point
    exact bound_congr split.eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one head tail)
  · exact indexed_mollifier_cap d Q o a g W s p₀ z Y b i hQ ho hW size large hb hi clock₀ off

#print axioms stored_mellin_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredMellinBounds
