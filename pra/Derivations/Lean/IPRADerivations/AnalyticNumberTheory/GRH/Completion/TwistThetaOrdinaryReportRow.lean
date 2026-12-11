import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLeftPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRationalMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer

/-! The compact reciprocal comparison pays an original modulus-one
detector row at a report vertex inside the ordinary strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditTransfer (passRow)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryLeftPrefix (cofinalCompactRows storedCompactRows stored_of_cofinal stored_of_extended
  target_of_stored_rows)
open TwistThetaOrdinaryLiteralTargetMargin (literal_table_at_target_of_inputs)
open TwistThetaOrdinaryRationalMollifierCap (stored_mollifier_at_target)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator ordinateNumerator evaluator_at_vertex)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (dampingDenominator stripHeight)
open TwistThetaTableMargin (tableErrorDen)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem height_fits_strip (X k H : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le H (stripHeight X k H) := by
  have taller : Γ ⊢[PRAAx] le H (dampingDenominator H) :=
    le_trans (le_succ_self H)
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ H) (Common.one_le_succ H)))
  have time := pw_one_le (pw_one_le hX k) (num 5)
  have scale := positive_product (num 65536) _ (by ipra_pos) time
  have fit := mul_le_mul_right (dampingDenominator H) scale
  exact le_trans taller (le_congr (one_mul _) (by unfold stripHeight; ipra_ring) fit)

/-- The target from the original report grid pays the literal finite row
using the unmarked detector at modulus q and the table at modulus one. -/
private theorem passing_row_of_stored
    (d o q a k W s p₀ p z H clock Y₀ J ks S i j : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k H) W)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*W))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k W s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) k) clock) (hY : Γ ⊢[PRAAx] le (stripHeight (q*W) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock
      (binaryLength (tableErrorDen one (q*W) (factorHeight H)))) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (towardRight : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let X := q*W
    let Y := stripHeight X k H
    let t := pw X k
    let C := X*X+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] storedCompactRows d t z Y C p) →
    (Γ ⊢[PRAAx] passRow one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one X (factorHeight H)) o) := by
  intro X Y t C later compact
  let A := offsetNumerator S i
  let D := targetDenominator S
  let B := ordinateNumerator S H j
  have hX₂ : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hX
  have hX₁ := le_trans Common.one_le_two hX₂
  have hk₁ : Γ ⊢[PRAAx] le one k := le_trans (by ipra_le!) hk
  have Xt : Γ ⊢[PRAAx] le X t := le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX₁ hk₁)
  have large : Γ ⊢[PRAAx] le (num 48) t := le_trans (le_trans (by ipra_le!) hX) Xt
  have wide := height_fits_strip X k H hX₁
  ipra_rcases evaluator_at_vertex d J S H i j prime odd hS left right hj hH as ⟨point,hD,hA,hB,evaluator⟩
  have mollifier := stored_mollifier_at_target d q a k W s p₀ z Y A D B hq hW hX₂ large clock₀ off hD hA
    (le_trans hB (mul_le_mul_right D wide))
  have residual := (target_of_stored_rows d q a k W s p₀ p z H clock Y₀ A D B prime odd hq hW hX₂
    hk₁ large scheduled conductor clock₀ clockP off hD hp hY hA towardRight hB) later compact
  have row := (literal_table_at_target_of_inputs d o J ks X k z Y H A D B prime odd ho hX hk heightRoom conductor
    cap wide threshold hD hA hB stage evaluator) mollifier residual
  exact lower_congr (evaluate_congr (.eqRefl _) point) (.eqRefl _) (.eqRefl _) row

/-- The target from the original report grid pays the literal finite row
using the unmarked detector at modulus q and the table at modulus one. -/
theorem passing_row_at_vertex
    (d o q a k W s p₀ p z H clock Y₀ J ks S i j extraLow extraHigh : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k H) W)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*W))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k W s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) k) clock) (hY : Γ ⊢[PRAAx] le (stripHeight (q*W) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock
      (binaryLength (tableErrorDen one (q*W) (factorHeight H)))) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (towardRight : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let X := q*W
    let Y := stripHeight X k H
    let t := pw X k
    let C := X*X+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] TwistThetaOrdinaryLeftPrefix.extendedCompactRows d t z Y C p extraLow extraHigh) →
    (Γ ⊢[PRAAx] passRow one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one X (factorHeight H)) o) := by
  intro X Y t C later comparison
  have hk₁ : Γ ⊢[PRAAx] le one k := le_trans (by ipra_le!) hk
  have hX₁ : Γ ⊢[PRAAx] le one X := le_trans (by ipra_le!) hX
  have time : Γ ⊢[PRAAx] le X t := le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX₁ hk₁)
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  have scale : Γ ⊢[PRAAx] le (num 64) t := le_trans (le_trans (by ipra_le!) hX) time
  have restored := stored_of_extended d t z Y C p extraLow extraHigh scale paid comparison
  exact (passing_row_of_stored d o q a k W s p₀ p z H clock Y₀ J ks S i j
    prime odd ho hq hW hX hk scheduled heightRoom conductor cap threshold clock₀ clockP off hp hY stage
    hS left right towardRight hj hH) later restored

/-- The native report row accepts independently later low and reflected
observations at the two extended coefficient cutoffs. -/
theorem passing_cofinal_row_at_vertex
    (d o q a k W s p₀ pLow p z H clock Y₀ J ks S i j extraLow extraHigh : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k H) W)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*W))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clockP : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k W s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) k) clock) (hY : Γ ⊢[PRAAx] le (stripHeight (q*W) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock
      (binaryLength (tableErrorDen one (q*W) (factorHeight H)))) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (towardRight : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let X := q*W
    let Y := stripHeight X k H
    let t := pw X k
    let C := X*X+num 3
    (Γ ⊢[PRAAx] le (precision (coefficientCutoff t) (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] cofinalCompactRows d t z Y C pLow p extraLow extraHigh) →
    (Γ ⊢[PRAAx] passRow one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one X (factorHeight H)) o) := by
  intro X Y t C later comparison
  have hk₁ : Γ ⊢[PRAAx] le one k := le_trans (by ipra_le!) hk
  have hX₁ : Γ ⊢[PRAAx] le one X := le_trans (by ipra_le!) hX
  have time : Γ ⊢[PRAAx] le X t := le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX₁ hk₁)
  have paid : Γ ⊢[PRAAx] le (succ d) (t*t) :=
    le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) conductor
  have scale : Γ ⊢[PRAAx] le (num 128) t := le_trans (le_trans (by ipra_le!) hX) time
  have restored := stored_of_cofinal d t z Y C pLow p extraLow extraHigh scale paid comparison
  exact (passing_row_of_stored d o q a k W s p₀ p z H clock Y₀ J ks S i j
    prime odd ho hq hW hX hk scheduled heightRoom conductor cap threshold clock₀ clockP off hp hY stage
    hS left right towardRight hj hH) later restored

#print axioms height_fits_strip
#print axioms passing_row_at_vertex
#print axioms passing_cofinal_row_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportRow
