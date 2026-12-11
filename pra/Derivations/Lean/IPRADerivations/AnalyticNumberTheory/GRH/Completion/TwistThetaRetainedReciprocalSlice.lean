import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReciprocalSlice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStripMollifierScore

/-! The retained-character detector pays the compact low-time slice
of the literal Mellin polynomial. Both stored Gaussian observations
and the original selected character phase are used here. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReciprocalSlice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (factorial_positive)
open GeneratedExponentTables (count)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryReciprocalSlice (compact_slice padded_score)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedLogCap)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorRange (refinement)
open TwistThetaRetainedCompactSchedule (stored comparison detectorBits stored_of_comparison)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaRetainedStripMollifierScore (retained_unmarked_scores)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- P is the full twisted conductor. The original unmarked test is
at the twisting prime succ d and the inducing packet of ordinal o. -/
theorem stored_compact_slice (d o q a g W s p₀ p z P Y w R B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 64) (pw (q*W) g))
    (hP : Γ ⊢[PRAAx] le one P) (conductor : Γ ⊢[PRAAx] le P (pw (q*W) g*pw (q*W) g))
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
    let A := quo V (num 16*P)
    let L := monus I A
    (Γ ⊢[PRAAx] le A I) → (Γ ⊢[PRAAx] le (precision N (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] stored q o s d P t z Y C p) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice characterBody A L J.columns d V (thetaParity q o) r
      (data q o s) z (radius Y+one) (storedLogCap t J) r) (centered w B)) (X+one) one) := by
  intro t X C J V r N K I A L after later rows
  let F := refinement P V A L
  let j := thetaParity q o
  let x := data q o s
  have hF : Γ ⊢[PRAAx] le one F := positive_product P _ hP (factorial_positive _)
  have hX := positive_product (q*W) (q*W) (le_trans Common.one_le_two size) (le_trans Common.one_le_two size)
  have scores := retained_unmarked_scores d o q a g W s p₀ p z zero F (num 64) hq ho hW size
    (le_trans (by ipra_le!) large) hF (by ipra_le!) clock₀ clock off
  have paid := padded_score characterBody N d K t F j p x z X hX scores.andE₁
  have clip : Γ ⊢[PRAAx] le (A+L) I := le_congr (eq_add_of_le after) (.eqRefl _) (le_refl I)
  have coefficients (M : PTm n) := (selected_amplitudes q o s M (Common.pos_of_one_le hq) ho).andE₁
  exact (compact_slice characterBody d P t X j x p z Y L w R B hP large conductor (theta_parity_le_one q o)
    hB phase disk) clip later (coefficients J.columns) (coefficients N) rows paid

/-- Given the native comparison interval, no intermediate stored
Poisson hypothesis remains in the compact-slice bound. -/
theorem slice_of_comparison (d o q a g W s p₀ p z P Y w R B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 128) (pw (q*W) g))
    (hP : Γ ⊢[PRAAx] le one P) (conductor : Γ ⊢[PRAAx] le P (pw (q*W) g*pw (q*W) g))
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
    let I := pred (meshFactor t N*J.detectorRefinement)
    let A := quo V (num 16*P)
    (Γ ⊢[PRAAx] le A I) → (Γ ⊢[PRAAx] le (precision N (normClock t (num 64))) p) →
    (Γ ⊢[PRAAx] le (detectorBits t) s) →
    (Γ ⊢[PRAAx] comparison q o s (succ d) P t z Y C p) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice characterBody A (monus I A) J.columns d V
      (thetaParity q o) r (data q o s) z (radius Y+one) (storedLogCap t J) r) (centered w B)) (X+one) one) := by
  intro t X C J V r N I A after later bits interval
  have rows := stored_of_comparison q o s d P t z Y C p (Common.pos_of_one_le hq) ho large hP conductor
    bits later interval
  exact (stored_compact_slice d o q a g W s p₀ p z P Y w R B hq ho hW size (le_trans (by ipra_le!) large)
    hP conductor hB phase disk clock₀ clock off) after later rows

#print axioms stored_compact_slice
#print axioms slice_of_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReciprocalSlice
