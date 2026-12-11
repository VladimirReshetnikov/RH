import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationAtNode
import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra

/-! A pointwise upper bound for the finite original reciprocal-time
integrand in terms of the detector's literal sampled lower norm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelIntegrand

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianLogGammaEulerResidualIntervalMajorant (fraction_add)
open GaussianNamedSmallPerturbationTransport (budgetDenominator denominator_positive)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents nonnegative_of_representation)
open GaussianRationalMetric (qnormSq qnormSq_represents distanceBounded)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_commutative add_congr multiply_congr multiply_monotone₂
  multiply_monotone_right multiply_add)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone negative)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalNonnegativePowers (fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalSquareRootBounds (square fraction_square)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaMarkedEnvelope (row_bracket upperAt)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelVariation (smallPanel rowNumerator original_theta_panel_variation)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaWeightedNormVariation (weightedNorm reciprocal_weighted_cap weighted_norm_upper
  scalar_le_of_square_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reciprocal_time_order (z U W V : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm z V (U+W)) (weightedNorm z V U) := by
  have hAbove := le_trans hU (le_add_right U W)
  have hE := raw_den_positive (Γ := Γ) z
  have hEE : Γ ⊢[PRAAx] le one (rawDen z*rawDen z) := by ipra_pos with [hE]
  have nonnegative := nonnegative_of_representation (qnormSq z) _ _ hEE
    (qnormSq_represents z _ _ hE (raw_represents z))
  exact multiply_monotone_right _ _ _ nonnegative
    (fraction_order V (U+W) V U hAbove hU
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left V (le_add_right U W))))

/-- If a Gaussian value lies within `C/D` of the exact left-node finite
theta sum, a rational lower witness of its reciprocal-time norm is
bounded by the detector's literal left sample divided by the left
node, plus the additive modulus `T*(C/D+1/H)`. -/
theorem detector_integrand_upper (f : PTm 2) (N i U W V T j q x z H value C D r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hD : Γ ⊢[PRAAx] le one D) (floor : Γ ⊢[PRAAx] le V (T*U))
    (canonicalValue : Γ ⊢[PRAAx] canonical value)
    (near : Γ ⊢[PRAAx] distanceBounded value (thetaSum f N (succ i) U V j q x z) C D)
    (witness : Γ ⊢[PRAAx] rationalLE (square r) (weightedNorm value V (U+W))) :
    Γ ⊢[PRAAx] rationalLE r (add (multiply (lowerSample f N i U V j q x z H) (fraction V U))
      (multiply (fraction T one) (add (fraction C D) (fraction one H)))) := by
  let f₀ := originalBody f
  let data := originalData U V j q x z
  let old := thetaSum f N (succ i) U V j q x z
  let l := lowerSample f N i U V j q x z H
  let u := upperAt f₀ N U V i data H
  let B := V*(rawDen old*rawDen old)
  let S := succ (RationalSquareRootBounds.root (U*normSq (rawGaussian old)) B H)
  let E := B*H
  let time := fraction V U
  let scale := fraction T one
  let δ := fraction one H
  let e := fraction (T*C) D
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV floor)) (.eqRefl (T*U)))
  have hOld := raw_den_positive (Γ := Γ) old
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hV, hH, hOld] using [E, B]
  have hEU : Γ ⊢[PRAAx] le one (E*U) := by ipra_pos with [hE, hU]
  have hEUD : Γ ⊢[PRAAx] le one ((E*U)*D) := by ipra_pos with [hEU, hD]
  have read : Γ ⊢[PRAAx] u ≐ fraction S E := .eqRefl _
  have br := row_bracket f₀ N U V i data H hV hH
  have upperSquare : Γ ⊢[PRAAx] rationalLE (weightedNorm old U V) (square u) := by
    ipra_cases (RationalArgmin.total (weightedNorm old U V) (square u)) as [inside, above] with [br]
    · exact inside
    · exact .botE _ (br.andE₂.andE₂.andE₁.impE above)
  have upperFraction := rationalLE_congr (.eqRefl _)
    ((multiply_congr read read).eqTrans (fraction_square S E hE)) upperSquare
  have cap := reciprocal_weighted_cap old U V S E hU hV hE upperFraction
  have ceiling : Γ ⊢[PRAAx] le V (T*T*U) :=
    le_trans floor (by ipra_le! with [hT])
  have high := weighted_norm_upper value old V U T C D (S*V) (E*U) hV hU hD hEU
    ceiling canonicalValue near cap
  have rooted := scalar_le_of_square_bound r (S*V*D+T*C*(E*U)) ((E*U)*D) hEUD
    (transitive (transitive witness (reciprocal_time_order value U W V hU)) high)
  have productRead := (multiply_congr read (.eqRefl time)).eqTrans (fraction_multiply S E V U hE hU)
  have totalRead := (add_congr productRead (.eqRefl e)).eqTrans (fraction_add (S*V) (E*U) (T*C) D hEU hD)
  have before := rationalLE_congr (.eqRefl _) totalRead.eqSymm rooted
  have pay := add_monotone l l _ _ (reflexive l) br.andE₂.andE₂.andE₂
  have cancel := (add_associative l u (negative l)).eqSymm.eqTrans
    ((add_congr (add_commutative l u) (.eqRefl _)).eqTrans
      (add_negative_cancel u l (normalize_well_formed _ _ hE)))
  have sampleBound := rationalLE_congr cancel (.eqRefl _) pay
  have timeNonnegative := nonnegative_of_representation time V U hU (fraction_represents V U hU)
  have δNonnegative := nonnegative_of_representation δ one H hH (fraction_represents one H hH)
  have timeBound : Γ ⊢[PRAAx] rationalLE time scale := fraction_order V U T one hU (le_refl one)
    (le_congr (one_mul V).eqSymm (.eqRefl _) floor)
  have sampleTimes := multiply_monotone_right _ _ time timeNonnegative sampleBound
  have scaledWidth := multiply_monotone₂ time δ scale δ δNonnegative
    (nonnegative_of_representation scale T one (le_refl one) (fraction_represents T one (le_refl one)))
    timeBound (reflexive δ)
  have split := (RationalAlgebra.multiply_commutative (Γ := Γ) (add l δ) time).eqTrans
    ((multiply_add time l δ).eqTrans (add_congr (RationalAlgebra.multiply_commutative time l) (.eqRefl _)))
  have middle := add_monotone _ _ e e (rationalLE_congr (.eqRefl _) split sampleTimes) (reflexive e)
  have errorRead : Γ ⊢[PRAAx] multiply scale (fraction C D) ≐ e := by
    exact (fraction_multiply T one C D (le_refl one) hD).eqTrans
      (by ipra_congr (fraction (var 0) (var 1) : PTm 2) with [.eqRefl _, one_mul D])
  have regroup := (add_associative (Γ := Γ) (multiply l time) (multiply time δ) e).eqTrans
    (add_congr (.eqRefl _) (add_commutative (multiply time δ) e))
  have combined := add_monotone _ _ _ _ (reflexive (multiply l time))
    (add_monotone e _ _ _ (rationalLE_congr (.eqRefl _) errorRead.eqSymm (reflexive e)) scaledWidth)
  exact transitive (transitive before (rationalLE_congr (.eqRefl _) regroup middle))
    (rationalLE_congr (.eqRefl _) (add_congr (.eqRefl _) (multiply_add scale (fraction C D) δ).eqSymm) combined)

/-- The concrete finite prime theta integrand on a small rational panel,
with independent Gaussian clocks and the exact left detector sample. -/
theorem original_panel_integrand_upper (f : PTm 2) (N i U W V T j p q x z H r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (floor : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (high : Γ ⊢[PRAAx] le (U+W) (num 16*V)) (mesh : Γ ⊢[PRAAx] smallPanel N W V z)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (witness : Γ ⊢[PRAAx] rationalLE (square r)
      (weightedNorm (thetaSum f N (succ i) (U+W) V j p x z) V (U+W))) :
    Γ ⊢[PRAAx] rationalLE r (add (multiply (lowerSample f N i U V j q x z H) (fraction V U))
      (multiply (fraction T one)
        (add (fraction (N*rowNumerator N W V z p q) (budgetDenominator p q (V*V))) (fraction one H)))) := by
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  exact detector_integrand_upper f N i U W V T j q x z H _ _ _ r hV hT hH
    (denominator_positive p q _ hVV) floor (sum_canonical _ _ _)
    (original_theta_panel_variation f N (succ i) U W V j p q x z hN hV hj high mesh coef) witness

#print axioms original_panel_integrand_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelIntegrand
