import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostSchedule

/-! The original ordinary unmarked test controls the stored Möbius
polynomial at every vertex of the centered strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredMollifierCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open RectangularGridIndex (last)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCommonChartMesh (common_denominator detector_refinement_positive)
open TwistThetaCommonMellinChart (common_log_paid)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice subst_originPolynomialSlice)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaStripChart (radius)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes mobiusBody mobius_unit_amplitudes)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap)
open TwistThetaOrdinaryRightMeshSchedule (scheduleOnWindow)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaOrdinaryStripMollifierScore (ordinary_unmarked_scores)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaStripGrid (width height origin denominator)
open TwistThetaStripMollifierSchedule (scheduled_polynomial_bound)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem measure_power_clock (t r : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le r (powerPrecision t (num 4+unit r)) := by
  let H := num 4+unit r
  let A := two*(thetaRadius t*thetaRadius t)
  have hH : Γ ⊢[PRAAx] le one H := le_trans (unit_positive r) (le_add_left _ _)
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [ht] using [A, thetaRadius]
  have h₁ : Γ ⊢[PRAAx] le H (H*H) :=
    le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hH)
  have h₂ : Γ ⊢[PRAAx] le (H*H) (A*(H*H)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hA)
  exact MellinCostSchedule.le_binary_length r (A*(H*H)) (le_trans (le_add_left _ _) (le_trans h₁ h₂))

/-- Both original detector scores bound their stored suffixes at every
indexed strip vertex on the exact common time mesh. -/
theorem indexed_suffix_cap_of_score (f : PTm 2) (d q g W z Y b i E T k j x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le two T) (wide : Γ ⊢[PRAAx] le (radius Y) (T+one))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (hj : Γ ⊢[PRAAx] le j one) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let J := scheduleOnWindow t z Y E T k (polynomialRowFloor t z Y E T k C) zero
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let M := radius Y+one
    let L := sharedLogCap S H V K t R
    let point := GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    let H₀ := num 4+unit r
    let N := coefficientCutoff t
    let E₀ := TwistThetaCommonChartSchedule.appendedColumns J.accuracyDenominator
    let P := originPolynomialSlice f S H J.columns d V j r x z M L r
    (Γ ⊢[PRAAx] unitAmplitudes f J.columns x) →
    ((Γ ⊢[PRAAx] le one R) → (Γ ⊢[PRAAx] le (widthPrecision q g W) r) →
      (Γ ⊢[PRAAx] rationalLE (add (refinedGrid f (N+E₀) d K t R j r x z H₀) (fraction two H₀))
        (fraction (monus ((q*W)*(q*W)) one) one))) →
    (Γ ⊢[PRAAx] bounded (evaluate P point) C one) := by
  intro t C J K R V S H r M L point H₀ N E₀ P amp supply
  let U := T+one
  let X := (t*K)*R
  let D := denominator b
  let W₀ := radius Y
  let w := TwistThetaStripMollifierVertex.phaseNumerator (RectangularGridIndex.column (width b) i) D
    (TwistThetaStripGrid.imaginaryNumerator Y b (RectangularGridIndex.row (width b) i))
  let B := TwistThetaStripMollifierVertex.phaseDenominator D
  let A := (q*W)*(q*W)
  have ht : Γ ⊢[PRAAx] le two t := le_trans (by ipra_le!) large
  have ht₁ := le_trans Common.one_le_two ht
  have hK := mesh_factor_positive t N ht₁
  have hPanels : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hR := detector_refinement_positive J.columns E J.meshDemand J.eulerPanels hE hPanels
  have hKR := positive_product K R hK hR
  have hX : Γ ⊢[PRAAx] le two X :=
    le_trans (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hKR))
      (le_congr (.eqRefl _) (by unfold X; ipra_ring) (mul_le_mul_right (K*R) ht))
  have read : Γ ⊢[PRAAx] V ≐ X :=
    common_denominator J.columns E t K J.meshDemand J.eulerPanels
  have hV : Γ ⊢[PRAAx] le one V := le_trans Common.one_le_two (le_congr (.eqRefl _) read.eqSymm hX)
  have late : Γ ⊢[PRAAx] le (polynomialRowFloor t z Y E T k C) r := le_add_left _ _
  ipra_rcases polynomial_row_payments t z Y E T k C r late as ⟨panelClock, _, allowance, _⟩
  have start : Γ ⊢[PRAAx] le S V := by
    have short := le_congr (.eqRefl S)
      (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
    exact le_trans short (le_congr (one_mul (K*R)) ((mul_assoc t K R).eqSymm.eqTrans read.eqSymm)
      (mul_le_mul_right (K*R) ht₁))
  have room : Γ ⊢[PRAAx] le (S+H) (U*X) :=
    le_congr (.eqRefl _) ((by unfold H U; ipra_ring : Γ ⊢[PRAAx] V+H ≐ U*V).eqTrans
      (congrMul (.eqRefl U) read)) (add_le_add₂ start (le_refl H))
  have more : Γ ⊢[PRAAx] lt X H := by
    have first := mul_le_mul_right V hT
    have enough : Γ ⊢[PRAAx] le (succ V) H :=
      le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (le_refl V) hV)) first
    exact le_congr (congrSucc read) (.eqRefl H) enough
  have logs := common_log_paid (Γ := Γ) (S+H) V K t R
  have logRead : Γ ⊢[PRAAx] TwistThetaRightMellinPolynomial.logCap (S+H) V ≐
      TwistThetaRightMellinPolynomial.logCap (S+H) X := by
    ipra_congr (TwistThetaRightMellinPolynomial.logCap (var 0) (var 1) : PTm 2)
      with [.eqRefl (S+H), read] using [TwistThetaRightMellinPolynomial.subst_logCap]
  have lowLogs := le_trans logs.andE₂ (le_add_left _ (TwistThetaRightMellinPolynomial.logCap S V))
  have highLogs := le_congr logRead (.eqRefl L) (le_trans logs.andE₁ (le_add_left _ _))
  have guards := TwistThetaStripMollifierVertex.indexed_vertex Y b i hb hi
  ipra_rcases guards as ⟨⟨upper, lower, realUpper, disk⟩, pointRead⟩
  have lowSource : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) U B two :=
    .andI lower.andE₁
      (.andI (.andI lower.andE₂.andE₁.andE₁
        (le_trans lower.andE₂.andE₁.andE₂ (sq_le_sq (mul_le_mul_right B wide)))) lower.andE₂.andE₂)
  have diskM : Γ ⊢[PRAAx] bounded (GaussianEulerIntegrandName.coefficient (shifted w B) B) M one :=
    bounded_radius_mono_one (le_add_right W₀ one) disk
  have hColumns : Γ ⊢[PRAAx] le one J.columns := by
    change Γ ⊢[PRAAx] le one (N+E₀)
    ipra_pos with [ht₁] using [N, coefficientCutoff]
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hq, hW] using [A]
  have radiusRead : Γ ⊢[PRAAx] monus A one+num 4 ≐ C :=
    (by ipra_ring : Γ ⊢[PRAAx] monus A one+num 4 ≐ (one+monus A one)+num 3).eqTrans
      (congrAdd (eq_add_of_le hA).eqSymm (.eqRefl (num 3)))
  have norm := scheduled_polynomial_bound f H J.columns d K t R j r x z H₀ w W₀ U B M L r r
    (monus A one) hColumns hK ht₁ hR hj (le_trans (unit_positive r) (le_add_left _ _))
    amp upper lowSource realUpper diskM (measure_power_clock t r ht₁) (le_refl r) (supply hR panelClock)
    hX more lowLogs highLogs room allowance
  have polynomial : Γ ⊢[PRAAx] originPolynomialSlice f S H J.columns d X j r x z M L r ≐ P := by
    change Γ ⊢[PRAAx] originPolynomialSlice f S H J.columns d X j r x z M L r ≐
      originPolynomialSlice f S H J.columns d V j r x z M L r
    ipra_congr (originPolynomialSlice f (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
      with [.eqRefl S,.eqRefl H,.eqRefl J.columns,.eqRefl d,read.eqSymm,.eqRefl j,
        .eqRefl r,.eqRefl x,.eqRefl z,.eqRefl M,.eqRefl L,.eqRefl r] using [subst_originPolynomialSlice]
  exact bound_congr (evaluate_congr polynomial pointRead) radiusRead (.eqRefl _) norm
/-- The actual ordinary detector supplies both score inputs. -/
theorem indexed_suffix_caps (d q a g W s p₀ z Y b i E T k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le two T) (wide : Γ ⊢[PRAAx] le (radius Y) (T+one))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let J := scheduleOnWindow t z Y E T k (polynomialRowFloor t z Y E T k C) zero
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let M := radius Y+one
    let L := sharedLogCap S H V K t R
    let point := GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    let P (f : PTm 2) := originPolynomialSlice f S H J.columns d V one r zero z M L r
    Γ ⊢[PRAAx] bounded (evaluate (P plainBody) point) C one ⋏ bounded (evaluate (P mobiusBody) point) C one := by
  intro t C J K R V S H r M L point P
  let E₀ := TwistThetaCommonChartSchedule.appendedColumns J.accuracyDenominator
  have scores (live : Γ ⊢[PRAAx] le one R) (late : Γ ⊢[PRAAx] le (widthPrecision q g W) r) :=
    ordinary_unmarked_scores d q a g W s p₀ r z E₀ R (num 4+unit r) hq hW size large live
      (le_add_right _ _) clock₀ late off
  exact .andI
    ((indexed_suffix_cap_of_score plainBody d q g W z Y b i E T k one zero
      hq hW large hE hT wide hb hi (le_refl one)) (plain_unit_amplitudes J.columns zero)
      (fun live late => (scores live late).andE₁))
    ((indexed_suffix_cap_of_score mobiusBody d q g W z Y b i E T k one zero
      hq hW large hE hT wide hb hi (le_refl one)) (mobius_unit_amplitudes J.columns zero)
      (fun live late => (scores live late).andE₂))

/-- The existing right-product consumer uses the Möbius suffix. -/
theorem indexed_mollifier_cap (d q a g W s p₀ z Y b i E T k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le two T) (wide : Γ ⊢[PRAAx] le (radius Y) (T+one))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let J := scheduleOnWindow t z Y E T k (polynomialRowFloor t z Y E T k C) zero
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let M := radius Y+one
    let L := sharedLogCap S H V K t R
    let point := GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice mobiusBody S H J.columns d V one r zero z M L r) point) C one :=
  (indexed_suffix_caps d q a g W s p₀ z Y b i E T k hq hW size large hE hT wide hb hi clock₀ off).andE₂

#print axioms indexed_suffix_cap_of_score
#print axioms indexed_suffix_caps
#print axioms indexed_mollifier_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredMollifierCap
