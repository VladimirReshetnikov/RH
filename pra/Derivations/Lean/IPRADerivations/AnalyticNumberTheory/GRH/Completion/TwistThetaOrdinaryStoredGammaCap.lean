import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaCompactNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierVertex

/-! The actual stored ordinary Gamma factor has a constant norm bound at
every indexed strip vertex. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredGammaCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianGammaEulerHeadShift (shifted)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open Products (fact)
open RectangularGridIndex (last column row)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid)
open TwistThetaCommonMellinChart (common_log_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaCompactNorm (compact_gamma_norm)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinFrozenPower (precision)
open TwistThetaOrdinaryRightMeshPolynomial (originPolynomialError)
open TwistThetaOrdinaryStoredResidual (storedGamma)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime uniformSchedule storedLogCap)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightGammaPolynomial (compactGammaPolynomial compact_gamma_polynomial_distance)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator origin width)
open TwistThetaStripMollifierVertex (indexed_vertex phaseNumerator phaseDenominator)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 1000000 in
/-- Transfer a native compact Gamma bound to the stored polynomial
at the actual strip vertex. The Taylor observation costs one unit,
independently of the parity of the Gamma sample. -/
theorem indexed_gamma_cap_of_norm (j t z Y C b i bound : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) (hj : Γ ⊢[PRAAx] le j one)
    (norm : ∀ (F W E T V q r w R B : PTm n),
      (Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) →
      (Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B) →
      (Γ ⊢[PRAAx] le one E) → (Γ ⊢[PRAAx] le one T) → (Γ ⊢[PRAAx] le one V) →
      (Γ ⊢[PRAAx] le one (fineStart F W)) → (Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) →
      (Γ ⊢[PRAAx] V ≐ E*fineStart F W) →
      (Γ ⊢[PRAAx] bounded (compactQuadrature F W E T V j q z r w B) bound one)) :
    let J := uniformSchedule t z Y C
    let W := rightMesh t (meshFactor t (coefficientCutoff t)) J.meshDemand J.eulerPanels
    let G := compactGammaPolynomial J.columns W J.lowerTimeDenominator J.upperTime J.timeDenominator
      j J.rowClock z (radius Y+one) (storedLogCap t J) J.rowClock
    Γ ⊢[PRAAx] bounded (evaluate G (GaussianSquareGrid.node (origin Y) (denominator b) (width b) i))
      (one+bound) one := by
  intro J₀ W₀ G
  let J := uniformSchedule t z Y C
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let k := J.frozenPiClock
  let r := J.rowClock
  let K := meshFactor t (coefficientCutoff t)
  let F := J.columns
  let W := rightMesh t K J.meshDemand J.eulerPanels
  let V := J.timeDenominator
  let S := pred (K*J.detectorRefinement)
  let M := radius Y+one
  let L := storedLogCap t J
  let D := denominator b
  let w := phaseNumerator (column (width b) i) D (imaginaryNumerator Y b (row (width b) i))
  let d := phaseDenominator D
  ipra_rcases (indexed_vertex Y b i hb hi) as ⟨⟨upper, lower, realUpper, disk⟩, point⟩
  have hE : Γ ⊢[PRAAx] le one E := by
    change Γ ⊢[PRAAx] le one (lowerTime t Y)
    ipra_le! using [lowerTime]
  have hT : Γ ⊢[PRAAx] le one T := by
    change Γ ⊢[PRAAx] le one (upperTime t Y)
    ipra_le! using [upperTime]
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hN : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hW := (right_mesh_paid t K J.meshDemand J.eulerPanels ht hK hN).andE₂
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) F)
  have hV : Γ ⊢[PRAAx] le one V := by
    change Γ ⊢[PRAAx] le one (E*fineStart F W)
    ipra_pos with [hE, hFact, hW] using [fineStart]
  have hd : Γ ⊢[PRAAx] le one d := by
    ipra_pos with [denominator_positive b hb] using [d, phaseDenominator]
  let A := fineStart F W
  let H := monus (E*T) one*A
  let stop := T*V
  have hET := positive_product E T hE hT
  have endRead : Γ ⊢[PRAAx] A+H ≐ stop :=
    (by unfold H; ipra_ring : Γ ⊢[PRAAx] A+H ≐ (one+monus (E*T) one)*A).eqTrans
      ((congrMul (eq_add_of_le hET).eqSymm (.eqRefl A)).eqTrans
        (by change Γ ⊢[PRAAx] (E*T)*A ≐ T*(E*A); ipra_ring))
  have room : Γ ⊢[PRAAx] le (A+H) (S+stop) :=
    le_congr endRead.eqSymm (.eqRefl _) (le_add_left _ _)
  have logs : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (S+stop) V) L :=
    le_trans (common_log_paid (S+stop) V K t J.detectorRefinement).andE₁ (le_add_left _ _)
  have diskM := bounded_radius_mono_one (le_add_right (radius Y) one) disk
  have approx := compact_gamma_polynomial_distance F W E T V j r z M L r w d (S+stop) hd hV hj diskM room logs
  have late : Γ ⊢[PRAAx] le (polynomialRowFloor t z Y E T k C) r := le_add_left _ _
  have budget := (polynomial_row_payments t z Y E T k C r late).andE₂.andE₂.andE₂
  have cost : Γ ⊢[PRAAx] le (num 3*T) ((C+num 8)*originPolynomialError T V*t) := by
    ipra_le! with [ht, hV] using [originPolynomialError]
  have length : Γ ⊢[PRAAx] le H stop := le_congr (.eqRefl _) endRead (le_add_left _ _)
  have weighted : Γ ⊢[PRAAx] le (H*num 3) (V*(num 3*T)) :=
    le_congr (.eqRefl _) (by unfold stop; ipra_ring) (mul_le_mul_right (num 3) length)
  have paid : Γ ⊢[PRAAx] le ((H*num 3)*one) (one*(V*unit r)) := by
    exact le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
      (le_trans weighted (mul_le_mul_left V (le_trans cost budget)))
  have den := positive_product V (unit r) hV (unit_positive r)
  have near := distance_radius_mono _ _ _ _ one one den (le_refl one) paid approx
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hFact, hW] using [A, fineStart]
  have actual := norm F W E T V r (precision M r) w (radius Y) d lower upper hE hT hV hA realUpper (.eqRefl V)
  have cap := norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) near) actual
  exact bound_congr (evaluate_congr (.eqRefl G) point) (.eqRefl _) (.eqRefl _) cap

#print axioms indexed_gamma_cap_of_norm

theorem indexed_gamma_cap (t z Y C b i : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) :
    Γ ⊢[PRAAx] bounded (evaluate (storedGamma t z Y C)
      (GaussianSquareGrid.node (origin Y) (denominator b) (width b) i)) (num 18) one := by
  have raw := indexed_gamma_cap_of_norm one t z Y C b i (num 17) ht hb hi (le_refl one)
    (fun F W E T V q r w R B lower upper hE hT hV _ right mesh =>
      compact_gamma_norm F W E T V q z r w R B lower upper hE hT hV right mesh)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) raw

#print axioms indexed_gamma_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredGammaCap
