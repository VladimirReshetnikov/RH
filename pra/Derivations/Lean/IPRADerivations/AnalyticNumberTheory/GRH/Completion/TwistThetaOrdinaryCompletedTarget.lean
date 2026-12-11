import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryMellinSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinPolynomialReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGammaWindow

/-! Read the literal stored full Mellin polynomial at an arbitrary
rational strip target using the original completed-value schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompletedTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistChoiceCount (gammaExponent)
open TwistThetaCommonChartMesh (rightMesh common_denominator denominator right_mesh_paid right_mesh_euler_multiple)
open TwistThetaCommonMellinChart (common_log_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaFineGammaFactor (referencePrecision rowClock)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix)
open TwistThetaOrdinaryMellinSum (named_origin_dirichlet plain_prefix)
open TwistThetaRightDirichletPrefix (dirichletPrefix)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaOrdinaryRightGammaFactor (eulerLipschitz)
open TwistThetaOrdinaryRightMeshSchedule (cutoffDemand accuracyDenominator)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime uniformSchedule storedLogCap storedPolynomials)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGammaUniformWindow (lowerEndpointCap upperEndpointCap)
open TwistThetaRightGridSchedule (commonClock meshDemand native_mesh_guard)
open TwistThetaRightStagePayment (roundingCost spatialCost native_stage_payment)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGammaWindow (stripFactorObservation strip_endpoint_caps strip_frozen_clock_cap strip_compact_factor)
open TwistThetaStripMellinPolynomialReadback (finite_theta_bound stored_against_named)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator vertex_guards vertex_centered_read)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem full_polynomial_payment (C T H V P F U : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (room : Γ ⊢[PRAAx] le H ((T+one)*V))
    (rows : Γ ⊢[PRAAx] le (two*T) F)
    (clock : Γ ⊢[PRAAx] le (num 4*gridDemand C P*F) U) :
    Γ ⊢[PRAAx] le ((H*(num 5*C))*P) (V*U) := by
  have total := mul_le_mul_right (num 5*C*P) room
  have time : Γ ⊢[PRAAx] le (T+one) (two*T) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl T) hT)
  have spare : Γ ⊢[PRAAx] le ((T+one)*(num 5*C*P)) (num 4*gridDemand C P*F) :=
    le_trans (mul_le_mul_right (num 5*C*P) (le_trans time rows))
      (le_of_eq_add (d := num 3*C*P*F) (by unfold gridDemand; ipra_ring))
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) total)
    (mul_le_mul_left V (le_trans spare clock))

/-- The full stored polynomial with a specified coefficient program and parity. -/
def storedOrigin (a : PTm 2) (d j x t z Y C : PTm n) : PTm n :=
  let J := uniformSchedule t z Y C
  let S := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let r := J.rowClock
  originPolynomial a (S+J.upperTime*J.timeDenominator) J.columns d J.timeDenominator j r x z
    (radius Y+one) (storedLogCap t J) r

/-- Evaluate the stored polynomial at an arbitrary rational vertex. All
unit amplitudes share the same mesh, independently of their parity. -/
theorem stored_completed_dirichlet (φ : PTm 2) (d j x t z Y C A D : PTm n) (B : ZT n)
    (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes φ (uniformSchedule t z Y C).columns x)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let J := uniformSchedule t z Y C
    let K := meshFactor t (coefficientCutoff t)
    let W := rightMesh t K J.meshDemand J.eulerPanels
    let w := phaseNumerator A D B
    let b := phaseDenominator D
    let r := J.rowClock
    let G := compactQuadrature J.columns W J.lowerTimeDenominator J.upperTime J.timeDenominator j r z r w b
    let p := dirichletPrefix φ J.columns (succ d) x r w b
    let g := stripFactorObservation J.gammaPrecision Y A D j B
    Γ ⊢[PRAAx] distanceBounded (evaluate (storedOrigin φ d j x t z Y C) (node A B D))
      (qmul G p) (num 4) J.accuracyDenominator ⋏
      (distanceBounded G g one (unit J.gammaPrecision) ⋏ lower g one (pw two (gammaExponent (factorHeight Y)))) := by
  intro J K W w b r G p g
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let F := J.columns
  let P := J.accuracyDenominator
  let a := J.gammaPrecision
  let V := J.timeDenominator
  let S := pred (K*J.detectorRefinement)
  let H := S+T*V
  let M := radius Y+one
  let L := storedLogCap t J
  let R := radius Y
  let f := evaluate (storedOrigin φ d j x t z Y C) (node A B D)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hE : Γ ⊢[PRAAx] le two E := le_trans (le_add_right two _) (le_add_right _ _)
  have hE' := le_trans Common.one_le_two hE
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 16 : PTm n))
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have hN : Γ ⊢[PRAAx] le one J.eulerPanels :=
    GaussianCompactRiemannName.mesh_positive (referencePrecision a) (eulerLipschitz Y E T J.frozenPiClock) T
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) F)
  ipra_rcases right_mesh_paid t K J.meshDemand J.eulerPanels ht hK hN as ⟨meshSize,hW⟩
  have hV : Γ ⊢[PRAAx] le one V := by
    change Γ ⊢[PRAAx] le one (E*fineStart F W)
    ipra_pos with [hE',hFact,hW] using [fineStart]
  let U := cutoffDemand t
  have hF : Γ ⊢[PRAAx] le one F :=
    le_trans (show Γ ⊢[PRAAx] le one (coefficientCutoff t) by ipra_pos with [ht] using [coefficientCutoff])
      (le_add_right _ _)
  have hU : Γ ⊢[PRAAx] le one U := by
    change Γ ⊢[PRAAx] le one (num 4*gridDemand F P)
    ipra_pos with [hF,hP] using [gridDemand]
  have tailPay : Γ ⊢[PRAAx] le (num 4*gridDemand F P) T :=
    le_trans (le_add_left _ (num 16)) (le_trans (le_add_right _ _) (le_add_right _ _))
  have colPay : Γ ⊢[PRAAx] le F (num 4*gridDemand F P) := by
    have some : Γ ⊢[PRAAx] le P (num 8*P) := le_of_eq_add (d := num 7*P) (by ipra_ring)
    exact le_congr (one_mul F) (by unfold gridDemand; ipra_ring)
      (mul_le_mul_right F (le_trans hP some))
  have hCT := le_trans colPay tailPay
  have hH : Γ ⊢[PRAAx] le (T*(E*fineStart F W)) H := le_add_left _ _
  have den : Γ ⊢[PRAAx] V ≐ t*(K*J.detectorRefinement) :=
    (common_denominator F E t K J.meshDemand J.eulerPanels).eqTrans (mul_assoc t K J.detectorRefinement)
  have hRef : Γ ⊢[PRAAx] le one J.detectorRefinement :=
    TwistThetaCommonChartMesh.detector_refinement_positive F E J.meshDemand J.eulerPanels hE' hN
  let X := K*J.detectorRefinement
  have isSucc := Common.pos_of_one_le (positive_product K J.detectorRefinement hK hRef)
  have hS : Γ ⊢[PRAAx] le S V :=
    le_trans (le_congr (.eqRefl _) isSucc.eqSymm (le_succ_self S))
      (le_congr (one_mul X) den.eqSymm (mul_le_mul_right X ht))
  have room : Γ ⊢[PRAAx] le H ((T+one)*V) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ hS (le_refl (T*V)))
  have geo := vertex_guards Y A D B hD hA hB
  have hb : Γ ⊢[PRAAx] le one b := geo.andE₁.andE₁
  have disk := bounded_radius_mono_same (le_refl one) (le_add_right R one) geo.andE₂.andE₂.andE₂
  have logs : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap H V) L :=
    le_trans (common_log_paid (Γ := Γ) H V K t J.detectorRefinement).andE₁
    (le_add_left _ _)
  change Γ ⊢[PRAAx] unitAmplitudes φ F x at amp
  have caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum φ (Syn.shift F) (succ (Syn.shift d)) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift r) (Syn.shift x) (Syn.shift z)) (Syn.shift F) one) := by
    ipra_enter [_hi] with [hV,hj,amp] using [subst_unitAmplitudes]
    ipra_scope i sh Δ
    exact finite_theta_bound φ (sh F) (succ (sh d)) (succ i) (sh V) (sh j) (sh r) (sh x) (sh z) hV hj amp
  let c := roundingCost F R E T V
  let m := meshDemand F P R E T z
  have mesh : Γ ⊢[PRAAx] le m W := le_trans (le_add_right _ _) meshSize
  have clock : Γ ⊢[PRAAx] le (commonClock F P R E T V) r :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have laterClock : Γ ⊢[PRAAx] le (binaryLength (num 4*gridDemand F P*c)) r :=
    le_trans (le_add_left _ _) clock
  have budget := le_trans (binary_length_correct (Γ := Γ) (num 4*gridDemand F P*c)).andE₁
    (GaussianExponentialReference.unit_monotone laterClock)
  have mesh_le_den : Γ ⊢[PRAAx] le W V :=
    le_congr (one_mul W) (mul_assoc E (fact F) W)
      (mul_le_mul_right W (positive_product E (fact F) hE' hFact))
  have rows_le_den : Γ ⊢[PRAAx] le F V := by ipra_le! with [mesh, mesh_le_den] using [m, meshDemand]
  have spatial : Γ ⊢[PRAAx] le (num 4*gridDemand F P*spatialCost F R E T z) V := by
    ipra_le! with [mesh, mesh_le_den] using [m, meshDemand]
  have stage := native_stage_payment F P R E T V r z rows_le_den spatial budget
  have sum := named_origin_dirichlet φ F W E T H (succ d) j x U z r w b R P amp hj hU
    (.orI₂ (TwistThetaOrdinaryUniformRight.square_cutoff_paid t Y)) hW hE hT hCT hP hH
    geo.andE₁ geo.andE₂.andE₁ geo.andE₂.andE₂.andE₁ (native_mesh_guard F P R E T W z mesh) (le_refl U) tailPay stage
  have poly := stored_against_named φ H F d V j r x z M L r w b F hb hV disk logs caps
  have point := vertex_centered_read A D B hD
  have read : Γ ⊢[PRAAx] evaluate (storedOrigin φ d j x t z Y C) (centered (shifted w b) b) ≐ f := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl _,point]
  have rounding : Γ ⊢[PRAAx] le (two*T) c := by
    unfold c roundingCost
    ipra_le!
  have pay := full_polynomial_payment F T H V P c (unit r) hT room rounding budget
  have polyNear := distance_radius_mono _ _ _ _ one P (positive_product _ _ hV (unit_positive r)) hP
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) poly)
  have product : Γ ⊢[PRAAx] distanceBounded f (qmul G p) (num 4) P :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hP polyNear sum)
  ipra_rcases strip_endpoint_caps a Y A D j B hD hA hB hj as ⟨lo,hi⟩
  have endLo : Γ ⊢[PRAAx] le (lowerEndpointCap a Y) E := le_add_left _ _
  have endHi : Γ ⊢[PRAAx] le (upperEndpointCap a Y) T :=
    le_trans (le_add_left (upperEndpointCap a Y) (num 16+cutoffDemand t)) (le_add_right _ _)
  have piPaid := strip_frozen_clock_cap a Y A D j E T z B hD hA hB hj
  let m' := two*(t*K)*succ J.meshDemand
  have hm' : Γ ⊢[PRAAx] le one m' := by ipra_pos with [ht,hK] using [m']
  let F₀ := (T*eulerLipschitz Y E T J.frozenPiClock)*unit (referencePrecision a)
  have meshPaid : Γ ⊢[PRAAx] le F₀ W := le_trans (le_add_left _ _) meshSize
  have rowPaid : Γ ⊢[PRAAx] le (rowClock a R E T) r :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  exact .andI product (strip_compact_factor a Y A D j F W E T J.frozenPiClock r r m' z B hD hA hB
    hj (le_trans lo endLo) (le_trans hi endHi) piPaid rowPaid rowPaid hm'
    (right_mesh_euler_multiple t K J.meshDemand J.eulerPanels) meshPaid)

/-- The exact stored polynomial is the common compact Gamma observation
times the literal finite Mellin prefix, with the scheduled native error. -/
theorem stored_completed_prefix (d t z Y C A D : PTm n) (B : ZT n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d))
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let J := uniformSchedule t z Y C
    let K := meshFactor t (coefficientCutoff t)
    let W := rightMesh t K J.meshDemand J.eulerPanels
    let w := phaseNumerator A D B
    let b := phaseDenominator D
    let r := J.rowClock
    let G := compactQuadrature J.columns W J.lowerTimeDenominator J.upperTime J.timeDenominator one r z r w b
    let p := powerPrefix J.columns (succ d) r w b
    let g := stripFactorObservation J.gammaPrecision Y A D one B
    Γ ⊢[PRAAx] distanceBounded (evaluate (storedPolynomials d t z Y C).1 (node A B D))
      (qmul G p) (num 4) J.accuracyDenominator ⋏
      (distanceBounded G g one (unit J.gammaPrecision) ⋏ lower g one (pw two (gammaExponent (factorHeight Y)))) := by
  intro J K W w b r G p g
  have comp := stored_completed_dirichlet plainBody d one zero t z Y C A D B (le_refl one)
    (plain_unit_amplitudes J.columns zero) ht hD hA hB
  exact .andI (distance_congr (.eqRefl _) (qmul_congr (.eqRefl G) (plain_prefix J.columns (succ d) r w b prime))
    (.eqRefl _) (.eqRefl _) comp.andE₁) comp.andE₂

#print axioms stored_completed_dirichlet
#print axioms stored_completed_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompletedTarget
