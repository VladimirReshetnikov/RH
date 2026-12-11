import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenKernelUniformRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightRefinement
import IPRADerivations.Analysis.Integration.CompactGrids.GaussianCompactMeshIndependence
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-!
# The literal fine Mellin suffix and the compact Euler quadrature

The fine suffix uses the original right endpoints on the unit-step mesh.
The compact Euler quadrature uses left endpoints. Its original time
modulus bounds the one-cell displacement at each shared position.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianCompactLogarithmBounds (domain)
open GaussianCompactRiemannName (grid value inside grid_inside value_grid sampleBody sampleData sample_body_at
  quadrature evaluatorName nameData)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr subst_radiusPoint)
open GaussianEulerQuadraticKernelCompactName (lipschitz local_modulus_at)
open GaussianEulerSquareKernel (doubled)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianGammaEulerHeadLower (translated)
open GaussianNamedInverseRate (rate_at rateNumerator rateDenominator denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianReciprocalHorner (qsub_add_cancel)
open TwistThetaFrozenKernelUniformRows (rowError original_row_distance)
open TwistThetaGammaFrozenPiScale (numerator denominator)
open TwistThetaGaussianFrozenDecay (frozenClock)
open TwistThetaRightCompactVariation (integrand)
open TwistThetaRightRefinement (suffix meshBody meshData mesh_at subst_meshData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Kernel" => GaussianEulerQuadraticKernelCompactName.evaluatorF
local notation "args" => GaussianEulerPositiveScalingIntegrand.fixedData
local notation "theta" => GaussianEulerQuadraticKernelCompactName.source

ipra_subst numerator [GaussianNamedPositiveLogarithm.numerator]
ipra_subst denominator [GaussianNamedPositiveLogarithm.denominator]
ipra_subst frozenClock [GaussianFastValueCut.subst_exponent, GaussianRadiusExponentialLipschitzRate.subst_factor,
  GaussianNameBounds.subst_U]

def cellError (s R E T S k V : PTm n) : PTm n :=
  (rowError R E T+two)*V+lipschitz S E T (numerator k) (denominator k)*unit s

ipra_subst cellError [rowError, GaussianEulerCompactPowerMajorant.majorant,
  GaussianEulerCompactPowerMajorant.exponentRadius, GaussianCompactLogarithmBounds.subst_radius,
  GaussianEulerQuadraticKernelCompactName.subst_lipschitz, subst_numerator, subst_denominator]

private theorem endpoint_span (A V : PTm n) (hV : Γ ⊢[PRAAx] le one V) : Γ ⊢[PRAAx]
    distanceBounded (value (pairT (succ A) V)) (radiusPoint A V) one V := by
  have query : Γ ⊢[PRAAx] value (pairT (succ A) V) ≐ radiusPoint (succ A) V :=
    (GaussianCompactRiemannName.fraction_congr _ _ _ _ (fst_pair _ _) (snd_pair _ _)).eqTrans
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hV)
  have ordered := (GaussianEulerIncompleteFactorialDenominator.radius_add_same one A V hV).eqTrans
    (radius_congr (by ipra_ring : Γ ⊢[PRAAx] one+A ≐ succ A) (.eqRefl V))
  have read := (qsub_congr (query.eqTrans ordered.eqSymm) (.eqRefl _)).eqTrans
    (qsub_add_cancel _ _ (ofGaussian_canonical _ _ hV))
  exact GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one V hV)

private theorem local_grid_cell (s k r i w S B C E T H : PTm n)
    (h : Γ ⊢[PRAAx] theta w S B (numerator k) (denominator k) one C E T)
    (hC : Γ ⊢[PRAAx] le one C) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (C*H)) (hr : Γ ⊢[PRAAx] le s r) :
    let V := E*H
    let L := lipschitz S E T (numerator k) (denominator k)
    Γ ⊢[PRAAx] (domain (succ (H+i)) V E T ⋏
      distanceBounded (ap3 Kernel r (pairT (succ (H+i)) V) (args w B (numerator k) (denominator k)))
        (ap3 Kernel r (grid i (C*H) one C E) (args w B (numerator k) (denominator k)))
        (two*V+L*unit s) (V*unit s)) := by
  intro V L
  let N := C*H
  let a := succ (H+i)
  let t := pairT a V
  let u := grid i N one C E
  have hE := h.andE₁.andE₁.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE,hH] using [V]
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [hC,hH] using [N]
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ _
  have within : Γ ⊢[PRAAx] le a ((one+C)*H) := by
    have hI : Γ ⊢[PRAAx] le (succ i) (C*H) := hi
    ipra_le! with [hI] using [a]
  have hLower : Γ ⊢[PRAAx] le V (E*a) := by ipra_le! using [V,a]
  have hUpper : Γ ⊢[PRAAx] le a (T*V) := by
    have endpoint := h.andE₁.andE₂.andE₂
    ipra_le! with [within,endpoint] using [V]
  have hDom : Γ ⊢[PRAAx] domain a V E T := .andI (.andI ha hV) (.andI hLower hUpper)
  have ht : Γ ⊢[PRAAx] inside one C E t := by
    have start : Γ ⊢[PRAAx] le (one*V) (E*a) := le_congr (by ipra_ring) (.eqRefl _) hLower
    have finish : Γ ⊢[PRAAx] le (E*a) ((one+C)*V) :=
      le_congr (.eqRefl _) (by unfold V; ipra_ring) (mul_le_mul_left E within)
    have U := fst_pair (Γ := Γ) a V
    have D := snd_pair (Γ := Γ) a V
    exact .andI (le_congr (.eqRefl _) U.eqSymm ha) (.andI (le_congr (.eqRefl _) D.eqSymm hV)
      (.andI (le_congr (congrMul (.eqRefl one) D).eqSymm (congrMul (.eqRefl E) U).eqSymm start)
        (le_congr (congrMul (.eqRefl E) U).eqSymm (congrMul (.eqRefl _) D).eqSymm finish)))
  have hu := grid_inside i N one C E h.andE₁.andE₂.andE₁ hE hN (le_of_lt hi)
  have value_u : Γ ⊢[PRAAx] value u ≐ radiusPoint (H+i) V := by
    have e₁ : Γ ⊢[PRAAx] one*N+C*i ≐ (H+i)*C := by unfold N; ipra_ring
    have e₂ : Γ ⊢[PRAAx] E*N ≐ V*C := by unfold N V; ipra_ring
    have eu := GaussianEulerDecayFactorBounds.fraction_is_radius_point (one*N+C*i) (E*N)
      (positive_product _ _ hE hN)
    exact (value_grid i N one C E).eqTrans (eu.eqTrans
      ((radius_congr e₁ e₂).eqTrans (radius_rescale (H+i) V C hV hC)))
  have near := distance_congr (.eqRefl _) value_u.eqSymm (.eqRefl _) (.eqRefl _) (endpoint_span (H+i) V hV)
  let x := args w B (numerator k) (denominator k)
  have modulus := GaussianEulerQuadraticKernelCompactName.sampled_modulus w S B (numerator k) (denominator k) one C E T h
  have model := GaussianCompactRiemannName.sampled_modulus_at Kernel one C E L x r r t u one V modulus hV ht hu near
  have hU := unit_positive (Γ := Γ) s
  have late := GaussianExponentialReference.unit_monotone hr
  have coarse := distance_radius_mono _ _ _ _ (two*V+L*unit s) (V*unit s) (denominator_positive V r r hV)
    (positive_product _ _ hV hU) (by
      unfold rateNumerator rateDenominator
      have allowance := mul_le_mul_right (two*V*V*unit r) late
      exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (L*V*unit s*unit r*unit r) allowance)) model
  exact .andI hDom coarse

private theorem combined_cell (s k p q r i z R B w S D j C E T H x : PTm n)
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (h : Γ ⊢[PRAAx] theta w S D (numerator k) (denominator k) one C E T)
    (hC : Γ ⊢[PRAAx] le one C) (hH : Γ ⊢[PRAAx] le one H)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w D) D ≐ ofGaussian (translated z B j) B)
    (hk : Γ ⊢[PRAAx] le (frozenClock s (T*T) x) k)
    (hp : Γ ⊢[PRAAx] le s p) (hq : Γ ⊢[PRAAx] le s q) (hr : Γ ⊢[PRAAx] le s r)
    (hi : Γ ⊢[PRAAx] lt i (C*H)) : Γ ⊢[PRAAx]
    distanceBounded (integrand p q z B (succ (H+i)) (E*H) j x)
      (ap3 Kernel r (grid i (C*H) one C E) (args w D (numerator k) (denominator k)))
      (cellError s R E T S k (E*H)) ((E*H)*unit s) := by
  let V := E*H
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul _ _ h.andE₁.andE₁.andE₂.andE₁ hH
  have hU := unit_positive (Γ := Γ) s
  have d := local_grid_cell s k r i w S D C E T H h hC hH hi hr
  have compare := original_row_distance s k p q r z R B w D (succ (H+i)) V j E T x
    hz d.andE₁ h.andE₁.andE₁.andE₁ hT hj he hk hp hq hr
  have scaled := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm _ _)
    (distance_radius_scale hU hV compare)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold cellError V; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hV hU) scaled d.andE₂)

/-- The actual right-endpoint suffix at denominator `E*H` compares to the
original compact Euler quadrature at the same number of cells. -/
theorem original_fine_quadrature (s k p q r z R B w S D j C E T H x : PTm n)
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (h : Γ ⊢[PRAAx] theta w S D (numerator k) (denominator k) one C E T)
    (hC : Γ ⊢[PRAAx] le one C) (hH : Γ ⊢[PRAAx] le one H)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w D) D ≐ ofGaussian (translated z B j) B)
    (hk : Γ ⊢[PRAAx] le (frozenClock s (T*T) x) k)
    (hp : Γ ⊢[PRAAx] le s p) (hq : Γ ⊢[PRAAx] le s q) (hr : Γ ⊢[PRAAx] le s r) :
    let V := E*H
    let N := C*H
    Γ ⊢[PRAAx] distanceBounded (suffix one H N V j q x p z B)
      (quadrature Kernel r N one C E (args w D (numerator k) (denominator k)))
      (C*cellError s R E T S k V) (E*(V*unit s)) := by
  intro V N
  let A := cellError s R E T S k V
  let d := V*unit s
  let f := offB meshBody
  let g := sampleBody Kernel
  let left := pairT H (meshData one V j q x p z B)
  let right := sampleData r N one C E (args w D (numerator k) (denominator k))
  have hE := h.andE₁.andE₁.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE,hH] using [V]
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [hC,hH] using [N]
  have hd : Γ ⊢[PRAAx] le one d := by ipra_pos with [hV,unit_positive (Γ := Γ) s] using [d]
  have gap : Γ ⊢[PRAAx] distanceBounded (sum f N left) (sum g N right) (N*A) d := by
    apply QSumTactics.qsum_distance_bounded f g N left right A d hd
    ipra_enter [hi] with [hz, h, hC, hH, hT, hj, he, hk, hp, hq, hr]
      using [f,g,left,right,V,N,A,d,GaussianEulerExponentCompactBounds.subst_source,
        GaussianEulerQuadraticKernelCompactName.subst_source,GaussianEulerQuadraticKernelCompactName.subst_doubled,
        GaussianGammaEulerHeadLower.subst_translated,GaussianRationalHorner.subst_ofGaussian,
        subst_frozenClock, GaussianEulerPositiveScalingIntegrand.subst_fixedData, subst_meshData,
        GaussianCompactRiemannName.subst_sampleData, subst_unit, subst_cellError, subst_numerator, subst_denominator]
    ipra_scope i sh Δ
    let I := sh H+i
    have lhs := (inst2_offB_pair (Γ := Δ) meshBody i (sh H)
      (meshData one (sh E*sh H) (sh j) (sh q) (sh x) (sh p) (sh z) (sh B))).eqTrans
      (mesh_at I one (sh E*sh H) (sh j) (sh q) (sh x) (sh p) (sh z) (sh B))
    have key : Δ ⊢[PRAAx] one*succ I ≐ succ I := by ipra_ring
    have lhs' : Δ ⊢[PRAAx] TwistThetaRightRefinement.meshValue I one (sh E*sh H)
        (sh j) (sh q) (sh x) (sh p) (sh z) (sh B) ≐
        integrand (sh p) (sh q) (sh z) (sh B) (succ I) (sh E*sh H) (sh j) (sh x) := by
      unfold TwistThetaRightRefinement.meshValue
      ipra_congr (integrand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, key, .eqRefl _, .eqRefl _, .eqRefl _]
        using [TwistThetaRightCompactVariation.subst_integrand]
    have rhs := sample_body_at (Γ := Δ) Kernel i (sh r) (sh C*sh H) one (sh C) (sh E)
      (args (sh w) (sh D) (numerator (sh k)) (denominator (sh k)))
    have step := combined_cell (sh s) (sh k) (sh p) (sh q) (sh r) i
      (sh z) (sh R) (sh B) (sh w) (sh S) (sh D) (sh j) (sh C) (sh E) (sh T) (sh H) (sh x)
      hz h hC hH hT hj he hk hp hq hr hi
    simpa only [GaussianCompactRiemannName.sample_entry,sh,Syn.shift] using
      distance_congr (lhs.eqTrans lhs').eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) step
  have weighted := distance_mul_left hV hd (radius_bounded one V hV) gap
  have weightRead : Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.weight C E N ≐ radiusPoint one V := by
    have en := positive_product _ _ hE hN
    have ce : Γ ⊢[PRAAx] E*N ≐ V*C := by unfold N V; ipra_ring
    have weightFirst : Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.weight C E N ≐ radiusPoint C (E*N) :=
      GaussianEulerDecayFactorBounds.fraction_is_radius_point C (E*N) en
    exact weightFirst.eqTrans ((radius_congr (by ipra_ring) ce).eqTrans
      (radius_rescale one V C hV hC))
  have read := distance_congr (.eqRefl _) (qmul_congr weightRead.eqSymm (.eqRefl (sum g N right)))
    (by ipra_ring : Γ ⊢[PRAAx] one*(N*A) ≐ N*A) (.eqRefl _) weighted
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hV hd) (positive_product _ _ hE hd)
    (le_of_eq_add (d := zero) (by dsimp only [A,d,V,N]; ipra_ring)) read

/-- If the fine offset is a multiple of the Euler name's mesh, the
comparison keeps its original compact name and independent observation. -/
theorem original_euler_mesh_distance (k p r w S B C E T H M : PTm n)
    (h : Γ ⊢[PRAAx] theta w S B (numerator k) (denominator k) one C E T)
    (hC : Γ ⊢[PRAAx] le one C) (hM : Γ ⊢[PRAAx] le one M)
    (hH : Γ ⊢[PRAAx] H ≐ M*GaussianCompactRiemannName.mesh p (lipschitz S E T (numerator k) (denominator k)) T)
    (hr : Γ ⊢[PRAAx] le (GaussianCompactRiemannName.precision p T) r) : Γ ⊢[PRAAx]
    distanceBounded (quadrature Kernel r (C*H) one C E (args w B (numerator k) (denominator k)))
      (ap2 GaussianEulerQuadraticKernelCompactName.nameF p
        (GaussianEulerQuadraticKernelCompactName.data w S B (numerator k) (denominator k) one C E T))
      (num 3) (unit (p+num 6)) := by
  let L := lipschitz S E T (numerator k) (denominator k)
  let N := GaussianCompactRiemannName.mesh p L T
  let x := args w B (numerator k) (denominator k)
  have input := GaussianEulerQuadraticKernelCompactName.compact_input w S B (numerator k) (denominator k) one C E T h
  have approx := GaussianCompactMeshIndependence.arbitrary_refinement Kernel p r (C*M) one C E L T x
    input (Common.one_le_mul _ _ hC hM) hr
  have cells : Γ ⊢[PRAAx] C*H ≐ C*M*N := (congrMul (.eqRefl C) hH).eqTrans (by ipra_ring)
  have left := GaussianCompactRiemannName.quadrature_index_congr Kernel r _ _ one C E x cells
  have right := GaussianEulerQuadraticKernelCompactName.name_at (Γ := Γ) p w S B (numerator k) (denominator k) one C E T
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) approx

#print axioms original_fine_quadrature
#print axioms original_euler_mesh_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelQuadrature
