import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainComparison

/-! The original logarithmic integral on the fixed grid agrees with
the square of the shifted reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient coefficient_bound)
open GaussianEulerIntegrationByPartsParameterShift (shifted_coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (actual_inverse inverse separated)
open GaussianPositiveRationalLogarithm (sample)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same norm_from_distance_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (ofGaussian qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr qone qone_bounded reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderDyadicLaplaceLogNode (log_against_name)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (mesh_ends_at_cutoff mesh_starts_at_one panels)
open PrimeRemainderMellinStrictRight (gap shifted_orders)
open RHContourMellinExplicit (log plain)
open RHContourMellinGrid (log_bound)
open RHContourMellinLogBoundary (endpoint_bound squared_inverse)
open RHContourMellinLogCell (cellCost)
open RHContourMellinLogFold (power productRow telescope)
open RHContourMellinLowerEndpoint (log_at_equal power_at_equal)
open RHContourMellinPowerEndpoints (power_at_cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open RHContourMellinWindow (logNode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem against_inverse_square (g : Grid) (p z B : PTm 1) (T R A x m : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R) :
    let N := panels g T x
    let D := nodeDen g x
    let v := scalarAt g.gridClock x
    let P := scalarAt p x
    let t := monus (scalarAt g.logClock x) v
    let E := scalarAt B x
    let Z₀ := scalarAt z x
    let Z := shifted Z₀ E
    let I := inverse Z E
    (Γ ⊢[PRAAx] separated Z E) → (Γ ⊢[PRAAx] bounded I one one) →
    (Γ ⊢[PRAAx] source (shifted Z E) R E one) → (Γ ⊢[PRAAx] source Z R E one) →
    (Γ ⊢[PRAAx] gap Z₀ E one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) P) → (Γ ⊢[PRAAx] le (v+v) t) →
    (Γ ⊢[PRAAx] le T (unit A)) → (Γ ⊢[PRAAx] le (A*unit m) T) →
    (Γ ⊢[PRAAx] le (meshScale g x*(nodeNum g N x+D)) (scalarAt g.source.horizon x)) →
    (Γ ⊢[PRAAx] le ((T*cellCost R T A)*unit m) D) →
    (Γ ⊢[PRAAx] le T (unit P)) → (Γ ⊢[PRAAx] le m P) → (Γ ⊢[PRAAx] le m t) →
    (Γ ⊢[PRAAx] distanceBounded (sum (plain g p z B) N x) (qnegative I) (num 10) (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded (sum (log g p z B) N x) (qmul I I) (num 111) (unit m)) := by
  intro N D v P t E Z₀ Z I sep inv upper lower strict room pClock tClock cap tail horizon mesh late low logLate plainNear
  let Y := shifted Z E
  let c := coefficient Y E
  let U := unit m
  let L₀ := logNode g zero x
  let L₁ := logNode g N x
  let X₀ := power g p z B zero x
  let X₁ := power g p z B N x
  have hD := unit_positive (Γ := Γ) v
  have hU := unit_positive (Γ := Γ) m
  have start := mesh_starts_at_one g x off
  have stop := (congrAdd (.eqRefl D) ((congrAdd off (.eqRefl _)).eqTrans (zero_add N))).eqTrans
    (mesh_ends_at_cutoff g T x hT)
  have expGear : Γ ⊢[PRAAx] c ≐ ofGaussian Z E :=
    (shifted_coefficient Z E sep.andE₁).eqTrans
      ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
        (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianRationalHorner.ofGaussian_canonical _ _ sep.andE₁)))
  have cancel := (qmul_congr (.eqRefl I) expGear).eqTrans (actual_inverse Z E sep)
  have coefficientCap := coefficient_bound Y R E upper.andE₁ upper.andE₂.andE₂
  have sourceEnd : Γ ⊢[PRAAx] GaussianEulerVerticalExponentReference.source Y R E (D*T) D :=
    .andI (.andI upper.andE₁ upper.andE₂.andE₂) (.andI (Common.one_le_mul D T hD hT) hD)
  have top := power_at_cutoff P Y R E T D hT hR sourceEnd
    (shifted_orders Z₀ E one sep.andE₁ (le_refl _) strict).andE₁ late
  have power_read {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
      Γ ⊢[PRAAx] point P Y E a D ≐ point P Y E b D := by
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl P,.eqRefl Y,.eqRefl E,e,.eqRefl D] using [point]
  have X₁Read : Γ ⊢[PRAAx] X₁ ≐ point P Y E (D*T) D := power_read (stop.eqTrans (mul_comm T D))
  have X₀Read : Γ ⊢[PRAAx] X₀ ≐ point P Y E D D := power_read start
  have near₀ := distance_congr X₀Read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (power_at_equal P Y E D (R+one) m sep.andE₁ hD coefficientCap low)
  have X₀Norm : Γ ⊢[PRAAx] bounded X₀ (num 6) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (norm_from_distance_same (le_refl _) (distance_radius_mono_den (le_refl _) hU near₀) qone_bounded)
  have L₁Norm := log_bound g N x A (le_congr stop.eqSymm (.eqRefl _) (mul_le_mul_right D cap))
  have toStart : Γ ⊢[PRAAx] le (nodeNum g zero x) (nodeNum g N x) :=
    add_le_add_left _ (add_le_add_left _ (zero_le _))
  have phase₀ := log_against_name (nodeNum g zero x) v (scalarAt g.logClock x) (scalarAt g.source.horizon x)
    (le_add_right _ _) (le_trans (mul_le_mul_left _ (add_le_add_right D toStart)) horizon)
  have phase : Γ ⊢[PRAAx] distanceBounded L₀ (sample t D D) (num 8) (unit t) := by
    have read : Γ ⊢[PRAAx] sample t (nodeNum g zero x) D ≐ sample t D D := by
      ipra_congr (sample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl t,start,.eqRefl D]
        using [GaussianPositiveRationalLogarithm.subst_sample]
    exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) phase₀
  have zero₀ := distance_triangle_same _ _ _ _ _ _ (unit_positive t) phase (log_at_equal t D hD)
  have phase16 : Γ ⊢[PRAAx] distanceBounded L₀ qzero (num 16) (unit t) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) zero₀
  have phaseM : Γ ⊢[PRAAx] distanceBounded L₀ qzero (num 16) U :=
    distance_radius_mono_den hU (unit_monotone logLate) phase16
  have L₀Norm : Γ ⊢[PRAAx] bounded L₀ (num 16) U :=
    (distance_zero_iff L₀ (num 16) U hU).iffMp phaseM
  have ends := endpoint_bound X₀ X₁ L₀ L₁ A T m hT tail
    (bound_congr X₁Read.eqSymm (.eqRefl _) (.eqRefl _) top) X₀Norm L₁Norm L₀Norm
  have raw := telescope g p z B T R A x hT off upper lower room pClock tClock cap horizon
  have fold := distance_radius_mono _ _ _ _ one U hD hU
    (le_congr (.eqRefl _) (one_mul _).eqSymm mesh) raw
  exact squared_inverse _ _ _ c I m (sum_canonical _ _ _) (reciprocal_canonical _) inv cancel ends fold plainNear

#print axioms against_inverse_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogComparison
