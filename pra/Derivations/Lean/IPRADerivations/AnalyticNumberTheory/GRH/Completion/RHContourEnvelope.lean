import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRH
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianCoordinateRadius

/-! A single physical region for the Laplace estimates. At every
refinement the contour disks stay to the right of the model pole
by at least half the original gap. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open ChartDictionaryAffine (centreCap)
open ComplexLogarithmRemainder (eval_re_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (evaluate qadd ofGaussian_represents scalar_congr)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qsub_canonical comparison_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalValueBounds (upper upper_order_left upper_of_radius)
open RetainedHorizontalContourGeometry (point centered)
open RHContourControl (caps meshCap)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open RHContourWindowCosts (radius baseCap base_bound)
open WeightedContourRH (chartOrigin chart_point_centered)
open WeightedContourTables (chartPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_after_move (a D y z : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] RationalNormalForm.wellFormed z)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (a+one) D) y)
    (move : Γ ⊢[PRAAx] upper y z one D) :
    Γ ⊢[PRAAx] rationalLE (fraction a D) z := by
  have order := RationalConvexEndpointBudget.order_of_upper _ _ _ _ hD
    (upper_order_left _ _ _ _ _ low move)
  ipra_rw [← TwistThetaDetectorPanelMass.add_fraction_same a one D hD] at order
  have both := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ order
    (RationalArgmin.reflexive (RationalArithmetic.negative (fraction one D)))
  exact rationalLE_congr (add_negative_cancel (fraction a D) _
    (RationalNormalForm.normalize_well_formed _ _ hD)) (add_negative_cancel z _ hz) both

theorem node_lower (J x D u v a b : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le (D*a) (x*b)) :
    Γ ⊢[PRAAx] rationalLE (fraction a b)
      (fstT (chartPoint (chartOrigin J) (centered J x D u v))) := by
  ipra_rw [chart_point_centered J x D u v hD]
  refine comparison_of_cleared _ _ _ _ _ _ hb hD (fraction_represents _ _ hb) ?_ hx
  unfold point
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ _ hD).andE₁
  apply ZT.derive
  rw [eval_re_code]

theorem disk_lower (r0 c w a D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (a+one) D) (fstT (chartPoint r0 c)))
    (hw : Γ ⊢[PRAAx] bounded w one D) :
    Γ ⊢[PRAAx] rationalLE (fraction a D) (fstT (chartPoint r0 (qadd c w))) := by
  have dist : Γ ⊢[PRAAx] distanceBounded (chartPoint r0 c) (chartPoint r0 (qadd c w)) one D :=
    bound_congr (show Γ ⊢[PRAAx] qnegative w ≐
      qsub (chartPoint r0 c) (chartPoint r0 (qadd c w)) by ipra_gauss_eq using [chartPoint])
      (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ hD hw)
  exact lower_after_move _ _ _ _ hD (qsub_canonical _ _).andE₂.andE₁ low
    (upper_of_radius _ _ _ _ (GaussianCoordinateRadius.coordinates _ _ _ _ hD dist).andE₁)

def size (J H : PTm n) := (two*radius J H+one)+baseCap J one zero zero

/-- One bound in physical coordinates, independent of the contour mesh. -/
def covers (J C E H P B : PTm n) : Fm PTm n :=
  .all (bounded (chartPoint (chartOrigin (Syn.shift J)) (var 0)) (size (Syn.shift J) (Syn.shift H)) one ⟶
    rationalLE (fraction (two*Syn.shift C+one) (two*Syn.shift E))
      (fstT (chartPoint (chartOrigin (Syn.shift J)) (var 0))) ⟶
    bounded (evaluate (Syn.shift P) (var 0)) (Syn.shift B) one)

ipra_subst radius
ipra_subst baseCap
ipra_subst size
ipra_subst covers [Syn.shift_subst,Syn.subst_shift]

theorem disk (J C E H P B S c : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hES : Γ ⊢[PRAAx] le E S) (hc : Γ ⊢[PRAAx] bounded c (two*radius J H) one)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (two*C+one+one) (two*E)) (fstT (chartPoint (chartOrigin J) c)))
    (h : Γ ⊢[PRAAx] covers J C E H P B) :
    Γ ⊢[PRAAx] centreCap P c one (two*S) B one := by
  have hD := Common.one_le_mul _ _ Common.one_le_two hE
  have hF := Common.one_le_mul _ _ Common.one_le_two (le_trans hE hES)
  have orig : Γ ⊢[PRAAx] bounded (chartOrigin J) (baseCap J one zero zero) one :=
    base_bound J one zero zero (le_refl _)
  unfold centreCap
  ipra_enter [hw] with [hD,hF,hES,hc,low,h,orig]
  have mv := bounded_radius_mono _ _ _ one _ hF hD (by ipra_le! with [hES]) hw
  have lo := disk_lower _ _ _ _ _ hD low mv
  have unit := bounded_radius_mono _ _ _ one one hD (le_refl _) (by ipra_le! with [hD]) mv
  have small := MetricTactics.bounded_difference_same (le_refl _)
    (MetricTactics.bounded_sum_same (le_refl _) hc unit) orig
  ipra_specialize h at (qadd (Syn.shift c) (var 0)) as bound with [small,lo] using [covers]
  exact bound

private theorem margin (S X C E A x : PTm n) (left : Γ ⊢[PRAAx] le (S*(C+one)) (X*E))
    (edge : Γ ⊢[PRAAx] le (A*X) x) :
    Γ ⊢[PRAAx] le (A*S*(two*C+one+one)) (x*(two*E)) := by
  ipra_le! with [mul_le_mul_left A left,mul_le_mul_right E edge]

theorem contour (J C E H P B S X U : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hES : Γ ⊢[PRAAx] le E S) (left : Γ ⊢[PRAAx] le (S*(C+one)) (X*E))
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (h : Γ ⊢[PRAAx] covers J C E H P B) :
    Γ ⊢[PRAAx] caps J S X U P S B := by
  have hS := le_trans hE hES
  unfold caps
  ipra_enter [hA] with [hE,hES,hS,hX,hU,left,h]
  unfold meshCap
  ipra_enter [edge] with [hE,hES,hS,hX,hU,left,h,hA]
  refine disk _ _ _ _ _ _ _ _ hE hES (RHContourSegment.node_bound _ _ _ _ _ _ _ _ hA hS hX hU edge) ?_ h
  apply node_lower _ _ _ _ _ _ _ (Common.one_le_mul _ _ hA hS) (Common.one_le_mul _ _ Common.one_le_two hE)
  exact margin _ _ _ _ _ _ left edge.andE₁.andE₁

theorem right (J C E H P B S : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hES : Γ ⊢[PRAAx] le E S) (left : Γ ⊢[PRAAx] le (C+one) (two*E))
    (h : Γ ⊢[PRAAx] covers J C E H P B) :
    Γ ⊢[PRAAx] centreCap P (rightCentre J S) one (two*S) B one := by
  have hS := le_trans hE hES
  have h8 : Γ ⊢[PRAAx] le one (num 8*S) := by ipra_pos with [hS]
  have eq : Γ ⊢[PRAAx] rightCentre J S ≐ centered J (two*(num 8*S)+one) (num 8*S) zero zero := by
    ipra_gauss_eq with [h8] using [rightCentre,base,centered,radiusPoint,radiusNumerator]
  ipra_rw [eq]
  refine disk _ _ _ _ _ _ _ _ hE hES ?_ ?_ h
  · exact bounded_radius_mono _ _ _ _ _ h8 (le_refl _)
      (by ipra_le! with [h8] using [radius,baseCap])
      (base_bound J _ _ zero h8)
  · exact node_lower _ _ _ _ _ _ _ h8 (Common.one_le_mul _ _ Common.one_le_two hE)
      (by ipra_le! with [mul_le_mul_left (num 8*S) left])

#print axioms disk
#print axioms contour
#print axioms right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourEnvelope
