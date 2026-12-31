import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativeFloor
import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedRealOrderTransport
import IPRADerivations.Analysis.Names.Rates.Reciprocals.GaussianNamedInverseRate
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianFractionDistance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # A lower dyadic approximation to a nonnegative real name

At precision p, take the floor of the observed real part on the
dyadic grid and step back one tick, clipping at zero. The extra
tick pays for the error in this observation, so the constant name
is below the input in the independent-clock order. The distance
bound pays for the floor, the extra tick and the observation.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianNamedDyadicFloor

open_ipra
open LeanProofs.IPRA.IntOrder (slack zle_scale_cancel)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianConstantName (constantF constant_at constant_regular)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent cross_at point_at)
open GaussianNamedInverseRate (independentRate rateNumerator rateDenominator)
open GaussianNamedPositiveExponentialOrder (positiveSamples positive_at realOrder scalar_coordinate_distance)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveRealArithmetic (positive positive_as_radius natural_representation)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (comparison_of_cleared distanceBounded)
open RationalNonnegativeFloor (index subst_index original_division integer_lower)
open RationalRepresentedUpper (left right from_signed to_signed)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_of_radius upper_of_order upper_order_left upper_congr upper_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cut (q M : PTm n) := pred (index (fstT q) M)
def numerator (f : PR 2) (x p : PTm n) := cut (ap2 f p x) (unit p)

ipra_subst cut [subst_index]
ipra_subst numerator [subst_cut, GaussianCoefficientNameBounds.subst_unit]

/-- Removing one tick from the lower operand removes its contribution
to the comparison error, even for a signed upper operand. -/
theorem remove_tick (J b M B : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] upper (fstT (radiusPoint (succ J) M)) b (M+B) (M*B)) :
    Γ ⊢[PRAAx] upper (fstT (radiusPoint J M)) b one B := by
  have hb := RationalRepresentations.represents_self (Γ := Γ) b
  have hu := to_signed _ _ _ _ _ _ _ _ (radius_real_representation _ _ hM) hb h
  refine from_signed _ _ _ _ _ _ _ _ hM (RationalArgmin.denominator_positive b)
    (radius_real_representation J M hM) hb ?_
  apply zle_scale_cancel hM
  apply zle_of_toZ (slack (left (ZT.ofNat (succ J)) (denominatorOf b) (M*B))
    (right (numeratorOf b) M (denominatorOf b) (M+B) (M*B)))
  ipra_lc [slack, left, right] zle_toZ hu

theorem cut_lower (q r M B : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] positive q) (hr : Γ ⊢[PRAAx] positive r)
    (h : Γ ⊢[PRAAx] upper (fstT q) (fstT r) (M+B) (M*B)) :
    Γ ⊢[PRAAx] upper (fstT (radiusPoint (cut q M) M)) (fstT r) one B := by
  refine .orE (zero_or_succ (index (fstT q) M)) ?_ ?_
  · apply upper_of_order
    refine comparison_of_cleared _ _ _ _ _ _ hM.wk (RationalArgmin.denominator_positive _)
      (radius_real_representation _ _ hM.wk) (natural_representation _ hr.wk.andE₂) ?_
    exact le_congr ((congrMul (.eqRefl _) ((congrPred Prf.hyp0).eqTrans pred_zero)).eqTrans
      (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)
  · apply remove_tick _ _ _ _ hM.wk
    refine upper_order_left _ _ _ _ _ ?_ h.wk
    refine comparison_of_cleared _ _ _ _ _ _ hM.wk (RationalArgmin.denominator_positive _)
      (radius_real_representation _ _ hM.wk) (natural_representation _ hq.wk.andE₂) ?_
    exact le_congr (congrMul (.eqRefl _) Prf.hyp0) (mul_comm _ _) (integer_lower (fstT q) M)

/-- The integer division remainder and the truncated predecessor each
contribute at most one tick to the observation error. -/
theorem cut_distance (q M : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] positive q) (hc : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (cut q M) M) q two M := by
  have div := original_division (Γ := Γ) (fstT q) M
  have small := le_of_lt div.andE₂
  have down := Common.predecessor_le (Γ := Γ) (index (fstT q) M)
  have up := Common.le_succ_pred (Γ := Γ) (index (fstT q) M)
  refine distance_congr (.eqRefl _) (positive_as_radius q hc hp).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianFractionDistance.radius_distance _ _ (RationalConvexSecants.naturalNumerator (fstT q)) _ _ _ hM (RationalArgmin.denominator_positive _) hM ?_ ?_)
  all_goals unfold cut
  · ipra_le! with [down,div.andE₁]
  · ipra_le! with [up,div.andE₁,small]

theorem order (f : PR 2) (x p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (hp : Γ ⊢[PRAAx] positiveSamples f x) :
    Γ ⊢[PRAAx] realOrder constantF f (radiusPoint (numerator f x p) (unit p)) x := by
  ipra_enter with [hf,hp] using [subst_numerator, subst_radiusPoint, GaussianCoefficientNameBounds.subst_unit]
  have pos := unit_positive (Γ := Γ.map (Fm.shift ∘ Fm.shift)) (var 0)
  have pre := unit_positive (Γ := Γ.map (Fm.shift ∘ Fm.shift)) (Syn.shift (Syn.shift p))
  have near := point_at f _ (Syn.shift (Syn.shift p)) (var 0) hf
  have low := cut_lower _ _ _ _ pre (positive_at f _ _ hp) (positive_at f _ (var 0) hp)
    (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (positive_product _ _ pre pos) near))
  refine upper_mono _ _ _ _ _ _ pos
    (upper_congr (congrFst (constant_at (var 1) _)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) low) ?_
  exact le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_right _ (le_add_right _ _))

/-- The same cut works for every cross-equivalent name, even if its
own samples do not satisfy a sign condition. -/
theorem order_to (f g : PR 2) (x y p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (hp : Γ ⊢[PRAAx] positiveSamples f x) (hg : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    Γ ⊢[PRAAx] realOrder constantF g (radiusPoint (numerator f x p) (unit p)) y :=
  GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianNameEquivalence.cross_refl _ _ (constant_regular _)) hg (order f x p hf hp)

theorem proximity (f g : PR 2) (x y p t : PTm n)
    (hp : Γ ⊢[PRAAx] positive (ap2 f p x)) (hc : Γ ⊢[PRAAx] canonical (ap2 f p x))
    (hg : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (numerator f x p) (unit p)) (ap2 g t y)
      (num 3*unit t+unit p) (unit p*unit t) := by
  have up := unit_positive (Γ := Γ) p
  have prod := positive_product _ _ up (unit_positive t)
  have dist := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ up prod
    (cut_distance _ _ up hp hc) (cross_at _ _ _ _ p t hg)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ up prod) prod
    (le_of_eq_add (d := zero) (by ipra_ring)) dist

theorem rate (f g : PR 2) (x y p : PTm n)
    (hp : Γ ⊢[PRAAx] positive (ap2 f p x)) (hc : Γ ⊢[PRAAx] canonical (ap2 f p x))
    (hg : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    Γ ⊢[PRAAx] independentRate constantF g (radiusPoint (numerator f x p) (unit p)) y (num 3) (unit p) := by
  ipra_enter with [hp,hc,hg] using [subst_numerator, subst_radiusPoint, GaussianCoefficientNameBounds.subst_unit]
  have close := proximity f g _ _ _ (var 0) hp hc hg
  have prod := positive_product _ _ (unit_positive (Syn.shift (Syn.shift p))) (unit_positive (var 0))
    (Γ := Γ.map (Fm.shift ∘ Fm.shift))
  refine distance_radius_mono _ _ _ _ _ _ prod
    (GaussianNamedInverseRate.denominator_positive _ _ _ (unit_positive _)) ?_
    (distance_congr (constant_at (var 1) _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
  unfold rateNumerator rateDenominator Syn.shift
  ipra_le!

#print axioms subst_cut
#print axioms subst_numerator
#print axioms remove_tick
#print axioms cut_lower
#print axioms cut_distance
#print axioms order
#print axioms order_to
#print axioms proximity
#print axioms rate

end LeanProofs.IPRA.Analysis.GaussianNamedDyadicFloor
