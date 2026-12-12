import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussWeights

/-! The special zero-slope allowance requires a radius close to one.
Clearing the squared-norm comparison directly gives radius 1+1/W
for a sample, hence 1+2/W after rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded qnormSq qnormSq_represents bounded_iff)
open GaussianRationalHorner (ofGaussian_represents scalar_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_value :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (qone : PTm n)) (ZT.ofNat one) one := by
  have h := (ofGaussian_represents (Γ := Γ) (ComplexLogarithmRemainder.oneCode : PTm n)
    one (le_refl one)).andE₁
  apply scalar_congr (.eqRefl _) _ (.eqRefl _) h
  apply ZT.derive
  simp only [ComplexLogarithmRemainder.oneCode,ComplexLogarithmRemainder.eval_re_code]

theorem radius (q W a : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] bounded (sample q W a) (W+one) W := by
  let z := sample q W a
  have near := distance_congr (GaussianExponentialRealPart.conjugate_product _)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (norm q W a hq hw ha)
  have u := RationalValueBounds.upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hw near)
  have eq : Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (qnormSq z)) ≐ qnormSq z :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (GaussianRationalMetric.qnormSq_canonical _))
  have h := RationalValueBounds.upper_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) u
  have sq := qnormSq_represents (Γ := Γ) z _ _ (raw_den_positive z) (raw_represents z)
  have cleared := GaussianLinearDistanceName.upper_to_cleared _ _ _ _ _ _ _ _ sq unit_value h
  apply (bounded_iff z _ _ _ _ (raw_den_positive z) hw (raw_represents z)).iffMpr
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left W cleared)) ?_
  exact le_of_eq_add (d := (W+one)*(rawDen z*rawDen z)) (by ipra_ring)

theorem rounded_radius (q W a : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] bounded (rounded q W a) (W+two) W :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hw (distance_symmetric _ _ _ _ hw (close q W a hq hw ha))
      (radius q W a hq hw ha))

#print axioms rounded_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
