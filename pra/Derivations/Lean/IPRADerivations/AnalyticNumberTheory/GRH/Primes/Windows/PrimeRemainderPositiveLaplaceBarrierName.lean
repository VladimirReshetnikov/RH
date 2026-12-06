import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierRefinement
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The original bounded-search samples give a regular Gaussian name
on the real axis, with a one-unit error against any finer sample. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierName

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded bounded_difference_iff)
open GaussianRootAlgebra (equal_of_values normSq_equal re_sub im_sub)
open PrimeRemainderPositiveLaplaceBarrier (barrier subst_barrier)
open PrimeRemainderPositiveLaplaceBarrierRefinement (dyadic_refinement_bracket)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem axis_gap_norm (a c : PTm n) (hc : Γ ⊢[PRAAx] le c a) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (radiusNumerator a) (radiusNumerator c)) ≐
      monus a c*monus a c := by
  refine (normSq_equal (b := radiusNumerator (monus a c)) ?_).eqTrans (radius_numerator_norm _)
  have e := natEq (eq_add_of_le hc)
  apply equal_of_values
  · simp only [re_sub,radiusNumerator,eval_re_code,ZT.toZ_ofNat]
    simp only [Q.mk_add,map_add] at e
    linear_combination e
  · simp only [im_sub,radiusNumerator,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]

/-- Read the bound on the ordered real numerator difference using the
existing Gaussian rational distance on a common denominator. -/
theorem same_denominator_distance (a c D W B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le c a) (hgap : Γ ⊢[PRAAx] le (B*monus a c) (W*D)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint a D) (radiusPoint c D) W B := by
  refine (bounded_difference_iff _ _ _ _ _ _ _ hD hB (radius_represents a D hD)
    (radius_represents c D hD)).iffMpr ?_
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (B*monus a c)*(B*monus a c) ≐ (B*B)*(monus a c*monus a c)).eqTrans
    (congrMul (.eqRefl _) (axis_gap_norm a c hc).eqSymm)) (by ipra_ring) (Common.mul_le_mul hgap hgap)

def data (a b j w : PTm n) : PTm n := pairT a (pairT b (pairT j w))

def observation (p x : PTm n) : PTm n :=
  radiusPoint (barrier (fstT x) (fstT (sndT x)) (fstT (sndT (sndT x))) (sndT (sndT (sndT x))) (unit p)) (unit p)

def nameF : PR 2 := PTm.toPR (observation (var 0) (var 1))
def sample (p a b j w : PTm n) : PTm n := radiusPoint (barrier a b j w (unit p)) (unit p)

ipra_subst observation
ipra_subst data
ipra_subst sample

/-- Exact PR readback at the original four numerical parameters. -/
theorem name_at (p a b j w : PTm n) : Γ ⊢[PRAAx] ap2 nameF p (data a b j w) ≐ sample p a b j w := by
  have obs : Γ ⊢[PRAAx] ap2 nameF p (data a b j w) ≐ observation p (data a b j w) := by
    simpa [nameF,ap2] using toPR_eq (Γ := Γ) (observation (var 0) (var 1) : PTm 2) ![p,data a b j w]
  let e := snd_pair (Γ := Γ) a (pairT b (pairT j w))
  let f := (congrSnd e).eqTrans (snd_pair b (pairT j w))
  exact obs.eqTrans (radius_congr
    (PrimeRemainderPositiveLaplaceBarrierRefinement.barrier_congr (fst_pair _ _)
      ((congrFst e).eqTrans (fst_pair _ _)) ((congrFst f).eqTrans (fst_pair _ _))
      ((congrSnd f).eqTrans (snd_pair _ _)) (.eqRefl _)) (.eqRefl _))

/-- The exact later observations lie within one unit of the earlier
precision in the existing Gaussian metric. -/
theorem later_sample (a b j w p q : PTm n) (ha : Γ ⊢[PRAAx] le b a) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b j w) (sample q a b j w) one (unit p) := by
  let H := unit (monus q p)
  let P := unit p
  let Q := unit q
  let r := barrier a b j w P
  let s := barrier a b j w Q
  have hH : Γ ⊢[PRAAx] le one H := unit_positive _
  have d : Γ ⊢[PRAAx] Q ≐ P*H :=
    (congrAp2 powF (eq_add_of_le hpq) (.eqRefl _)).eqTrans (pw_add two p _)
  have h := dyadic_refinement_bracket a b j w p q ha hpq
  let e := eq_add_of_le h.andE₁
  have rh : Γ ⊢[PRAAx] (s+H) ≐ s+(monus (r*H) s+monus (s+H) (r*H)) :=
    (eq_add_of_le h.andE₂).eqTrans ((congrAdd e (.eqRefl _)).eqTrans (add_assoc _ _ _))
  have gap : Γ ⊢[PRAAx] le (monus (r*H) s) H :=
    le_of_eq_add (add_left_cancel rh)
  have pay : Γ ⊢[PRAAx] le (P*monus (r*H) s) (one*Q) :=
    le_congr (.eqRefl _) (d.eqSymm.eqTrans (one_mul Q).eqSymm) (mul_le_mul_left P gap)
  have near := same_denominator_distance (r*H) s Q one P (unit_positive q) (unit_positive p) h.andE₁ pay
  have same : Γ ⊢[PRAAx] radiusPoint (r*H) Q ≐ sample p a b j w :=
    (radius_congr (.eqRefl _) d).eqTrans (radius_rescale r P H (unit_positive p) hH)
  exact distance_congr same (.eqRefl _) (.eqRefl _) (.eqRefl _) near

theorem sample_regularity (a b j w p q : PTm n) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b j w) (sample q a b j w) (unit p+unit q) (unit p*unit q) := by
  apply distance_from_later_observations
  · exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive p)
      (later_sample a b j w p q ha.wk Prf.hyp0)
  · exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive q)
      (later_sample a b j w q p ha.wk Prf.hyp0)

theorem name_regular (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] pointCN nameF (data a b j w) := by
  refine .allI (.allI ?_)
  let A := Syn.shift (Syn.shift a)
  let B := Syn.shift (Syn.shift b)
  let J := Syn.shift (Syn.shift j)
  let W := Syn.shift (Syn.shift w)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have order : Δ ⊢[PRAAx] le B A := by simpa [A,B,Δ,Fm.shift,Syn.shift] using ha.shift.shift
  have h := sample_regularity A B J W (var 1) (var 0) order
  simpa only [pointCN,subst_data,Syn.shift,A,B,J,W,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using distance_congr (name_at (var 1) A B J W).eqSymm
    (name_at (var 0) A B J W).eqSymm (.eqRefl _) (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierName
