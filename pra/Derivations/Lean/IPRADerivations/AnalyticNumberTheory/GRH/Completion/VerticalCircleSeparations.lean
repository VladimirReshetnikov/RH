import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Separation of a vertical chart centre from the three real poles

A horizontal coordinate gap on the mesh gives the same lower bound for
both vertical directions. At a centre with real coordinate `i/S`, the
three unsigned gaps are `i/S`, `(S−i)/S` and `(i−ib)/S`, where the
barrier has real coordinate `ib/S`. The chart translation cancels in
each comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCircleSeparations

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re normSq eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_sub re_add im_add re_scale im_scale re_one im_one)
open GaussianRationalHorner (qadd represents represents_congr represents_rescale ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (qsub qsub_represents)
open GaussianRationalReciprocal (qone qone_represents_scaled)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A difference of horizontal numerators bounds the norm from below,
regardless of the two imaginary numerators. -/
theorem horizontal_gap (z w J S i p g : PTm n) (v t : ZT n) (hS : Γ ⊢[PRAAx] le one S)
    (hz : Γ ⊢[PRAAx] represents z (code (⟨i,S*anchor J⟩ : ZT n) v) S)
    (hw : Γ ⊢[PRAAx] represents w (code (⟨p,S*anchor J⟩ : ZT n) t) S)
    (hg : Γ ⊢[PRAAx] le g (zabs (⟨i,p⟩ : ZT n))) :
    Γ ⊢[PRAAx] lower (qsub z w) g S := by
  let a := GaussianRootAlgebra.sub (code (⟨i,S*anchor J⟩ : ZT n) v) (code (⟨p,S*anchor J⟩ : ZT n) t)
  have hRe : Γ ⊢[PRAAx] zabs (re a) ≐ zabs (⟨i,p⟩ : ZT n) := by
    apply zabs_congr
    simp only [a, re_sub, eval_re_code]
    simp only [ZT.toZ]
    ring
  have hG : Γ ⊢[PRAAx] le g (zabs (re a)) := le_congr (.eqRefl _) hRe.eqSymm hg
  refine lower_from_representation _ a S g S hS hS (qsub_represents _ _ _ _ S hS hz hw) ?_
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (mul_le_mul_left (S*S) (le_trans (Common.mul_le_mul hG hG) (le_add_right _ _)))

private theorem right_gap (i p g : PTm n) (hg : Γ ⊢[PRAAx] le (p+g) i) :
    Γ ⊢[PRAAx] le g (zabs (⟨i,p⟩ : ZT n)) := by
  let d := monus i p
  have e := natEq (eq_add_of_le (le_trans (le_add_right p g) hg))
  have h : Γ ⊢[PRAAx] zabs (⟨i,p⟩ : ZT n) ≐ d := by
    refine (zabs_congr (v := ZT.ofNat d) ?_).eqTrans (zabs_ofNat d)
    simp only [d, ZT.toZ, ZT.ofNat]
    ipra_simps
    linear_combination e
  exact le_congr (.eqRefl _) h.eqSymm (by ipra_le sl hg with e)

private theorem left_gap (i p g : PTm n) (hg : Γ ⊢[PRAAx] le (i+g) p) :
    Γ ⊢[PRAAx] le g (zabs (⟨i,p⟩ : ZT n)) := by
  have h : Γ ⊢[PRAAx] zabs (⟨p,i⟩ : ZT n) ≐ zabs (⟨i,p⟩ : ZT n) := by
    refine (zabs_congr (v := -(⟨i,p⟩ : ZT n)) ?_).eqTrans (zabs_neg _)
    rw [ZT.toZ_neg]
    simp only [ZT.toZ]
    ring
  exact le_congr (.eqRefl _) h (right_gap p i g hg)

private theorem origin_represents (J S : PTm n) :
    Γ ⊢[PRAAx] represents (centered J zero one zero zero)
      (code (⟨zero,S*anchor J⟩ : ZT n) ⟨zero,zero⟩) S := by
  let a : PTm n := code (⟨zero,one*anchor J⟩ : ZT n) ⟨zero,zero⟩
  have ha := ofGaussian_represents (Γ := Γ) a one (le_refl one)
  refine represents_congr (.eqRefl _) ?_ (one_mul _) (represents_rescale _ a one S ha)
  apply equal_of_values
  · simp only [a, re_scale, eval_re_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  · simp only [a, im_scale, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

private theorem one_represents (J S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (qadd (centered J zero one zero zero) qone)
      (code (⟨S,S*anchor J⟩ : ZT n) ⟨zero,zero⟩) S := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (GaussianRationalHorner.qadd_represents
    _ _ _ _ S hS (origin_represents J S) (qone_represents_scaled S))
  apply equal_of_values
  · simp only [re_add, re_scale, re_one, eval_re_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  · simp only [im_add, im_scale, im_one, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

/-- The `far0`, `far1` and `farb` guards for the real origin, the point `1`
and the barrier, at a vertical grid centre with either sign of the height.
Here `centered J 0 1 0 0` is `WeightedContourRH.chartOrigin J`, and its
sum with `qone` is `WeightedContourTables.chartOne` at that origin. -/
theorem real_pole_separations (J S i up down ib g0 g1 gb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (h0 : Γ ⊢[PRAAx] le g0 i)
    (h1 : Γ ⊢[PRAAx] le (i+g1) S) (hb : Γ ⊢[PRAAx] le (ib+gb) i) :
    let c := centered J i S up down
    let r0 := centered J zero one zero zero
    let rb := centered J ib S zero zero
    Γ ⊢[PRAAx] lower (qsub c r0) g0 S ⋏
      lower (qsub c (qadd r0 qone)) g1 S ⋏ lower (qsub c rb) gb S := by
  have hc := ofGaussian_represents (Γ := Γ) (code (⟨i,S*anchor J⟩ : ZT n) ⟨up,down⟩) S hS
  have hb' := ofGaussian_represents (Γ := Γ) (code (⟨ib,S*anchor J⟩ : ZT n) ⟨zero,zero⟩) S hS
  exact .andI (horizontal_gap _ _ J S i zero g0 _ _ hS hc (origin_represents J S)
    (right_gap i zero g0 (le_congr (zero_add _).eqSymm (.eqRefl _) h0)))
    (.andI (horizontal_gap _ _ J S i S g1 _ _ hS hc (one_represents J S hS) (left_gap i S g1 h1))
      (horizontal_gap _ _ J S i ib gb _ _ hS hc hb' (right_gap i ib gb hb)))

#print axioms horizontal_gap
#print axioms real_pole_separations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCircleSeparations
