import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedQuery

/-! An initial disk point is already an exact vertex of the right
strip. Its denominator depends on the point. No rounding is needed
for comparing the analytic germ with its Mellin sum. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code normSq)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner
  (qmul canonical_unique ofGaussian_represents ofGaussian_canonical represents_congr
    represents_rescale qmul_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents bounded bounded_to_cleared)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_sub im_sub re_mul im_mul re_scale im_scale)
open RetainedHorizontalContourGeometry (point)
open RHContourRealPath (start scale scale_positive)
open TwistThetaOrdinaryDirichletPayment (square_le_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coordinate (x y R : PTm n)
    (h : Γ ⊢[PRAAx] le (ad x y*ad x y) (R*R)) :
    Γ ⊢[PRAAx] le x (y+R) ⋏ le y (x+R) := by
  have small := square_le_reflect _ _ h
  have rev := le_congr (add_comm _ _) (.eqRefl _) small
  exact .andI (le_trans (le_add_ad x y) (add_le_add_left y small))
    (le_trans (le_add_ad y x) (add_le_add_left x rev))

variable (W E D v : PTm n)

def s := qsub (radiusPoint (start W) W) (qmul v (radiusPoint one (scale W E D)))
def b := rawDen v*scale W E D
def a := monus (two*b W E D v+rawDen v*(E*D)+(re (rawGaussian v)).neg) (re (rawGaussian v)).pos
def j := monus (b W E D v+(im (rawGaussian v)).neg) (im (rawGaussian v)).pos

ipra_subst s
ipra_subst b
ipra_subst a [re]
ipra_subst j [im]

private theorem read (A J : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hs : Γ ⊢[PRAAx] le one (scale W E D))
    (hr : Γ ⊢[PRAAx] two*b W E D v+rawDen v*(E*D)+(re (rawGaussian v)).neg ≐
      (re (rawGaussian v)).pos+A)
    (hi : Γ ⊢[PRAAx] b W E D v+(im (rawGaussian v)).neg ≐ (im (rawGaussian v)).pos+J) :
    Γ ⊢[PRAAx] s W E D v ≐ point A (b W E D v) J (b W E D v*one) := by
  let T := rawDen v*(E*D)
  let B := b W E D v
  let P := radiusNumerator (start W)
  have hd := raw_den_positive (Γ := Γ) v
  have hb := Common.one_le_mul _ _ hd hs
  have den : Γ ⊢[PRAAx] W*T ≐ B := by unfold T B b scale; ipra_ring
  have left := represents_congr (.eqRefl _) (equal_refl _) den
    (represents_rescale _ _ _ T (radius_represents (start W) _ hw))
  have right := qmul_represents _ _ _ _ _ _ hd hs (raw_represents v) (radius_represents one _ hs)
  have rep := qsub_represents _ _ _ _ _ hb left right
  have enc : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (ComplexLogarithmRemainder.scale T P)
      (ComplexLogarithmRemainder.mul (rawGaussian v) (radiusNumerator one)))
      (code (ZT.ofNat A) (⟨J,B*one⟩ : ZT n)) := by
    apply equal_of_values
    · have eq := natEq hr
      simp only [P,radiusNumerator,re_sub,re_scale,re_mul,eval_re_code,eval_im_code,
        ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [T,b,scale,start] at eq ⊢
      ipra_simps
      linear_combination eq
    · have eq := natEq hi
      simp only [P,radiusNumerator,im_sub,im_scale,im_mul,eval_re_code,eval_im_code,
        ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [B] at eq ⊢
      ipra_simps
      linear_combination eq
  exact canonical_unique _ _ _ B (qsub_canonical _ _) (ofGaussian_canonical _ _ hb) hb
    (represents_congr (.eqRefl _) enc (.eqRefl _) rep) (ofGaussian_represents _ _ hb)

theorem exact_vertex (hW : Γ ⊢[PRAAx] le two W) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (hv : Γ ⊢[PRAAx] bounded v (num 64) one) :
    let B := b W E D v
    let A := a W E D v
    let J := j W E D v
    Γ ⊢[PRAAx] (s W E D v ≐ point A B J (B*one)) ⋏ le one B ⋏
      le (two*B) A ⋏ le A (num 3*B) ⋏ le J (two*B) := by
  intro B A J
  let R := rawDen v
  let T := R*(E*D)
  let c := rawGaussian v
  have hR := raw_den_positive (Γ := Γ) v
  have hw := le_trans Common.one_le_two hW
  have hs := scale_positive _ _ _ hw hE hD
  have hb := Common.one_le_mul _ _ hR hs
  have ht : Γ ⊢[PRAAx] le (two*T) B :=
    le_congr (.eqRefl _) (by unfold B b scale T R; ipra_ring) (mul_le_mul_right T hW)
  have h₆₄ : Γ ⊢[PRAAx] le (num 64*R) T :=
    le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left R (le_trans (by ipra_le!) room))
  have norm : Γ ⊢[PRAAx] le (normSq c) (T*T) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring)
      (bounded_to_cleared v c R _ _ hR (le_refl _) (raw_represents v) hv)) (Common.mul_le_mul h₆₄ h₆₄)
  ipra_rcases coordinate (re c).pos (re c).neg T (le_trans (le_add_right _ _) norm) as ⟨ru,rl⟩
  ipra_rcases coordinate (im c).pos (im c).neg T (le_trans (le_add_left _ _) norm) as ⟨iu,il⟩
  have hr : Γ ⊢[PRAAx] two*B+T+(re c).neg ≐ (re c).pos+A := eq_add_of_le (by ipra_le! with [ru])
  have hi : Γ ⊢[PRAAx] B+(im c).neg ≐ (im c).pos+J := eq_add_of_le (by ipra_le! with [iu,ht])
  exact .andI (read W E D v A J hw hs hr hi)
    (.andI hb (.andI (by ipra_le! with [hr,ru]) (.andI (by ipra_le! with [hr,rl,ht])
      (by ipra_le! with [hi,il,ht]))))

#print axioms exact_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialChart
