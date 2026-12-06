import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalSquareGrid
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! Every canonical rational point in the near-one disk is an exact
vertex of a height-one report mesh with a computed denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (normSq re im scale eval_re_code eval_im_code)
open GaussianRationalGridRounding (box box_of_absolute shifted shifted_identity shifted_bound)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents qadd qadd_canonical
  qadd_represents represents_rescale represents_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (distanceBounded qsub bounded_to_cleared)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisGridDistance (axisDisplacement withinAxis)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Displacement in the physical plane from s=1. -/
def offset (J z : PTm n) : PTm n := qsub z (centeredVertex J one zero one zero)

def denominator (J z : PTm n) : PTm n := rawDen (offset J z)

def realIndex (J z : PTm n) : PTm n :=
  let a := re (rawGaussian (offset J z))
  shifted a.pos a.neg (denominator J z) one

def ordinateIndex (J z : PTm n) : PTm n :=
  let b := im (rawGaussian (offset J z))
  shifted b.pos b.neg (denominator J z) one

private theorem component_bounds (x D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] GaussianRationalMetric.bounded x one D) :
    Γ ⊢[PRAAx] le (D*zabs (re (rawGaussian x))) (rawDen x) ⋏
      le (D*zabs (im (rawGaussian x))) (rawDen x) := by
  let U := zabs (re (rawGaussian x))
  let V := zabs (im (rawGaussian x))
  let S := rawDen x
  have norm : Γ ⊢[PRAAx] normSq (rawGaussian x) ≐ U*U+V*V :=
    GaussianRationalDirectionNormalizer.norm_absolute x
  have clear : Γ ⊢[PRAAx] le ((D*D)*(U*U+V*V)) (S*S) :=
    le_congr (congrMul (.eqRefl _) norm) (by ipra_ring) (bounded_to_cleared x _ _ one D
      (raw_den_positive x) hD (raw_represents x) h)
  have ru : Γ ⊢[PRAAx] le ((D*U)*(D*U)) ((D*D)*(U*U+V*V)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (D*D) (le_add_right (U*U) (V*V)))
  have rv : Γ ⊢[PRAAx] le ((D*V)*(D*V)) ((D*D)*(U*U+V*V)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (D*D) (le_add_left (V*V) (U*U)))
  exact .andI (nat_sqrt_mono (le_trans ru clear)) (nat_sqrt_mono (le_trans rv clear))

private theorem coordinate_box (a : ZT n) (S : PTm n)
    (h : Γ ⊢[PRAAx] le (two*zabs a) S) :
    Γ ⊢[PRAAx] box a.pos a.neg S one ⋏ le S (two*shifted a.pos a.neg S one) := by
  have simple : Γ ⊢[PRAAx] le (zabs a) (one*S) := by
    exact le_congr (.eqRefl _) (one_mul S).eqSymm
      (le_trans (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (zabs a) Common.one_le_two)) h)
  have signAbs := GaussianRationalSquareGrid.parts_absolute (Γ := Γ) a
  have hBox := box_of_absolute a.pos a.neg S one (le_congr signAbs.eqSymm (.eqRefl _) simple)
  have abs2 := le_congr (congrMul (.eqRefl two) (signAbs.eqSymm.eqTrans
      (GaussianRationalGridRounding.signed_absolute a.pos a.neg))) (.eqRefl _) h
  have qle : Γ ⊢[PRAAx] le a.neg (monus a.neg a.pos+a.pos) :=
    le_congr (.eqRefl _) (monus_max a.pos a.neg) (le_add_left _ _)
  have q2 := mul_le_mul_left two qle
  have hq : Γ ⊢[PRAAx] le (two*a.neg) (two*a.pos+S) := by
    ipra_le sl q2 + sl abs2 + 2*sl (zero_le (monus a.pos a.neg))
  have e := shifted_identity a.pos a.neg S one hBox
  exact .andI hBox (by ipra_le sl hq with -2*natEq e)

theorem exact_vertex (J z D : PTm n)
    (hz : Γ ⊢[PRAAx] canonical z) (hD : Γ ⊢[PRAAx] le two D)
    (h : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one D) :
    let S := denominator J z
    let i := realIndex J z
    let j := ordinateIndex J z
    Γ ⊢[PRAAx] le one S ⋏ le S (two*i) ⋏ le i (num 4*S) ⋏ le j (two*(S*one)) ⋏
      withinAxis S one i j D ⋏ (centeredVertex J S one i j ≐ z) := by
  let a := centeredVertex J one zero one zero
  let x := offset J z
  let S := denominator J z
  let i := realIndex J z
  let j := ordinateIndex J z
  let X := re (rawGaussian x)
  let Y := im (rawGaussian x)
  let g := axisDisplacement S one i j
  have hS : Γ ⊢[PRAAx] le one S := raw_den_positive x
  have hD' : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two hD
  have coords := component_bounds x D hD' h
  have bx := coordinate_box X S (le_trans (mul_le_mul_right (zabs X) hD) coords.andE₁)
  have by' := coordinate_box Y S (le_trans (mul_le_mul_right (zabs Y) hD) coords.andE₂)
  have bxEq : Γ ⊢[PRAAx] X.pos+one*S ≐ X.neg+i := shifted_identity _ _ _ _ bx.andE₁
  have byEq : Γ ⊢[PRAAx] Y.pos+one*S ≐ Y.neg+j := shifted_identity _ _ _ _ by'.andE₁
  have gEqual : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (rawGaussian x) g := by
    apply equal_of_values
    · have e := natEq bxEq
      simp only [IPRA.Q.mk_add,IPRA.Q.mk_mul,IPRA.Q.mk_one,map_add,map_mul,map_one] at e
      dsimp only [g,axisDisplacement]
      rw [eval_re_code]
      change 𝔞 X.pos-𝔞 X.neg = 𝔞 i-𝔞 S
      linear_combination e
    · have e := natEq byEq
      simp only [IPRA.Q.mk_add,IPRA.Q.mk_mul,IPRA.Q.mk_one,map_add,map_mul,map_one] at e
      dsimp only [g,axisDisplacement]
      rw [eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      rw [_root_.zero_add,_root_.mul_one]
      change 𝔞 Y.pos-𝔞 Y.neg = 𝔞 j-𝔞 S
      linear_combination e
  have rep := represents_congr (.eqRefl _) gEqual (.eqRefl _) (raw_represents x)
  have disk : Γ ⊢[PRAAx] withinAxis S one i j D :=
    le_congr (.eqRefl _) (by ipra_ring) (bounded_to_cleared x g S one D hS hD' rep h)
  have iTop : Γ ⊢[PRAAx] le i (num 4*S) :=
    le_trans (shifted_bound _ _ _ _ bx.andE₁) (by ipra_le 2 * sl (zero_le S))
  have jTop : Γ ⊢[PRAAx] le j (two*(S*one)) :=
    le_congr (.eqRefl _) (by ipra_ring) (shifted_bound _ _ _ _ by'.andE₁)
  let A := scale S (vertexNumerator J one zero one zero)
  have aRep : Γ ⊢[PRAAx] represents a A S :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul S)
      (represents_rescale _ _ _ S (centered_vertex_represents J one zero one zero (le_refl _)))
  have sum := qadd_represents a x A g S hS aRep rep
  have sumEq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add A g)
      (vertexNumerator J S one i j) := by
    apply equal_of_values
    · rw [re_add,re_scale]
      dsimp only [A,g,vertexNumerator,axisDisplacement]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_add,im_scale]
      dsimp only [A,g,vertexNumerator,axisDisplacement]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have vertexCan : Γ ⊢[PRAAx] canonical (centeredVertex J S one i j) :=
    canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hS)
      (RationalNormalForm.normalize_well_formed _ _ hS)
  have e := canonical_unique _ _ _ _ vertexCan (qadd_canonical a x) hS
    (centered_vertex_represents J S one i j hS) (represents_congr (.eqRefl _) sumEq (.eqRefl _) sum)
  exact .andI hS (.andI bx.andE₂ (.andI iTop (.andI jTop (.andI disk
    (e.eqTrans (GaussianRationalLinearProduct.add_sub_right a z hz))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneCoordinates
