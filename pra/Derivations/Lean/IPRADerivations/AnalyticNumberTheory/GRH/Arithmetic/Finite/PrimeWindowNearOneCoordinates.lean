import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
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
open ComplexLogarithmRemainder (re im scale eval_re_code eval_im_code)
open GaussianRationalGridRounding (coordinate_box shifted shifted_eq shifted_bound)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents qadd_canonical
  qadd_represents represents_rescale represents_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (distanceBounded qsub bounded_to_cleared)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisGridDistance (axisDisplacement withinAxis)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Displacement in the physical plane from s=1. -/
def offset (J z : PTm n) : PTm n := qsub z (centeredVertex J one zero one zero)

def denominator (J z : PTm n) : PTm n := rawDen (offset J z)

def realIndex (J z : PTm n) : PTm n :=
  let a := re (rawGaussian (offset J z))
  shifted a.pos a.neg (denominator J z) one

def ordinateIndex (J z : PTm n) : PTm n :=
  let b := im (rawGaussian (offset J z))
  shifted b.pos b.neg (denominator J z) one

theorem exact_vertex (J z D : PTm n)
    (hz : Γ ⊢[PRAAx] canonical z) (hD : Γ ⊢[PRAAx] le two D)
    (h : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one D) :
    let S := denominator J z
    let i := realIndex J z
    let j := ordinateIndex J z
    Γ ⊢[PRAAx] le one S ⋏ le S (two*i) ⋏ le i (num 4*S) ⋏ le j (two*(S*one)) ⋏
      withinAxis S one i j D ⋏ (centeredVertex J S one i j ≐ z) := by
  intro S i j
  let a := centeredVertex J one zero one zero
  let x := offset J z
  let X := re (rawGaussian x)
  let Y := im (rawGaussian x)
  let g := axisDisplacement S one i j
  have hS : Γ ⊢[PRAAx] le one S := raw_den_positive x
  have hD' : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two hD
  have coords := GaussianCoordinateRadius.raw_coordinates x one D hD' h
  have bx := coordinate_box X S one (le_trans (mul_le_mul_right (zabs X) hD) coords.andE₁)
  have by' := coordinate_box Y S one (le_trans (mul_le_mul_right (zabs Y) hD) coords.andE₂)
  have gEqual : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (rawGaussian x) g := by
    apply equal_of_values
    · dsimp only [g,axisDisplacement]
      rw [eval_re_code]
      exact ZT.toZ_eq (shifted_eq X S one S bx.andE₁ (one_mul S))
    · dsimp only [g,axisDisplacement]
      rw [eval_im_code]
      exact ZT.toZ_eq (shifted_eq Y S one (S*one) by'.andE₁ (mul_comm _ _))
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
    all_goals
      simp only [A,g,vertexNumerator,axisDisplacement,re_add,im_add,re_scale,im_scale,
        eval_re_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have vertexCan : Γ ⊢[PRAAx] canonical (centeredVertex J S one i j) :=
    canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hS)
      (RationalNormalForm.normalize_well_formed _ _ hS)
  have e := canonical_unique _ _ _ _ vertexCan (qadd_canonical a x) hS
    (centered_vertex_represents J S one i j hS) (represents_congr (.eqRefl _) sumEq (.eqRefl _) sum)
  have lower := le_congr (one_mul S) (.eqRefl _) bx.andE₂
  exact .andI hS (.andI lower (.andI iTop (.andI jTop (.andI disk
    (e.eqTrans (GaussianRationalLinearProduct.add_sub_right a z hz))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneCoordinates
